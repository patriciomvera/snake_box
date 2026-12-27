import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36978 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 7969714098252183502870) (lf 90117)) (node (lf 12013838499) (lf 112160789856302) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 9298239977124063477814) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1022407285433204758) (lf 1941613) (lf 1941613))) (node (node (lf 1646737) (lf 126452897726469) (lf 828750298675085344) (lf 1646737)) (node (lf 11879669901) (lf 1080983767940464730) (lf 11879669901) (lf 11879669901)) (node (lf 113813078204559) (lf 8855365009061525962828) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023603) (lf 124809335062566) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 918836583665713159) (lf 8560118009296671146032) (lf 1204243)) (node (lf 1098979476296204436) (lf 1080981565829988398) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1108004270018969750) (lf 9372026966613175435342) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1007675) (lf 140753059471464) (lf 1007675) (lf 1007675))) (node (node (lf 14563942553) (lf 6443139079) (lf 127558113624158) (lf 14563942553)) (node (lf 8523341883) (lf 8412697181293080428596) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 1135033558256894048) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227927) (lf 990879888481452046) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3408225) (lf 1153025968278323222) (lf 1335431)) (node (lf 8412526037914533249156) (lf 837769596852715574) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 927843784262795322) (lf 5973286981) (lf 5973286981)) (node (lf 1941709) (lf 1022413882771505178) (lf 1941709) (lf 1941709))) (node (node (lf 11476787339) (lf 117656804573230) (lf 8560181050895361425440) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 1144052854421438588) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644405983100600336) (lf 9298122895628379537484) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2007269) (lf 1022421581366280248) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 1035930177802911802) (lf 140749300285488) (lf 46732801122323)) (node (lf 105015777091751) (lf 1144040757645852718) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844703002698) (lf 139646433230932) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544365527102) (lf 6051252709085342334988) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14698373275) (lf 1080981565829988359) (lf 14698373275) (lf 14698373275)) (node (lf 139650796011678) (lf 9372080995515052818484) (lf 139650796011678) (lf 139650796011678)) (node (lf 9076870068535266394278) (lf 1130484879725854732) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 882783598598979598) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3391851) (lf 990883187821690906) (lf 1613957)) (node (lf 1035927981128999046) (lf 927853684028194892) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6107521091) (lf 8412679170193105797178) (lf 6107521091) (lf 6107521091)) (node (lf 17114718415) (lf 1022421579755667488) (lf 17114718415) (lf 17114718415))) (node (node (lf 1679501) (lf 918833289090400308) (lf 855774095462613028) (lf 1679501)) (node (lf 3959873587) (lf 102260219002926) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 8855473095452583051340) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114783975) (lf 140750240047166) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044238822162438) (lf 963882479503720524) (lf 882809986878046270) (lf 10256777044238822162438)) (node (lf 1515577) (lf 837768493180338228) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 1026938369496318038) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 792710506539778060) (lf 3227907) (lf 3227907))) (node (node (lf 14832279693) (lf 131950455947360) (lf 14832279693) (lf 14832279693)) (node (lf 13624713411) (lf 8486421108292781178934) (lf 13624713411) (lf 13624713411)) (node (lf 15638257833) (lf 140752723214348) (lf 15638257833) (lf 15638257833)) (node (lf 3178809) (lf 693635712783958036) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335889) (lf 3187075) (lf 738678306127511584) (lf 335889)) (node (lf 11879653541) (lf 1144027565653999694) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 8486529196882861523002) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153054011597586608) (lf 1022408385884373028) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214731791) (lf 1144013270459334708) (lf 990896382766727206) (lf 2214731791)) (node (lf 3825639445) (lf 1135019264605519918) (lf 3825639445) (lf 3825639445)) (node (lf 65426780905495) (lf 9298122896727891165262) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 138003475005528) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825410071) (lf 981897974504865797) (lf 8560262135479863541828) (lf 3825410071)) (node (lf 3959775259) (lf 8043708256622689763380) (lf 3959775259) (lf 3959775259)) (node (lf 1585320401457315872) (lf 1135026961187078234) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260685) (lf 1044912086343991308) (lf 3260685) (lf 3260685))) (node (node (lf 720663361889681550) (lf 1135033558995271782) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 125907840344261) (lf 8412679167994082541622) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133264657432618) (lf 1022407285298987028) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260743) (lf 1153018271562596372) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286727) (lf 3211609) (lf 7305658333195195957270) (lf 286727)) (node (lf 1351717) (lf 138549069316142) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 918836584202731578) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 1022424877619511318) (lf 8389501029) (lf 8389501029))) (node (node (lf 7379454317793767374980) (lf 117658348478550) (lf 990896382364074016) (lf 7379454317793767374980)) (node (lf 15906250893) (lf 126454441230432) (lf 15906250893) (lf 15906250893)) (node (lf 1071970524325265550) (lf 981896874993287244) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859795) (lf 140752723427366) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 102263507550266) (lf 855780692532379696) (lf 3422773267)) (node (lf 34638441930775) (lf 1080983764853276718) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348761) (lf 1080981565829988436) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056379) (lf 6493920523659648335884) (lf 2056379) (lf 2056379))) (node (node (lf 50031738707979) (lf 131948912214021) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576148527) (lf 1026919677798645812) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 1144052852273938528) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 7305658328797149446158) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3391845) (lf 990910675344359446) (lf 1597579)) (node (lf 30239724199971) (lf 1080963976731164726) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047159881) (lf 9298086856935755857978) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 1022435873004388378) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 138547391594542) (lf 8560262115688654241824) (lf 7453250302387237781643)) (node (lf 1450033) (lf 98962489376814) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 8486484170782192386124) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 124809335210040) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840614172431630340) (lf 1080966174210916410) (lf 855785090578890808) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 7527091336166825705524) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825607806998102042) (lf 1080990361923141716) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153061709118619886) (lf 7231844329804901122060) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 120407194820747) (lf 119855827910746) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228325425) (lf 837769592691966006) (lf 4228325425) (lf 4228325425)) (node (lf 62129454243941) (lf 1022407284762116108) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260711) (lf 990910674807488526) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3408241) (lf 990893083426488346) (lf 319495)) (node (lf 3288670247) (lf 112160790020172) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 9371909862027747311674) (lf 14698520779) (lf 14698520779)) (node (lf 7584161841) (lf 1022425977802244128) (lf 7584161841) (lf 7584161841))) (node (node (lf 81605370723237347941498886) (lf 98965106982964) (lf 140748494979108) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 1026922976333217838) (lf 12148170915) (lf 12148170915)) (node (lf 64327135043605) (lf 9372026965513663807564) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 124809335308356) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 1026932874152804428) (lf 1153030369009254462) (lf 100615985488019)) (node (lf 11511025036863824265240) (lf 9297996781644673400884) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701915) (lf 1144031961552781398) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 1153022669072302092) (lf 3514795) (lf 3514795))) (node (node (lf 120956615032972) (lf 1035953265466703877) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161633475) (lf 927841585239539766) (lf 14161633475) (lf 14161633475)) (node (lf 16175145161) (lf 1130491476929937422) (lf 16175145161) (lf 16175145161)) (node (lf 3522875) (lf 6789122476433113088020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598057) (lf 3416479) (lf 990883188224344096) (lf 598057)) (node (lf 15637815465) (lf 126454441230420) (lf 15637815465) (lf 15637815465)) (node (lf 990904631520952460) (lf 8855473085556978401338) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 1022435873675477028) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 927841587856785462) (lf 990910676418101286) (lf 3288473613)) (node (lf 93091568007182266614972436) (lf 981897974504865838) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038389123694614) (lf 9298140911126400680014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248755897) (lf 140752723837016) (lf 17248755897) (lf 17248755897))) (node (node (lf 5972893717) (lf 1035941170838618117) (lf 990910678565584966) (lf 5972893717)) (node (lf 1126004372998078618) (lf 9371873829932193398836) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 811075) (lf 9298185953719744233562) (lf 811075) (lf 811075)) (node (lf 3211535) (lf 6124994650483552600078) (lf 3211535) (lf 3211535))) (node (node (lf 855771350710796430) (lf 1135039055815114757) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026932878448541828) (lf 981884780768084022) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941707) (lf 1022421578950361108) (lf 1941707) (lf 1941707)) (node (lf 3457357) (lf 990896381558767636) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 990888685111476246) (lf 548875)) (node (lf 10773348927599102173188) (lf 918833290633904180) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486466157489772093574) (lf 8412634134196832010298) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980517101) (lf 124804636852246) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812062219) (lf 138549069316101) (lf 7969876233336327274528) (lf 1812062219)) (node (lf 1062946280492531852) (lf 1080989265498603620) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6510207053) (lf 1080976068271833164) (lf 6510207053) (lf 6510207053)) (node (lf 2007157) (lf 1022424879364341808) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 981886982274367546) (lf 8560172052492199690288) (lf 14161191059)) (node (lf 65424633159703) (lf 131948912312366) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691760790363645214744) (lf 1035947767908483156) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9445872513900345131228) (lf 666609716973174796) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671579283) (lf 138547525812308) (lf 10671579283) (lf 10671579283)) (node (lf 105015911309471) (lf 1144013269855109172) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273252903) (lf 9372026978707803340900) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 990888684574605326) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 140752253534230) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 927843788423544890) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 102261024522298) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 140752723329050) (lf 8523735119) (lf 8523735119))) (node (node (lf 1207006482449645572) (lf 139647037456430) (lf 140752253616160) (lf 1207006482449645572)) (node (lf 16174686377) (lf 918834384642424878) (lf 16174686377) (lf 16174686377)) (node (lf 6107586627) (lf 1026932871938179148) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 140752723574840) (lf 8523800631) (lf 8523800631))) (node (node (lf 12147957909) (lf 1135009369739460666) (lf 891813887597920312) (lf 12147957909)) (node (lf 135802505322647) (lf 8855256909476329340980) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126020867820241098) (lf 1144046255204073556) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1148555360443678910) (lf 8560009903114404757516) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805797005) (lf 1080983766396960858) (lf 10805797005) (lf 10805797005)) (node (lf 466977) (lf 9297996782744185028662) (lf 466977) (lf 466977)) (node (lf 13282160193960348811304) (lf 1022421578413490188) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457327) (lf 140752253468686) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3359091) (lf 990896381961420826) (lf 1368199)) (node (lf 7046766629) (lf 1135019266887614540) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 8855419042361449857082) (lf 13893197963) (lf 13893197963)) (node (lf 141303419347177) (lf 124809335013408) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113810124955787) (lf 1035926877187244037) (lf 792724800190939174) (lf 113810124955787)) (node (lf 12282388627) (lf 1144016568389681198) (lf 12282388627) (lf 12282388627)) (node (lf 12544308434414017740820) (lf 1035941170838667342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249001657) (lf 140754334285892) (lf 17249001657) (lf 17249001657))) (node (node (lf 6715326495144419672198) (lf 1080976068271767559) (lf 120959030509630) (lf 6715326495144419672198)) (node (lf 12416639145) (lf 7896125296833490157620) (lf 12416639145) (lf 12416639145)) (node (lf 52232909938767) (lf 9298194958719975735382) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 1153025967607234572) (lf 3211529) (lf 3211529))) (node (node (lf 105014166282395) (lf 1135032459483644004) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412161093) (lf 981884780365381686) (lf 46734412161093) (lf 46734412161093)) (node (lf 893027) (lf 1022425976594284558) (lf 893027) (lf 893027)) (node (lf 3522881) (lf 990879888884105236) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1253511) (lf 3539325) (lf 7010555469509138186272) (lf 1253511)) (node (lf 3959808043) (lf 981902377114878038) (lf 3959808043) (lf 3959808043)) (node (lf 1062970472097415308) (lf 9372026955618059157562) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023669) (lf 140754334023716) (lf 2023669) (lf 2023669))) (node (node (lf 401425) (lf 1080963975053443126) (lf 140752253665318) (lf 401425)) (node (lf 101716973625493) (lf 1135020364117164078) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1080977167783559246) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153056760913395896) (lf 127558584336488) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10268893333) (lf 1135020364721520718) (lf 140752253927494) (lf 10268893333)) (node (lf 483381) (lf 1080962874132299828) (lf 483381) (lf 483381)) (node (lf 1859747) (lf 9371981937213971415130) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 990876589946519566) (lf 3178773) (lf 3178773))) (node (node (lf 1297089471455625232) (lf 1144046255673950320) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687948871) (lf 1026920777310273590) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 124809334915092) (lf 1958091) (lf 1958091)) (node (lf 3211601) (lf 8560262109091584475156) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 828744801116946454) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 98966650486836) (lf 125906229436579) (lf 125906229436579)) (node (lf 598087) (lf 9371864826031473524794) (lf 598087) (lf 598087)) (node (lf 15906676941) (lf 1022405086678351898) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 98964972404782) (lf 1153029267484344352) (lf 10403029131)) (node (lf 26941189316623) (lf 1135033560538775654) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510190609) (lf 963882476886474828) (lf 6510190609) (lf 6510190609)) (node (lf 7852564565) (lf 140749300326448) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013756563) (lf 102261024309255) (lf 972874282844225584) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 1135032458745249838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 125351037239380) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 1153003977374351372) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 1026938371845161046) (lf 12550627475) (lf 12550627475)) (node (lf 105015844192414) (lf 9298194940028278063156) (lf 105015844192414) (lf 105015844192414)) (node (lf 128108608413863) (lf 9372081023002843512934) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326241) (lf 7305766415188206534670) (lf 3326241) (lf 3326241)))) (node (node (node (lf 565253) (lf 3539303) (lf 7231844337501482516506) (lf 565253)) (node (lf 127005875298467) (lf 1035930179480633402) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1135009369000935482) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 1022413883174158368) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758472331) (lf 837768495797583924) (lf 6789194542823244169252) (lf 13758472331)) (node (lf 3691421747) (lf 1135007169977434158) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1144026463994642508) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 138003474792510) (lf 2089207) (lf 2089207))) (node (node (lf 10256632912558071889926) (lf 927853682484691020) (lf 120958627856440) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 7600896326860307644468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 8486484176279750525014) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249050865) (lf 747674510265991180) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832328845) (lf 125353386082400) (lf 14832328845) (lf 14832328845)) (node (lf 1597507) (lf 7896125297933001785398) (lf 1597507) (lf 1597507)) (node (lf 16175145191) (lf 124809334849548) (lf 16175145191) (lf 16175145191)) (node (lf 3408183) (lf 5903633724897170210836) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204807) (lf 3506547) (lf 140752253567002) (lf 204807)) (node (lf 11342766245) (lf 113260301647950) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1035930175722487866) (lf 1679437) (lf 1679437)) (node (lf 9445818464107210014896) (lf 1044959918857977888) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 927828394321764486) (lf 1135006071070359604) (lf 990893084231794726) (lf 927828394321764486)) (node (lf 1482805) (lf 981896874993221678) (lf 1482805) (lf 1482805)) (node (lf 65427317923927) (lf 8043744299713359953998) (lf 65427317923927) (lf 65427317923927)) (node (lf 17248985321) (lf 138001997611078) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026205551422750854) (lf 1144026463994478599) (lf 990900782826569796) (lf 7896026205551422750854)) (node (lf 833265998702641304) (lf 8486421107193269551156) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338137) (lf 9372081014206750490710) (lf 6510338137) (lf 6510338137)) (node (lf 3326217) (lf 990910674673270796) (lf 3326217) (lf 3326217))) (node (node (lf 87421577519247) (lf 1080990361923141639) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681079912863791333380) (lf 1135007169977679926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 140752723230734) (lf 909387) (lf 909387)) (node (lf 3342661) (lf 990882087907393556) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384581) (lf 3441023) (lf 1153018272367902752) (lf 1384581)) (node (lf 1400971) (lf 1144031963700510806) (lf 1400971) (lf 1400971)) (node (lf 5302181903) (lf 8043708269816829296716) (lf 5302181903) (lf 5302181903)) (node (lf 2007219) (lf 1130507971215212582) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 1144014369836744758) (lf 7305739412282139934768) (lf 10805715085)) (node (lf 1098979476296319140) (lf 131948912214062) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108004270019068102) (lf 9371972923417646891086) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056315) (lf 127558583386206) (lf 2056315) (lf 2056315))) (node (node (lf 10805780629) (lf 117656804573268) (lf 140752254074968) (lf 10805780629)) (node (lf 173731159162932) (lf 963869282746941492) (lf 173731159162932) (lf 173731159162932)) (node (lf 107598678076773038304280612) (lf 1080989262411497568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 6789122473134578204686) (lf 3293461) (lf 3293461))) (node (node (lf 1335331) (lf 1144052852273938439) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 1144014369366736950) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056395) (lf 140752723279892) (lf 2056395) (lf 2056395)) (node (lf 3375445) (lf 1153049057888632852) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 720658410059857942) (lf 155653)) (node (lf 11476983971) (lf 119857371365422) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 9372026953419035902006) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194661) (lf 1022408384944848918) (lf 7584194661) (lf 7584194661))) (node (node (lf 1384601) (lf 131950321729543) (lf 8560118000500578123808) (lf 1384601)) (node (lf 11476967565) (lf 1135026963469008986) (lf 11476967565) (lf 11476967565)) (node (lf 131405532684431) (lf 9298086866831360507980) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056419) (lf 124805710594086) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 918836587625283642) (lf 1153022671488221232) (lf 1543675923)) (node (lf 1499191) (lf 1135024762163740718) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 9372081009808703979598) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072827) (lf 5903597691702104670220) (lf 2072827) (lf 2072827))) (node (node (lf 14564139161) (lf 9060483156) (lf 17181671518) (lf 14564139161)) (node (lf 4228309039) (lf 8855419039062914973748) (lf 4228309039) (lf 4228309039)) (node (lf 130307497435301) (lf 1144040757645852768) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277079) (lf 720654012013346830) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3490145) (lf 882787996645490710) (lf 1597575)) (node (lf 1368103) (lf 918834390145531958) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 8412643141396086767674) (lf 7047028805) (lf 7047028805)) (node (lf 7584211047) (lf 1022421579353014298) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 9060483118) (lf 1153030366995988512) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 837768490630152238) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716463577138528272) (lf 9371909871923351961676) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2007221) (lf 1022424879901212728) (lf 2007221) (lf 2007221))) (node (node (lf 46732801155093) (lf 1035930177937129530) (lf 1153049059767681072) (lf 46732801155093)) (node (lf 105015777091735) (lf 1135039055815114798) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844703002650) (lf 1080989262411497556) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 115457101795695841518534718) (lf 6125039685380314759180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 102815008776339) (lf 1080981567373705302) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 7527109351664846848054) (lf 516153) (lf 516153)) (node (lf 9076843046387410583718) (lf 1022399588180606988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 1153029266276384782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3457387) (lf 6789194537325686030362) (lf 1105927)) (node (lf 1035927981061849222) (lf 112160789921868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107521035) (lf 8486466146488078221370) (lf 6107521035) (lf 6107521035)) (node (lf 1144046262788341966) (lf 1130507970812559392) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1171471) (lf 927840488345157684) (lf 1153025969217847332) (lf 1171471)) (node (lf 3691405347) (lf 963872580610506798) (lf 3691405347) (lf 3691405347)) (node (lf 46734814781461) (lf 9298194953222417596492) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783959) (lf 140754334236734) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615985504407) (lf 981896878013235276) (lf 1153029269497610302) (lf 100615985504407)) (node (lf 3825655861) (lf 8412553066105004310580) (lf 3825655861) (lf 3825655861)) (node (lf 138553297944780) (lf 1035945568885276758) (lf 138553297944780) (lf 138553297944780)) (node (lf 3260675) (lf 1153018271025725452) (lf 3260675) (lf 3260675))) (node (node (lf 87971266199692) (lf 138547391594592) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161584323) (lf 8855355989767643299894) (lf 14161584323) (lf 14161584323)) (node (lf 16175145189) (lf 140754333827084) (lf 16175145189) (lf 16175145189)) (node (lf 3277113) (lf 6051252713483388846100) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598033) (lf 3219847) (lf 1153011675298037792) (lf 598033)) (node (lf 12416524453) (lf 119857371365460) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629957) (lf 8855464078357723643962) (lf 130306960629957) (lf 130306960629957)) (node (lf 974965) (lf 1022418281489170468) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 837769595174993974) (lf 855775194974240806) (lf 3288473615)) (node (lf 31339638464533) (lf 1144026463994478638) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 9371909873022863589454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443449529) (lf 124809066037336) (lf 16443449529) (lf 16443449529))) (node (node (lf 5972893719) (lf 981897977524863054) (lf 120959433162820) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 927840485727911988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859683) (lf 1144034160576036954) (lf 1859683) (lf 1859683)) (node (lf 3293453) (lf 140746884366348) (lf 3293453) (lf 3293453))) (node (node (lf 855771900802187414) (lf 1144040757645852677) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 918844288368394372) (lf 8486466144289054965814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958125) (lf 1022408384810631188) (lf 1958125) (lf 1958125)) (node (lf 3342663) (lf 7969822183543728963604) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 990883187553255446) (lf 548871)) (node (lf 55528894275619) (lf 139648580960302) (lf 55528894275619) (lf 55528894275619)) (node (lf 7896134315035445444742) (lf 7896125300132025040954) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693645) (lf 1022425977131155478) (lf 7315693645) (lf 7315693645))) (node (node (lf 1138699) (lf 10604306528) (lf 855771896439357472) (lf 1138699)) (node (lf 15906152589) (lf 131951999451232) (lf 15906152589) (lf 15906152589)) (node (lf 130855776895118) (lf 112156629172300) (lf 130855776895118) (lf 130855776895118)) (node (lf 1859763) (lf 140754334040102) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 102263641767994) (lf 1153025970023153712) (lf 10134659219)) (node (lf 31339772698647) (lf 1135026961187029038) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 1135024762163740756) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 7231790286609372577804) (lf 2072701) (lf 2072701))) (node (node (lf 1270046982567772170) (lf 131950321729620) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 69823216705591) (lf 1035926877187604532) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 8855473108646722584676) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 747675609777618958) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3424613) (lf 8560262110191096102934) (lf 1335443)) (node (lf 56628003266595) (lf 1135007172259708982) (lf 56628003266595) (lf 56628003266595)) (node (lf 13490512069) (lf 9371873833230728282170) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 124809334964250) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 138547525812270) (lf 1153040262600785952) (lf 1155085)) (node (lf 3288719401) (lf 1080962874132037678) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 8855419052257054507084) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 124806918553656) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645284720644) (lf 1135009369000722437) (lf 8560145035292481929272) (lf 10182981059645284720644)) (node (lf 105015642841239) (lf 7600878312461798129716) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733439179) (lf 1135033558256894036) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099734106302) (lf 7305631306099873546252) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120409073901723) (lf 1026940570868416602) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228325409) (lf 8412553067204515938358) (lf 4228325409) (lf 4228325409)) (node (lf 57731273498697) (lf 1022408384273760268) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309863) (lf 972855591146553358) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3441009) (lf 828747000140202010) (lf 581639)) (node (lf 3825541159) (lf 1026932875830526028) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 981886979791339578) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 1130512368859136032) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593105863866925062) (lf 1026919680013271092) (lf 6789194543922755797030) (lf 9961593105863866925062)) (node (lf 12148170899) (lf 1035930175722176558) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 9372081008709192351820) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577650871) (lf 124807723860036) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171532435) (lf 1035940071326973957) (lf 990910678028714046) (lf 118208171532435)) (node (lf 101717107974313) (lf 9371783757939645825076) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332690001999) (lf 9298185951520720978006) (lf 53332690001999) (lf 53332690001999)) (node (lf 3547567) (lf 7969849200743446724620) (lf 3547567) (lf 3547567))) (node (node (lf 120957017686156) (lf 1080989262411497479) (lf 120957017686156) (lf 120957017686156)) (node (lf 8338874188302428700867) (lf 8412643139197063512118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175145129) (lf 1022408384407977998) (lf 16175145129) (lf 16175145129)) (node (lf 3244349) (lf 7231844334202947633172) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 747685505382268960) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 131951999451220) (lf 15637881001) (lf 15637881001)) (node (lf 1062962225558880396) (lf 9298194943326812946490) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 124809335046180) (lf 811091) (lf 811091))) (node (node (lf 139277) (lf 100064618512438) (lf 972868785286086694) (lf 139277)) (node (lf 101716973740197) (lf 113256140750894) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 9371927887421373104206) (lf 119311441748167) (lf 119311441748167)) (node (lf 15638143161) (lf 140754334449752) (lf 15638143161) (lf 15638143161))) (node (node (lf 3825475609) (lf 1035941173053407310) (lf 972886377472131142) (lf 3825475609)) (node (lf 1126004372998013082) (lf 981883680853753908) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876195) (lf 9371972930014716657754) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 675618015739559950) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 1135039056419192944) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 8412697182392592056374) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941675) (lf 1022424877485293588) (lf 1941675) (lf 1941675)) (node (lf 3490125) (lf 855765299369590804) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 792716004097916950) (lf 286739)) (node (lf 11342749859) (lf 927840489888661556) (lf 11342749859) (lf 11342749859)) (node (lf 8486466157489704943750) (lf 8486421110491804434490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177933) (lf 137998776385558) (lf 16175177933) (lf 16175177933))) (node (node (lf 2885902347) (lf 138549069389948) (lf 990899680899006496) (lf 2885902347)) (node (lf 129754184630412) (lf 1135032461027147876) (lf 129754184630412) (lf 129754184630412)) (node (lf 7583948877) (lf 1135019264605585484) (lf 7583948877) (lf 7583948877)) (node (lf 8389566565) (lf 1022435874480783408) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111059) (lf 981886982408585274) (lf 1153029268558086192) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 138546787385390) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438467608) (lf 1080983764853276756) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153060609606975724) (lf 1153002877862707212) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10671579275) (lf 139647037456468) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866551) (lf 9298185932829023305780) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798918) (lf 9372081021903331885156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 1153018271159943182) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3408231) (lf 1044917583902130198) (lf 106501)) (node (lf 100616656707747) (lf 963872585442574394) (lf 100616656707747) (lf 100616656707747)) (node (lf 15638012101) (lf 1026922976333430842) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 1022407286104293408) (lf 8523735087) (lf 8523735087))) (node (node (lf 1207006482650996740) (lf 819754097153851444) (lf 1044923081460269088) (lf 1207006482650996740)) (node (lf 16174686353) (lf 927841584031383598) (lf 16174686353) (lf 16174686353)) (node (lf 6107586579) (lf 1035940071327137868) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 140754334187576) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 1144016568860000314) (lf 990910677626060856) (lf 810731505810817156)) (node (lf 135801968320663) (lf 9297978767246163886132) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241050) (lf 1144052852273938516) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249067261) (lf 1153009474932572172) (lf 17249067261) (lf 17249067261))) (node (node (lf 14832378011) (lf 1135026961925505114) (lf 14832378011) (lf 14832378011)) (node (lf 401441) (lf 9371783759039157452854) (lf 401441) (lf 401441)) (node (lf 13282160193960214593576) (lf 1022424876948422668) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522863) (lf 1044913185855619086) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1630343) (lf 3391859) (lf 855768597904474138) (lf 1630343)) (node (lf 3825606697) (lf 1144026466142371916) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 9298140900131284402234) (lf 14698504387) (lf 14698504387)) (node (lf 141303419347121) (lf 138003474546720) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 711647915559436422) (lf 1035926879402246196) (lf 8560081975002093977638) (lf 711647915559436422)) (node (lf 12550824099) (lf 927853678659469358) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486509076) (lf 1080977167783460942) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577798361) (lf 1022435875957178438) (lf 16577798361) (lf 16577798361))) (node (node (lf 7895918115861830975622) (lf 1080976069815566412) (lf 140752253861950) (lf 7895918115861830975622)) (node (lf 12416639129) (lf 8043699249423435006004) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 9371981935014948159574) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 990899679556829196) (lf 3227913) (lf 3227913))) (node (node (lf 88521357582479) (lf 1144039658604183652) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042054213) (lf 100062001266742) (lf 55531042054213) (lf 55531042054213)) (node (lf 893003) (lf 124809334865934) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 720657310548230164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3359103) (lf 7969786161343779700768) (lf 1384583)) (node (lf 3154468875) (lf 117658348159062) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 9372080998813587701818) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 1022413883576811558) (lf 2056437) (lf 2056437))) (node (node (lf 9731956877) (lf 1080963973643681799) (lf 140748629196838) (lf 9731956877)) (node (lf 134702591025317) (lf 1144027563506122798) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 1135020364117311566) (lf 135804250415255) (lf 135804250415255)) (node (lf 1108019664322756792) (lf 17181671523) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10805780631) (lf 1135020364855738446) (lf 1044943972181196870) (lf 10805780631)) (node (lf 1024059) (lf 1135006070466052148) (lf 1024059) (lf 1024059)) (node (lf 1876069) (lf 9298239996915272777818) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 1153006176531857422) (lf 3195157) (lf 3195157))) (node (node (lf 10805829785) (lf 1144046255204073479) (lf 10805829785) (lf 10805829785)) (node (lf 98530627489893313900199942) (lf 1035927976699232310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 124804502634516) (lf 1958059) (lf 1958059)) (node (lf 3244369) (lf 120956211937300) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 8560117995003019984918) (lf 1335429)) (node (lf 12148088997) (lf 1080962877219536948) (lf 12148088997) (lf 12148088997)) (node (lf 5973286983) (lf 927843783457488954) (lf 5973286983) (lf 5973286983)) (node (lf 1941733) (lf 1130491477735243802) (lf 1941733) (lf 1941733))) (node (node (lf 11476770955) (lf 102263507337262) (lf 7969885240535582031904) (lf 11476770955)) (node (lf 25841409253391) (lf 1144040759793533030) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583932433) (lf 8412679180088710447180) (lf 7583932433) (lf 7583932433)) (node (lf 7852564533) (lf 140752723509296) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161240211) (lf 102263641866298) (lf 1153040263674527792) (lf 14161240211)) (node (lf 105015777091763) (lf 1144039658134208558) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311374549144) (lf 126450683084884) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529118) (lf 5903651734897633214476) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698111123) (lf 1035945568885194757) (lf 14698111123) (lf 14698111123)) (node (lf 139650796044470) (lf 9371981916323250487348) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407143297191) (lf 9372081028500401651824) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 855762000834707470) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1155205) (lf 3178857) (lf 7969714100451206758426) (lf 1155205)) (node (lf 819747502366670982) (lf 1080966175754420282) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302231115) (lf 1144016568389894202) (lf 5302231115) (lf 5302231115)) (node (lf 16175194319) (lf 1130500274231050272) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758472331) (lf 918833285130780677) (lf 1153018272636338212) (lf 13758472331)) (node (lf 3959857203) (lf 1144014369366392878) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 8855464088253328293964) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 124807321206846) (lf 2023655) (lf 2023655))) (node (node (lf 10256777027746147745798) (lf 112155823800325) (lf 140752253812792) (lf 10256777027746147745798)) (node (lf 9076626847213796245654) (lf 837768492375031860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139103053766861) (lf 8855419057754612645974) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304291885296) (lf 6789194529629104635916) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10805747853) (lf 126450683084805) (lf 10805747853) (lf 10805747853)) (node (lf 4765294659) (lf 8043699250522946633782) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404873) (lf 124803965763596) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424567) (lf 6789077440436839301140) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335879) (lf 3539315) (lf 140747823890458) (lf 335879)) (node (lf 11879653543) (lf 1035941174596911182) (lf 11879653543) (lf 11879653543)) (node (lf 5167996997) (lf 1080966172667281466) (lf 5167996997) (lf 5167996997)) (node (lf 1085498367919587504) (lf 1130531060557086752) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927828394254614662) (lf 1135006070465789959) (lf 828753597209968678) (lf 927828394254614662)) (node (lf 3825639475) (lf 112156629106734) (lf 3825639475) (lf 3825639475)) (node (lf 52232775720983) (lf 963883576398102606) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248985305) (lf 1044959921408114758) (lf 17248985305) (lf 17248985305))) (node (node (lf 1253401) (lf 1144026464598868044) (lf 891820484667686980) (lf 1253401)) (node (lf 1531963) (lf 8855355988668131672116) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 1026940568519573594) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178765) (lf 972854491634925580) (lf 3178765) (lf 3178765))) (node (node (lf 105014032031895) (lf 1080990363466727526) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926681115941660810297348) (lf 1144014369366638646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909355) (lf 140754333843470) (lf 909355) (lf 909355)) (node (lf 3162439) (lf 7010510426915794632724) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646725) (lf 3473791) (lf 7010591498306157215776) (lf 1646725)) (node (lf 12550758563) (lf 119857371414618) (lf 12550758563) (lf 12550758563)) (node (lf 6375989263) (lf 927853679867445324) (lf 6375989263) (lf 6375989263)) (node (lf 2056439) (lf 1022424878693253158) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 1144014369970962486) (lf 7969822198936891752496) (lf 11879456909)) (node (lf 1098979476296319124) (lf 138546787287086) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 972895731106496662) (lf 8855473096552094679118) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1024123) (lf 138004279394398) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 119855827861588) (lf 1044953867785846872) (lf 12416393365)) (node (lf 1564735) (lf 9298122882434240004148) (lf 1564735) (lf 1564735)) (node (lf 107598678058756990325784612) (lf 1135032458745249888) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326229) (lf 7231844330904412749838) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 1144052852877934716) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497987) (lf 8855464076158700388406) (lf 118210990497987) (lf 118210990497987)) (node (lf 2056363) (lf 140754333892628) (lf 2056363) (lf 2056363)) (node (lf 3424597) (lf 990876590483390486) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 1153009475603660822) (lf 90119)) (node (lf 12013854883) (lf 10603986990) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 9372080996614564446262) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389533805) (lf 1022418280549646358) (lf 8389533805) (lf 8389533805))) (node (node (lf 1646745) (lf 98966650789940) (lf 1153022670414479392) (lf 1646745)) (node (lf 11879620749) (lf 1144034162723766362) (lf 11879620749) (lf 11879620749)) (node (lf 130855776895174) (lf 9371873843126332932172) (lf 130855776895174) (lf 130855776895174)) (node (lf 2056403) (lf 137999850127398) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 927843786745823290) (lf 7969849220534656024624) (lf 1812111379)) (node (lf 31339772796967) (lf 1144031961552699438) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 117654187327572) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1152999579327774732) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 125351037140999) (lf 140753059414120) (lf 1269787)) (node (lf 8523341879) (lf 9298140896832749518900) (lf 8523341879) (lf 8523341879)) (node (lf 134705543946405) (lf 1135039055815114848) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293463) (lf 1153009475066789902) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3514795) (lf 990900779739562006) (lf 1204363)) (node (lf 56628003282983) (lf 100066162114614) (lf 56628003282983) (lf 56628003282983)) (node (lf 729161) (lf 8486430117691059191866) (lf 729161) (lf 729161)) (node (lf 8523751535) (lf 1022424877887946778) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 131950321729582) (lf 990910676015448096) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 918833285130780718) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716473472877395984) (lf 981896875395989580) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16980549861) (lf 1022425979412856888) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836929063844724740) (lf 1080966174076698682) (lf 7969849224932702535736) (lf 10182836929063844724740)) (node (lf 135802505339063) (lf 1144046255204073518) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696389844702937114) (lf 1135032458745249876) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358953151) (lf 6493974566855176880140) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120407194820755) (lf 1135024762902249558) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 837769591886659638) (lf 516145) (lf 516145)) (node (lf 9076870067985174806694) (lf 1022405085738827788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211559) (lf 990900779202691086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 122887) (lf 3285391) (lf 990888685379911706) (lf 122887)) (node (lf 1384489) (lf 963882481047224396) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 8855401027962940342330) (lf 13893214411) (lf 13893214411)) (node (lf 1974385) (lf 1022424878290599968) (lf 1974385) (lf 1974385))) (node (node (lf 9961448974183116652550) (lf 98961684070407) (lf 972867685774458916) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 981886979388424238) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 9371981929517390020684) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783927) (lf 1022425980218163268) (lf 17114783927) (lf 17114783927))) (node (node (lf 118208171548823) (lf 112159246516300) (lf 990900782423916606) (lf 118208171548823)) (node (lf 3825655849) (lf 8486340042399976734772) (lf 3825655849) (lf 3825655849)) (node (lf 53332690034775) (lf 1080981565830070358) (lf 53332690034775) (lf 53332690034775)) (node (lf 3416479) (lf 990893082486964236) (lf 3416479) (lf 3416479))) (node (node (lf 120957017735316) (lf 138547525812320) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624729795) (lf 9298077847537477845046) (lf 13624729795) (lf 13624729795)) (node (lf 15638241481) (lf 1022401787338113038) (lf 15638241481) (lf 15638241481)) (node (lf 3309881) (lf 6125039689778361270292) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335897) (lf 3375485) (lf 7010510433512864399392) (lf 335897)) (node (lf 15637749925) (lf 10603987028) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 9298185936127558189114) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 1022424878559035428) (lf 958563) (lf 958563))) (node (node (lf 139279) (lf 837769595309211702) (lf 1153025969352065062) (lf 139279)) (node (lf 3557072917) (lf 113255335444526) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 981897974907617358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248887001) (lf 138003205570648) (lf 17248887001) (lf 17248887001))) (node (node (lf 2214797333) (lf 113258758144078) (lf 140752253911108) (lf 2214797333)) (node (lf 105015911276699) (lf 8855364995867386429492) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 8486529214475047567450) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 666610816484802574) (lf 3326221) (lf 3326221))) (node (node (lf 855771900802187406) (lf 1144040758115811430) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412634141899923931268) (lf 9298122883533751631926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 1022413882368851988) (lf 1941731) (lf 1941731)) (node (lf 3375437) (lf 990893083023835156) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 747680007824130070) (lf 155659)) (node (lf 10773132748219717271556) (lf 819754098831573044) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486430125394151096454) (lf 8043699252721969889338) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 1022435872735952918) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 131951999623280) (lf 1153025968949411872) (lf 1006739467)) (node (lf 96768433094796) (lf 138549069316192) (lf 96768433094796) (lf 96768433094796)) (node (lf 130855776862350) (lf 1026932871938080844) (lf 130855776862350) (lf 130855776862350)) (node (lf 1728691) (lf 1022418282294476848) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 963872583764852794) (lf 7969876242132420296752) (lf 10403094675)) (node (lf 30239992635415) (lf 1144034160575987758) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332377) (lf 1144031961552699476) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436586065756268) (lf 7969660049559096819724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1270064574753816586) (lf 131948912214023) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 69823216705583) (lf 1080962874132398132) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 9371981942711529554020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 1153012773601722382) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3457381) (lf 1153040261929697302) (lf 1597587)) (node (lf 56628540203047) (lf 1144014371514466358) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 963872580610719802) (lf 14564270279) (lf 14564270279)) (node (lf 7449927759) (lf 137999044821018) (lf 7449927759) (lf 7449927759))) (node (node (lf 1206973497100812292) (lf 139646903238702) (lf 120957017243680) (lf 1206973497100812292)) (node (lf 7583703087) (lf 1135006070465789998) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 9298140910026889052236) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 138001058086968) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516071190675) (lf 1135009369605242938) (lf 1153025970560024632) (lf 99516071190675)) (node (lf 100617327796375) (lf 8043600170231632674868) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 1144040757645852756) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118619838) (lf 7969714092754625363980) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 8043618172539877081226) (lf 1035947767908483077) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228259873) (lf 8486340043499488362550) (lf 4228259873) (lf 4228259873)) (node (lf 62129454243881) (lf 1022413881831981068) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408175) (lf 1153040261392826382) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1171591) (lf 3457393) (lf 1153022670011826202) (lf 1171591)) (node (lf 7046766631) (lf 1035940075085283404) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 8412697184591615311930) (lf 13893198019) (lf 13893198019)) (node (lf 141303419363561) (lf 1022435873407041568) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87420906365067) (lf 1026919677798285319) (lf 7010555472807673069606) (lf 87420906365067)) (node (lf 12550856883) (lf 1080966172666970158) (lf 12550856883) (lf 12550856883)) (node (lf 12544182333624451366932) (lf 981897974504915022) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17249001705) (lf 1044959921273897028) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782145171) (lf 1035940073407561804) (lf 972881979425620030) (lf 118209782145171)) (node (lf 101717107974297) (lf 7600977391653600460852) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701911) (lf 9371972927815693402198) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 990896381021896716) (lf 3383707) (lf 3383707))) (node (node (lf 88521357615255) (lf 1080989263955099748) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 9298086854736732602422) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 1022421578547707918) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3350935) (lf 7305631310497920057364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1106053) (lf 3473789) (lf 1153012774809681952) (lf 1106053)) (node (lf 1400875) (lf 138549069316180) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 9371981919621785370682) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 679987) (lf 1044959919126413348) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 981884783385329718) (lf 8560262118987189125158) (lf 3288604689)) (node (lf 101716973740181) (lf 1035941170838618158) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 1026933971449806926) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153056760913527000) (lf 15235514462) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 5972959257) (lf 1080977169192976462) (lf 1153040265150922822) (lf 5972959257)) (node (lf 1126002723126591642) (lf 98962489638964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892579) (lf 8855473103149164445786) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 1153003977508569102) (lf 3260687) (lf 3260687))) (node (node (lf 6509830169) (lf 1135039055815114759) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 8855419040162426601526) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 1022425976996937748) (lf 1958115) (lf 1958115)) (node (lf 3457359) (lf 1153025968144105492) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 1153018271696814102) (lf 548883)) (node (lf 12148056227) (lf 98966650388532) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 8855355991966666555450) (lf 1646665) (lf 1646665)) (node (lf 1974509) (lf 1044959918186889238) (lf 1974509) (lf 1974509))) (node (node (lf 5033385995) (lf 138549069316103) (lf 882793494203629600) (lf 5033385995)) (node (lf 129753781928076) (lf 1144039660281905252) (lf 129753781928076) (lf 129753781928076)) (node (lf 7584096335) (lf 1144026463994544204) (lf 7584096335) (lf 7584096335)) (node (lf 8389566549) (lf 124809335144496) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 102261024309253) (lf 1153030368069730352) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 139646433230894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210304249880) (lf 1135026961187029076) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1153060609606910172) (lf 6493929530858903093260) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550660251) (lf 981902375571374166) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 9371972909123995729972) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 9298240003512342544486) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 990893082621181966) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3424615) (lf 140747555454998) (lf 172037)) (node (lf 127004935774371) (lf 981886983952089146) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638143177) (lf 1035930175722389562) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 1022408385615937568) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 819754097288069172) (lf 140748226543648) (lf 9731940491)) (node (lf 131953274978448) (lf 100062001020974) (lf 131953274978448) (lf 131953274978448)) (node (lf 14698602707) (lf 1080976068271931468) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 1022424880303865918) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1144016568389681159) (lf 972878680890736696) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9371765743541136310324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820175514) (lf 981902372954128470) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141304359002353) (lf 6494001588452941152268) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10403094669) (lf 1144034161180262490) (lf 10403094669) (lf 10403094669)) (node (lf 3825606689) (lf 7600977392753112088630) (lf 3825606689) (lf 3825606689)) (node (lf 132506789404901) (lf 1022425976460066828) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309873) (lf 140747018584078) (lf 3309873) (lf 3309873)))) (node (node (node (lf 57349) (lf 3424627) (lf 1153025968546758682) (lf 57349)) (node (lf 7046832169) (lf 963883580558852174) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 9371927876426256826426) (lf 14698504331) (lf 14698504331)) (node (lf 141303419314353) (lf 124805307940896) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7600770206283894702214) (lf 1080962875541815348) (lf 1153018272770555942) (lf 7600770206283894702214)) (node (lf 12550824083) (lf 112155823800366) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1135020364117213262) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 124809335324742) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026202252887867526) (lf 1135019265209892940) (lf 140750239809598) (lf 7896026202252887867526)) (node (lf 12416622761) (lf 918833286473154612) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451407) (lf 9298239994716249522262) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 882782499087351820) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282391) (lf 1144039658738401380) (lf 105014166282391) (lf 105014166282391)) (node (lf 55531042086981) (lf 1026920777310175286) (lf 55531042086981) (lf 55531042086981)) (node (lf 892971) (lf 124804099981326) (lf 892971) (lf 892971)) (node (lf 3457347) (lf 8560009907512451268628) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1646727) (lf 3383707) (lf 990888685782564896) (lf 1646727)) (node (lf 1400995) (lf 1080981568917209174) (lf 1400995) (lf 1400995)) (node (lf 5302214671) (lf 927853679062138956) (lf 5302214671) (lf 5302214671)) (node (lf 2007267) (lf 1022418281623388198) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 1135007170581987382) (lf 7010591507102250238000) (lf 10805715087)) (node (lf 134702591025301) (lf 119852807913518) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1144027563506270286) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760108089528) (lf 17181728988) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 12416393367) (lf 1144027563506122757) (lf 140750776680518) (lf 12416393367)) (node (lf 8389091381) (lf 1144013269855010868) (lf 8389091381) (lf 8389091381)) (node (lf 57731139018789) (lf 9372026973210245202010) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 6051252710184853962766) (lf 3227925) (lf 3227925))) (node (node (lf 10805829777) (lf 1144046255808168048) (lf 10805829777) (lf 10805829777)) (node (lf 98531217785703672605851654) (lf 1080963973644025910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 137998642167828) (lf 1859787) (lf 1859787)) (node (lf 3260753) (lf 140752253517844) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 990896381692985366) (lf 1138823)) (node (lf 15369314469) (lf 1135006072748081204) (lf 15369314469) (lf 15369314469)) (node (lf 7047028807) (lf 7896134307331279798330) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 1022407285701640218) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624254603) (lf 102263641554990) (lf 990900780410650656) (lf 13624254603)) (node (lf 34637770711055) (lf 1135039058096914544) (lf 34637770711055) (lf 34637770711055)) (node (lf 7584096329) (lf 8486466156383682871372) (lf 7584096329) (lf 7584096329)) (node (lf 7852433461) (lf 140749300523056) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 1026922978548154426) (lf 120958090985520) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1080990361923141678) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 131948912312404) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 7010456379322219577356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627467) (lf 1035945571099918422) (lf 12550627467) (lf 12550627467)) (node (lf 1144019321196298398) (lf 9298239976024551850036) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 135805189808295) (lf 1022395190134030348) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 1153025967741452302) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1220741) (lf 3309929) (lf 990879889286758426) (lf 1220741)) (node (lf 1035920284480454790) (lf 1135009371282964538) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 8043744288718243676218) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 1022418281220735008) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187981) (lf 918833288956182580) (lf 990893084097576996) (lf 1187981)) (node (lf 3557187619) (lf 918836583665713198) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 9298185946023162839116) (lf 14698569875) (lf 14698569875)) (node (lf 2023639) (lf 1044959920871243838) (lf 2023639) (lf 2023639))) (node (node (lf 84023517546404981246148614) (lf 112155823800327) (lf 140749837156408) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 7896044232040197341236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 9298140915524447191126) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 7231916387398939181068) (lf 3187075) (lf 3187075))) (node (node (lf 14832378005) (lf 126452897726560) (lf 14832378005) (lf 14832378005)) (node (lf 97322144410151951708749891) (lf 918834385984782390) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 132506789404841) (lf 137998105296908) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473719) (lf 7969669061156398088212) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598023) (lf 3252619) (lf 6493992592248802672672) (lf 598023)) (node (lf 12416524455) (lf 1080977170870698062) (lf 12416524455) (lf 12416524455)) (node (lf 5167947789) (lf 1135009369001033786) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011731837104) (lf 140752723378208) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187857) (lf 1135006071204577332) (lf 8560118003799113007142) (lf 1187857)) (node (lf 3557187605) (lf 1026932871938015278) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 8486466157483194499150) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985273) (lf 140754334302278) (lf 17248985273) (lf 17248985273))) (node (node (lf 1677910037) (lf 113258758045774) (lf 8560181070686570725444) (lf 1677910037)) (node (lf 4228341787) (lf 9298077846437966217268) (lf 4228341787) (lf 4228341787)) (node (lf 6510338081) (lf 1035947767908532314) (lf 6510338081) (lf 6510338081)) (node (lf 3195149) (lf 120955675066380) (lf 3195149) (lf 3195149))) (node (node (lf 105014032031887) (lf 1135033558256893957) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342723) (lf 8043744286519220420662) (lf 112713432342723) (lf 112713432342723)) (node (lf 811083) (lf 1022405086275698708) (lf 811083) (lf 811083)) (node (lf 3211591) (lf 6789194534027151147028) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253521) (lf 3506559) (lf 7969822190140798730272) (lf 1253521)) (node (lf 12550758539) (lf 1026940572411920474) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 8412643151291691417676) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023651) (lf 1022425978204897318) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 918836583665713157) (lf 990893084902883376) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 139646433132590) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068054) (lf 9298194954321929224270) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1040507) (lf 17181728862) (lf 1040507) (lf 1040507))) (node (node (lf 14563877013) (lf 6443139077) (lf 140751984640088) (lf 14563877013)) (node (lf 4228341815) (lf 9371909858729212428340) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 1144039658134208608) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162391) (lf 7305631307199385174030) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 100066161770542) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 9298185933928534933558) (lf 118211393167559) (lf 118211393167559)) (node (lf 1663147) (lf 1022405086409916438) (lf 1663147) (lf 1663147)) (node (lf 3473749) (lf 693636812295585814) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 738672808569372694) (lf 155655)) (node (lf 8338730055520019054755) (lf 126454441230382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 7600977394952135344186) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194637) (lf 1022421579084578838) (lf 7584194637) (lf 7584194637))) (node (node (lf 1646761) (lf 113260301967438) (lf 7969849211738563002400) (lf 1646761)) (node (lf 15906250917) (lf 125354929586272) (lf 15906250917) (lf 15906250917)) (node (lf 113813011087502) (lf 963882476215369804) (lf 113813011087502) (lf 113813011087502)) (node (lf 2056371) (lf 1044959919260631078) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 927843786880041018) (lf 990896383437815856) (lf 1812127763)) (node (lf 34638441930791) (lf 119853210615854) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 1026938369496236116) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056411) (lf 5903624713299868942348) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707987) (lf 126450682986501) (lf 140753058463838) (lf 50031738707987)) (node (lf 8523341871) (lf 9371927873127721943092) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 1144046255204073568) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 1153011674090078222) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3375461) (lf 891795195900248086) (lf 1335435)) (node (lf 56628540153895) (lf 1026920781202620470) (lf 56628540153895) (lf 56628540153895)) (node (lf 860233) (lf 8855364999165921312826) (lf 860233) (lf 860233)) (node (lf 7584211023) (lf 1022425977399590938) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 131948911902727) (lf 972865486751203360) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 981883680853491758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473472743178256) (lf 8412697194487219961932) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 16980549813) (lf 1022435875017654328) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182981044251920580612) (lf 1080966172666970119) (lf 990896383974686776) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 1144052852273938478) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388194831515674) (lf 1144039658134208596) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358887615) (lf 6789122472035066576908) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776331) (lf 1144031962157006934) (lf 102815008776331) (lf 102815008776331)) (node (lf 516129) (lf 8043618185729653817398) (lf 516129) (lf 516129)) (node (lf 1908841) (lf 1130491476795719692) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 1153030365788028942) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3375473) (lf 1153018271965249562) (lf 188423)) (node (lf 2751782949) (lf 981896879556739148) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 9298122885732774887482) (lf 13758980291) (lf 13758980291)) (node (lf 7584211049) (lf 1130511269347491872) (lf 7584211049) (lf 7584211049))) (node (node (lf 9961593089371192508422) (lf 981883683739484212) (lf 140752253648932) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 102261024309294) (lf 12550840499) (lf 12550840499)) (node (lf 64327403610133) (lf 9298239989218691383372) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 1022435875822960708) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 1026932871938015237) (lf 891817186132803646) (lf 118209782161559)) (node (lf 3825655833) (lf 8855274923874838855732) (lf 3825655833) (lf 3825655833)) (node (lf 53332690034767) (lf 1135024762163822678) (lf 53332690034767) (lf 53332690034767)) (node (lf 3449251) (lf 828739303558807564) (lf 3449251) (lf 3449251))) (node (node (lf 120957017735308) (lf 139647037456480) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161600707) (lf 9371864823832450269238) (lf 14161600707) (lf 14161600707)) (node (lf 15638241449) (lf 1022405085873045518) (lf 15638241449) (lf 15638241449)) (node (lf 3391803) (lf 6493974571253223391252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598041) (lf 3391869) (lf 7969741125347505913888) (lf 598041)) (node (lf 12416589993) (lf 125354929586260) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472097464516) (lf 9371972912422530613306) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958547) (lf 1022425978070679588) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 918834388602028086) (lf 891803991993270310) (lf 2214731789)) (node (lf 7852171285) (lf 963883575726948398) (lf 7852171285) (lf 7852171285)) (node (lf 103367511405016791359471638) (lf 8855419053356566134862) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248886969) (lf 1044959922616074328) (lf 17248886969) (lf 17248886969))) (node (node (lf 3825410069) (lf 1026933973798649934) (lf 140750642462788) (lf 3825410069)) (node (lf 1126004372998078634) (lf 9298086853637220974644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 843875) (lf 8855464095949909688410) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 1153002877996924942) (lf 3162383) (lf 3162383))) (node (node (lf 855771900802154638) (lf 1144040758250029158) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1026930679425286276) (lf 9371909859828724056118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056429) (lf 1022418280415428628) (lf 2056429) (lf 2056429)) (node (lf 3440973) (lf 7969849205141493235732) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 6789194535126662774806) (lf 286731)) (node (lf 10773348921001831055364) (lf 837768497341087796) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 918836585008037946) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 124809334931478) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812045835) (lf 131951999639664) (lf 7305793446681575456800) (lf 1812045835)) (node (lf 129754184630436) (lf 139648580960352) (lf 129754184630436) (lf 129754184630436)) (node (lf 1071970524325265550) (lf 1035940071327039564) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9224480056518695862450) (lf 1130504673351368752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 963872583899070522) (lf 990899681972748336) (lf 12013707411)) (node (lf 34638307581975) (lf 125351037239342) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 119853210615892) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224719069) (lf 990873291277369356) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10404369013426299748362) (lf 131950455947348) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 69823216672815) (lf 1135006070466150452) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 9298240002412830916708) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 6789194530728616263694) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3506533) (lf 120956346155030) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 918836589168787514) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 981886979388637242) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 1044959918455324698) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797105876965343236) (lf 139646432821255) (lf 1044956070567280672) (lf 9887797105876965343236)) (node (lf 11216124826914795094032) (lf 837769590141796398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 9371927886321861476428) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 1044959920468590648) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 1135009369000722439) (lf 990899682509619256) (lf 12147925139)) (node (lf 105015642742935) (lf 819754094670823476) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 1135039055815114836) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061709118554302) (lf 720652912501719052) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805797013) (lf 1035947770123173978) (lf 10805797013) (lf 10805797013)) (node (lf 466993) (lf 8855274924974350483510) (lf 466993) (lf 466993)) (node (lf 62129454227497) (lf 1022418279878557708) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440943) (lf 120955809284110) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7231979445490303877146) (lf 1237127)) (node (lf 3825541157) (lf 1080976071359070284) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 8486484160886587736122) (lf 14698537163) (lf 14698537163)) (node (lf 141303419363505) (lf 1130522264463933472) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 113810124972175) (lf 1026919680147488820) (lf 990888686185218086) (lf 113810124972175)) (node (lf 12282388643) (lf 1135009369000722478) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623764) (lf 113256140800078) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249001689) (lf 140752723673156) (lf 17249001689) (lf 17249001689))) (node (node (lf 118209782210711) (lf 1080976068271767557) (lf 1153040264614051902) (lf 118209782210711)) (node (lf 12416639157) (lf 918833285667848244) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701903) (lf 8855473100950141190230) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178761) (lf 855760901323079692) (lf 3178761) (lf 3178761))) (node (node (lf 88521357615247) (lf 1135032459349426276) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042021443) (lf 9371873831031705026614) (lf 55531042021443) (lf 55531042021443)) (node (lf 909421) (lf 1022424877082640398) (lf 909421) (lf 909421)) (node (lf 3473729) (lf 7969714097152671875092) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1187975) (lf 3506557) (lf 6789194540624220913696) (lf 1187975)) (node (lf 3154468899) (lf 139648580960340) (lf 3154468899) (lf 3154468899)) (node (lf 8707854107422429315212) (lf 9298239979323086733370) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 140752723410980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270353) (lf 1035927978913873974) (lf 120957419896870) (lf 270353)) (node (lf 99517816152213) (lf 1080977167783411758) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 1035941170838765646) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153056760913526968) (lf 16846127198) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 5973155865) (lf 1080977169327194190) (lf 120959567380550) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 1026919677798547508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 9298194960918998990938) (lf 1859779) (lf 1859779)) (node (lf 3326223) (lf 5903651735997144842254) (lf 3326223) (lf 3326223))) (node (node (lf 6509830161) (lf 1135039056553410672) (lf 6509830161) (lf 6509830161)) (node (lf 56630687899719) (lf 9298140897932261146678) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056431) (lf 1022435872601735188) (lf 2056431) (lf 2056431)) (node (lf 3178833) (lf 891794096388620308) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3473755) (lf 990893083158052886) (lf 548899)) (node (lf 15369281699) (lf 981883685417205812) (lf 15369281699) (lf 15369281699)) (node (lf 4899528773) (lf 9298077849736501100602) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 140754333909014) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 139648581034110) (lf 8560172043696106668064) (lf 9597722763)) (node (lf 129754184581260) (lf 1080990365010231398) (lf 129754184581260) (lf 129754184581260)) (node (lf 7584096333) (lf 8043744298613848326220) (lf 7584096333) (lf 7584096333)) (node (lf 8389566517) (lf 1044959919931719728) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 102263507648570) (lf 990910677089189936) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1080989262411497518) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 1144034160575987796) (lf 14564384969) (lf 14564384969)) (node (lf 1139548161054703836) (lf 675616916227932172) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698143899) (lf 117656804655190) (lf 14698143899) (lf 14698143899)) (node (lf 140200551833759) (lf 8855473082258443518004) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563297027211302) (lf 9372026979807314968678) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 1153022669206519822) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3457383) (lf 6493974574551758274586) (lf 303109)) (node (lf 127005875314855) (lf 102265185370170) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874296258756) (lf 1080966172667183162) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175194343) (lf 1130494776672829472) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155211) (lf 837768495663366196) (lf 1153049058693939232) (lf 1155211)) (node (lf 1466419) (lf 1080963973643681838) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1135019264605683788) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 1022435875420307518) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 1144016568994218042) (lf 1153040264211398712) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 7527109350565335220276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 8412697199984778100822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067249) (lf 7010510422517748121612) (lf 17249067249) (lf 17249067249))) (node (node (lf 14832328853) (lf 125351037239303) (lf 14832328853) (lf 14832328853)) (node (lf 1441185969377509408) (lf 918834385179476022) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15638257893) (lf 1022435872064864268) (lf 15638257893) (lf 15638257893)) (node (lf 3424565) (lf 1153049057485979662) (lf 3424565) (lf 3424565)))) (node (node (node (lf 139271) (lf 3473779) (lf 120956614590490) (lf 139271)) (node (lf 7046897705) (lf 981897979068366926) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 1026922976333529146) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153054011731837160) (lf 137999447474208) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 927820697673220230) (lf 1080962875676033076) (lf 7010591501604692099110) (lf 927820697673220230)) (node (lf 6863008549520194945170) (lf 963882476215304238) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 1144027563506171982) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577667257) (lf 124807858077766) (lf 16577667257) (lf 16577667257))) (node (node (lf 7896026205551489900678) (lf 1144026463994478597) (lf 1153049060707205182) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 8412634130898297126964) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 9372026971011221946454) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293449) (lf 8560172032700990390284) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282383) (lf 1080990361923141637) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 1080963973643927606) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909411) (lf 137998239514638) (lf 909411) (lf 909411)) (node (lf 3260741) (lf 1153009475469443092) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187973) (lf 3408255) (lf 792721501656055840) (lf 1187973)) (node (lf 1532075) (lf 1135024764445753430) (lf 1532075) (lf 1532075)) (node (lf 6375989319) (lf 7896134317226884448332) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1022421580158320678) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 1135007170716205110) (lf 7231952435987167510576) (lf 11879456911)) (node (lf 828761849185206420) (lf 6443139118) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804116066455) (lf 9298185947122674466894) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153055660596461752) (lf 17181925596) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 14563877015) (lf 1144027564110495822) (lf 120960775340120) (lf 14563877015)) (node (lf 1024053) (lf 8043744285419708792884) (lf 1024053) (lf 1024053)) (node (lf 107598678076773038304280644) (lf 9372081016405773746266) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 6493974567954688507918) (lf 3277077) (lf 3277077))) (node (node (lf 88521290481808) (lf 1144052852743716988) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821735768226848774) (lf 1135007169977778230) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859755) (lf 1044959918052671508) (lf 1859755) (lf 1859755)) (node (lf 3342673) (lf 140747421237268) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 855766398881218582) (lf 1204359)) (node (lf 15369412773) (lf 1144013272002838580) (lf 15369412773) (lf 15369412773)) (node (lf 598085) (lf 8043708259921224646714) (lf 598085) (lf 598085)) (node (lf 2072813) (lf 1022408385213284378) (lf 2072813) (lf 2072813))) (node (node (lf 10403045515) (lf 113258757996590) (lf 891800693458386976) (lf 10403045515)) (node (lf 91276186993368266130636814) (lf 1144046257351671920) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7584096273) (lf 8855401037858544992332) (lf 7584096273) (lf 7584096273)) (node (lf 2072821) (lf 140754334122032) (lf 2072821) (lf 2072821))) (node (node (lf 1220629) (lf 1026922978682372154) (lf 140752253747248) (lf 1220629)) (node (lf 101717107957911) (lf 1135033558256893998) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 138546787385428) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 1153006176397639692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14698111115) (lf 1080981567239487574) (lf 14698111115) (lf 14698111115)) (node (lf 139650796044446) (lf 9372026952319524274228) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 1022398488668962828) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 7305793436785970806798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3359083) (lf 720660609083113498) (lf 1351813)) (node (lf 8486322021408760414342) (lf 1144016570537721914) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 963872581281824826) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 1130504672277626912) (lf 16040911055) (lf 16040911055))) (node (node (lf 13758505101) (lf 918833285130780679) (lf 990896382632509476) (lf 13758505101)) (node (lf 3557187603) (lf 927843783054671918) (lf 3557187603) (lf 3557187603)) (node (lf 981902380672499858) (lf 9371972922318135263308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023607) (lf 140752723623998) (lf 2023607) (lf 2023607))) (node (node (lf 10256777044238889312262) (lf 112159246417996) (lf 990899682912272446) (lf 10256777044238889312262)) (node (lf 9076653868811560468630) (lf 8043618184630142189620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 9371927891819419615318) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 990888684440387596) (lf 3195139) (lf 3195139))) (node (node (lf 14832377997) (lf 131950321729632) (lf 14832377997) (lf 14832377997)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 15638257865) (lf 1044959917515800588) (lf 15638257865) (lf 15638257865)) (node (lf 3522871) (lf 675621314274443284) (lf 3522871) (lf 3522871)))) (node (node (node (lf 204817) (lf 3449251) (lf 990882088712699936) (lf 204817)) (node (lf 15637749927) (lf 1135020366399242318) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 1144016568389992506) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1153054011731804336) (lf 140754333990944) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1140973581) (lf 1144013270325116980) (lf 1153022670817132582) (lf 1140973581)) (node (lf 3825639461) (lf 1080976068271767598) (lf 3825639461) (lf 3825639461)) (node (lf 52232641372183) (lf 8855401038958056620110) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443580633) (lf 124809335472216) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214797335) (lf 963883579015348302) (lf 972885277960503364) (lf 2214797335)) (node (lf 3959840795) (lf 9371864822732938641460) (lf 3959840795) (lf 3959840795)) (node (lf 6510288929) (lf 1080983764853325914) (lf 6510288929) (lf 6510288929)) (node (lf 3244301) (lf 140752253452300) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 1135033558861054054) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907840311491) (lf 963870382258569270) (lf 125907840311491) (lf 125907840311491)) (node (lf 614443) (lf 1130491477332590612) (lf 614443) (lf 614443)) (node (lf 3227975) (lf 990888684977258516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384593) (lf 3539327) (lf 990893083829141536) (lf 1384593)) (node (lf 11879669925) (lf 1035947771666677850) (lf 11879669925) (lf 11879669925)) (node (lf 100949364644899552838074382) (lf 8486430127586663841868) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023635) (lf 1022435873809694758) (lf 2023635) (lf 2023635))) (node (node (lf 792721505079378060) (lf 918836587491065914) (lf 828759094768107568) (lf 792721505079378060)) (node (lf 1098977826827436180) (lf 981902372551442478) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 9298239990318203011150) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 17181925470) (lf 1007707) (lf 1007707))) (node (node (lf 12416458905) (lf 8926265428) (lf 1153049062452035672) (lf 12416458905)) (node (lf 4228341807) (lf 981883681256456244) (lf 4228341807) (lf 4228341807)) (node (lf 134705812644005) (lf 1080990361923141728) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211543) (lf 7969714093854136991758) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 102265185058862) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 9371972910223507357750) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023323630321834) (lf 1130491477466808342) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490133) (lf 6789122477532624715798) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p36978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c14384839ea5930acc04452c787023b0a962c18301114b0e8cd86950ba61c32960c4b5078e102a956c7070a6a14cc2f892aca57f06548d552bd85aa0b4c92e52bb8e0a1b0431e872aa5731c041c588728e431bfc2a48720a56f03f40fb480390be200a937c6250aa61abc93747c98fa61f2295ac7bd2567213c41b52b1832e078a390c3810e414abe204859ea55b19fc39852ab895e151429052318ace48c2954c6ad0c561c6a953c5f50d1214da952c3f10b254a8e2d4864aa5431114233529f8e1246341b6918f05a60b54930478990c21e22908d21100d5463638485fd04f609f48c647c5903a1f1294ec6130cad1d36312874c9087189438d45e19086178292fc6390e51494e30a844f24f54916361872890cf1c2434682d305aa497c29c47458e8a219a411c6ff087a1834922474d8dfe208c3a69252a537065494252998c42204294bc27710230304149474d90221c6c3a6866310ca1c3294ac8751021494e37f85250a46176492952938dfa1c82948c6310e414a3e31c872ea51b18ec8f548738d621c7a411c6fb10e621dc3a6874510ca204c94647498e92208a946c5250a46174c333870ca517044c0ac5289845a438a913c709059a489a943c50709c94a1638482cd07220da2941c709072a1cc2940c0c303c149fe061848aa4fb1c240d5919e8a031b2c0a7833e89f7140433f84fa8e3b18cc37e86b1071e1c7293dc63b0bfd49e6228844d006149de37e870d243649d637e86ad0c561c722cbc5670b2d49ce2b6863f08121b1c2d25247888a491a938c25f04b21622937d19d0e3520fe3a6883f0bc149b62b68571047920663a48818a4d71c2438b52698c1a499e2aa86fd24ca1c34432874d102221cc8df52658aaa10fc31886fd0cc6199c38d8d6d0a41498e4348812a4c3115492fc4530061497622584470061496e38d8d6d9ada204a92cc0a70792046c01852578c3e0a3a92ad23510f1494e334871aa4a315bc2b88030a49f1abc2ab871a8fd3213c3f4524d8346069c018524b8c96219c43488488e7b1cf43b380c6862f0d1c18b815f076d49268ca8846a48f18848f5524590ee1d1440988730e9a219438686670a41490e31292418dfa1c7291fc56b0d4a185c2c4523d8ad6186c8f5523b8d96053c19c521ba43621ca3d9c68d0a051d2e3a587b28e8f1bf439188790e8e1eec13882c1245248e61d78312a46f1ebc91ac85f106948ce13882a0908321042f0523187e2165a917c837109e2012916c295245703ec15a52298e46485c150522787220d9a912c0c10529488e25584e2a44312d4365814f0a051c6e37e871aa43f09c415682a0a43b204490dc87510c91ec642787b0a4331bf4138838d054e1c8c90bc7b1109e21ea90ac10b0265484e028823aa42321143aa520f877e1032906c03f04b207f4110520b86460d62180c03902d2131409542f785ee19e4180520980a2096c11d52078ee648164318792a40712d429952018222043c34751ff858e0d9a8fec1510d96054a8fdc2c506713f8e340868d09f10b6e16e82db1fc547e601e817b011147862cc842f23c147de2b6859b0bfd47d635182faa3e7014c1e28445081547c60288275047947be8f585ff0e0e06b28f6c25b04b20a3a84bc427083e425a8f5c70904ee17fa8f4c63f23cf11142ff51e180a247828f2c3210731478e028825d0111478611f802f081d477e029842f0111477632490b6a3b70d648ecc6a305fd475e0d782fea3ab06ec17f479b90c61e6a8e8c25923a1474e0bf81f6a3a301440fe823ea39f014412d8240a39b0044002800100d60fcc3a787db90c21f6a8e3c277052a06e41b651c18e06185c3528712a37301f428d51a18956141c27151918d7a145c27c518b834a06a40184d97896a1c1c8d0853908a610323e3c6fd05821ac41b187c70e3935b63a288769983462c29c4b97880600c258ec14f09f92a5e54b8d97172e21943a6881110e634a48e386fd232233048dc8d6d095a46fc8e08b1d19f546e6383853d237146468e39191233635b40cb8b1d092233ea8dbc0c303c9464621e843b1ada33ec0cb8b1c972f46446ca8d970dfa46dc6948b970e1a183466051c3858e0bfa5cbc0c10c421a5438686091b160ddc5cb821f052a09dc1b98c68a3231a7c6cb8a970dfa187c38191c70e2e4644409874510ee470a8e5c7030c3e1a7c38951b9832e1bf48e385350a66113c25a91b8a39315ac2c351a98f0221743b551938d961a3a58ed1c70dfa2c746a786af23512c7658e91af1ad92c768e386fd232619a429085d91639471e2a4854f0a9a35b467d8d4f238b1c1c0cb91a0a387469c58ec721070e2c728e0c185032e148c6b651938dfa1c6c2ec9192a37f1bf4318843f0e3619a429051b99a9e33ec35786310e35464637e853f1ada15248c891b88fa31d2c3e851bd88621bb28ddd195103d46e629f85411ada330421e8520a36f1a5469451b587be00c28d9c21b011146c638384b5089e14c28d7c70723411f1e43b88690f8d46b637e881110261d343a2886510ee1c342e7871aa35709dc1b551a98e36469e3198b1ca34b1d9c43087eea3470b341d051a1889e467e25a8538a33b178443b884190d221028cdc6ff233312b42905197877e10ac35083e6a32b21d443951938a4246462568d28a31f14dc346836ca31b14dc8c5c4bb097a00c28c4c6c50e61) (ReplayFast.packedGroup 6 0x3b5a036c83506024b5c4aa8eb30e3201b400d807925fe4c4c745823b07364c348729315262f0dcc44d531586e6248411688e2a6270dcc45b5311807a00fc9874955a62225544165311a6221ae4738803d007e4c3c1ca8884916700f401f930f11654c4601e803f11be4c3e35191c2a61b16e435d8dc2a61718ec32e53098c6e1962981c4af0aa6148a3f6c84f0fd94bfe1c3838111354b862a9871aa5af0ddc41a52d5898a4c0a768c4eb0d1d0b5e16b868e9d171a8c96a494da56a4b7a449c5fd052920d64a685b913be22a431785a700821e644e7856506023a2c44988f50d6a08b42ca883510be1ebc96b88a9007600fc1548ed105414b7e15c83430625385e2f9865c9127224c96a8e169bf700ec01f829491271afc03c806d129a16e400d823d0cf21a8c37088d9066e224c1c88dfaa5ab00f401f82c525a93a2e1c38e8b0d7227da96bc03b007e0a5a96ac34f05f94b3e1238e86a59b4bfc0354edd80d64bfc0594ed184da0a52759c03b007e09dc14a4e8b86f60e1c4fb8e718c721caa70bc8d9007600fc14a82771bf70dc44964dc38c6e16824aac6b924bd253601d803f0cae24762f982948f3315ac35085c30b0d0c06180891d007601042fc846b0f32255248ec3010076010496685b9123a1c142fc87090c121a4c235882d0f32253447f838124ed20b61b989329017213c41647999da211746e1473d808a1cf22c9c62b0b251d4e42e875300d51d9e3fb81f10f9a1e6237cc4a50a2b4b3c0354301860219cc33d92e1259a172c2f7865d123a1be4745930b0b72191472f85150dd61d9a3b9c06b25aa08323b3c3b11d651d76415885f10d51456339867b2616397c07786f11dd610940b6855f094a1fcc3f787f110ba2184431880b0ece1d7428a851309aa1dcc20783bf1da200e41ea84c51bf63bdc8fc81c101ee370c6ed808d015d1dce76e804b09ba385c0ba808901f603dc6e18ddb011a031a180c6730cf64b8496685cb0bde197448e86f91d164c2c2dc864508e6397c07792d70de23bac212816d0abe0c04208930d1dba03dc025808923f205d46fd93091c2d0c06775842508e61a1433d84d50a26202c404885d10c61fcc3b984a706024c3427f80f702ea0222180d20f1da211746e18ef7050a07047388dfb05ca0c0296bd2d70a32022407b92de92932524289530ba33239e4378530982061374289813b100f201c3bec8610ef939e60bf8e789d1717bc30485f9009a014c2448e8b0dd64c24986930a90a721a4429866ea61b3b7423c8ddaa6171a1402780530cf613fc4af8eeb09ba3b72984c04f1c2d3a2e2fc804d0bde014c2448051009e1c1c38286870cf60cec9848e171d160c2c7594e8b80a23a2a984c8ed11d2499c47d47558eaa01aa983c1f1106f20dc3c05303a606049c404930590c61dca981c4210a294c0603580ad25ff204c3a852fb820604ea671c70525f6336e66d85450a8e15246714cdb99b633d42a88d4899b7154c2aa8cdaa5f71c1c38292fb1ac64bf667285571a694bee383870519b233ae69f854b19d533662a6854f19b11be62f786f90cb94be60bb8150a5ef36246b085531a8d4816902875ca5d30e0497452f586fa3012979c6ad0d6a3012978c31510f21eee42f87baa5df150c0e552d38d36215642f88550cdd4b463c88ec390c21d9a4a4c80b106f21743ca46f9a59a16e42e592e10e0a19ec38486730df21bc441b894906a64b1c1cd8ec2a58f0e041c28bb09293172c2dc867b0ce61bc441b870925a20d3c8e78949258e31ac5678bb1070e4b4a963c7050e120e6c96349498e0a1c241cd89e1115623dc1c38948a5a31c24159808912620dc446e48378e0a27ec9648705164e36643848c7300fa0d4c9688c0507360dfc4a446f9a59a172c37c8705106e3622976c6b309c648bc2c952eb818211aa974c37f164d20de38287071aee17e42f78eff0a8e15146818d59090a122c28c80f723bd204e431875c8df34b342e592e10e0e17e42f786f91ac226cc77f854f0a9a33a469e848b0a3203dc04446f9a59a1bac2dc85cb0b4e24742b292e10df21a1c33d8709102631746c0862b0d5a4ba428c81771a8e347c2a984af0d320e04391887b10f2213c42f883710aa1654337822305820cec5fb52e9938a4b22409d2cd0dd616e42e592e10df21a1c33d85f90bde1c24409919925bb4b7472f52e7829e0cea8ccc1811cf303f404448138a92013c026805100a624c44f0833b091218ac35688f712e60e2c21f872310ee21a44099199132125261168e78923b17bc48e85c30cad247697085ef12922474972c2670b961962970c5ef13a3172432b491d8bde1974970870913a20dcc48f891d2591274697089cf13a24b224a4d2e10cf619cc37785cb0b923acc1d88948a5c702f414952e18cf61c2433992e125c61bc475981810762397a971c5c306ae4b8c632837117254b8e1ab85c316870ddc1b98b42a5c319ec33986ed03061bba4a4ce5f0bf217bc32e894901fa02248ef804d1dba12246ed847912cd4b7e6ed847b1dfd4b762ae8efea5b71d74431877ea5b3152469b52d788e6104477f84771db94b4e11687050e120e6c96952d58f361d42969c2411cf14b4602891cf047a0d4c00d91e28eab1d5409388450eed4b3e3a9885d0fe525262fc8041007611ac7688dc308ba2522966c5ef0cad1e7642e879ca597)) (q (ReplayFast.packedGroup 6 0xf549bf538f813e034a9c6c113271705d40a8535d8d3e4d729c4c26b0b994e1e13b836ca70b099c1ac538389c6200c40a5381849a1d4a06dc09f01b542a68338591215149be305926ea6ff4c0c8e3537d843e0be29bdc87724c6471a43ad2630e8a21d29bcc3d50a0e12ac34c84ca8e7f1cfc3b45377820604f49bac77d0e854dce35291c8a6e31114242536f8d721ca29b6c43d108915de2bb936b89964da63ff882ea6cf14fc38853658c1a1c329b1c61d0a761c429adc60d26b64d8690e870ca6bf1904922535d8c3a1504388535b895e4d5621e8520a6a709a42e65341887e1482981c4cb25f71fec40a52ed82260542961c60d24ed4aae25a8530a54b182493b526f87aa15da914c6b9244b190439444878be2121a90cc3bf081d482e40c8520a38f10f48cd51bf80964d528c7c0331db939e637e926e9ce31bf49144747871a1d1a6cbc709238d33060269352963b159c97648758df64b0a439c7071981161e2b5858690d31acc95248638c664862430c0531b2d217e384918e90bb15548df47c787161f1a42dc567268121663658b1c90af19fc7384851808e4bea2c9c5670b25213e1338e78909b1bf498148458dfe4aaa41ec175241520c6310922490531bf443945778aca15da092c0350249083e01b820e841b00dc10643d980720f621ebc03907ad0f6e01c83da816300cc05840ad806602b2057c033015d02ce01980b2827b011c09e413b808e04ea0a0c047028104fe023813e8273011c09c4129806a04a2062c0450189032602280c8818f011406340cb808a032a118c049046108be024822e825700d40954211806e0842093c035024d0fd602583f487e7012c1f943f780960fda38fc6fd0e3d16562b38594904b21a4414475790ea1d5a3fac8751061006642280188faf21143eb47a9908a1ea23cfc8450f3d1d8642287608edb21143b647e1908a1fd23efc8450fc11d0642e87408f4f21743d3478190ba1e023bac85d0ee91f4e42e87de8f7f1f4c3df47ff904a1ffa3f5c8250fd5178642785e0877b213c1de482b909e21323dbc85f0f6d1fee42f87fa8fb3217c41547cd8f9a1f62407c7cd101d1fde3e687f68fc71f343f1481d903a20f23dac81d0f691eae40e87aa8f4320743d0473f90c61cfa3c5c8630f151e8e43087a28cdf216c33747d590b219ba3acc8570cdd1d5e428866e877b1f541de406b8eb201aa3a8c75700d51d3e3a8806a8e871d3c03540198e8600623a0c74100311cfe39f8018a6b30f54305869908be02ac14a82090af94a4637e929086c71c041b1470d8df61c32391c6fd0e45149637f85248a531bfc29445218dfe1482291c6ff0a45149e37f85268af315942bc457b8aca15ea2bec5650af94cfe029933ea667185499953278ade4c9a97cc04f25f1370e2b68dc2a617184c98552978c424a5a180c70306014b0602992c0a3571c248d552bf8e124afa947c705251d497e382925ea48b1c1492251fd809e47f29abc259242549c62b59270a42b00f490a520f80a6483a92bc27724ad4a2e027928aa49f18c4927519f8e0e467a901c707240547fe38491fea3c3097c8f0423d80a208f211fc051047d090e0288242881f014c207441380a6104a206c0530819102e029840a8823014c208472d8e0a1cb2395c7050e551cbe382872e8e531c1439447318e0a1cc28c4c7052311090602882408a6b1c1c29a45338e0e14ca1b7c70906dd14e638385388a631c1c29845378e0e14da103c571040d0f2e2b783ca81af013406b40db809a036a2d2c56d0b49054e027815282ab013c0aa4159809e05620abc04f02ad036602680d881a7013406940d5809a0352099c03d0265054602781508b1315ac2c4458b8ad6162a2d1c56d0b4516862b685a08b3f15b42cf4221807e08821f2c04107c90f8e02083e287d301041f443e780820f9a1f5c04107d50d9e384836686d31c241b4436b8e120daa1b6c70906d916362b5858c8e2f1c0c38b47158e061c52389c7030e251c463818710a6771bec99d53378df64cda98cc03f26311e663078798a54f1c1c953526d80a249b28cbc041232d4d5607884190df14d4e06980a126a3028c2ff534f80d604949828750a69b103c2b783c70d1d4d2e347811d26854d262fb827d04f61a3c9a3c4b7097200c29a1c5f726854d1675b8eb51bd24b560b4803925a94d0e2fa80a924a14d063158594a67f0f14206533d8cea19f4376533b8dfe1c0462953238d4215ac2c486ef04c64c8a99cca8d0a922a0a99bc6ff0dfa35da957c6bd0c7615b42dc92aea65b4cb499ac05309f54cce159930aa66344f41da90b4a65f1ab43578d50a6370d4c98d51bda37a153c2a68ce0a37b33cc2ab8d468b0f1a848de85868def4cac37b4b1f8c6618ac58f532d8d7a13ec27e83c708194cae2a7854919d11bde67985551ac11bd637a86710ded4ca622880d101514c9e216843107954c960bb81750de14c8e37686ef03060d62990c63b263f1114245531d8a3213ea98dc35101114c66039802104413fbe7b284791fdd451e7cd8479228d4c560278051067d4c4e35f835302860ce2986c63b13a14b5e8ca88269d67159c31786b5045a1652738c67709da1bc241ad237054120b62b6930c80db20d4180806d1d664b5c33e9313262a39c441692ff1d7d4c5633e925f07354c4e745931292ab10fc8cd423b87e2) (q (ReplayFast.packedGroup 6 0x127c24b905b037e06f478c8f671ee63c147b6810502ba023c057875f0eb61dd43c4917e9e333c64a4f8f1e9e33520c048876b0ed21dd4409878b015e3c64789810702ba45fe09283710315416e24b849f092a3ec481890590122031c08387690f1606349dd854518ed40b682d8fb5092a127c24b948301221da440980af1ec606fc8c14ae5a452083c3229137299e40b41568ae4a26f0ad413382690de940b69ee86b90e5a48a410793bd0ab245fca6e86f10d4240b41349137299d40b632282b50b9a533c042842f055a07dc0ea902ca9bb1ae439485f30bc6191413582b5299945fe322917f0dea1924a6794db84ce0ad29eec55922f12b968be849515ce141c572516d8a7a4f72816c4950ab22b9c816916ca9b3190498f517f8ab245faa6bc5e30be211b2a67d1210ab2446a89bc3af226d40b626f902ca98f05848c7535f8f9a1dea408d11f037a3f82107c20f055a0aa492285f30bc64d7c24a849710222b4a63fc649230d083e24f8495092e083a39ec0910e79083e32294cf277a4d7ca6392450be217cc2f1820f21624eec9af93bd18fe2b4c361872d01fa0ad4041825b03ee0e5c5da822d21e1083e322820f01fa06fc15a94d584c20a52107c645093a535415a824504ce09a4130825b210a42dc831906d03f6012410781671fae070414a420f806e1d3c8c7879b1e66083c06085a918fd535607d80f729a73ccca4f8f84a9a3083c10685a9068608c2a67d4c7248a17cc2f19079223e53360df8292a497181492554c7a98e53262ae9120a98f07bc32294c7056a099c2ae94c8a99710743a954c9876244f2a63c0fb01ee15747b18fb5092a125ca4f54c5810e0ad2a61c2c529251ece365814f0f661402a60c5e90bfa0a3aa5fc61f067b1a9c38b4335867a1a0419a446f8c4211baa5ed2b30eb1046608c868ea9770804110457f8afe0882a5cc125001a02b2a5bc6a10b111e86194831f0d1d1d8e3d08762a96b1d7c05654b38b020f9aa58c105024d52be05080d6a95b1dfca55d305024d52a608181270ee21df442854a78f421de2a4fc08d293d52964098768a947186c2ff82830b11518609294610275032604680c8a93f031ca4f8768a943041c0c6813b0f021e32a4fc813015d035604b80f301a95276345867d0675526e2278538972f4d1ca3b84f902962e5aa4cc277270e0b1c1698293052a525e1308220a497492c3865495a4f2517aa49c6bf066d524607e91d2a91f057ca4181070ed61e0409d4dc981de03946e446f9884a157c07786f8a91b16041f54da1806a00cc6d0548b896a13f2a44c4af09563452a43c54d0aa6356aa42c5cf2481520e04880c69eef03bc0728f76a21b109420f910ca9031e0409c547f8c76122aa3eced31cfe1644773547b8f421d42a3cc32302ad16ce3a8881d0b6551de9a384fca8eb1a0434684fca8e709c4151521988564862a38c1fb041951be1728e691c6639942af92d4a5b337dc1728e6c9a9b353496c8d40a8db1a4c93b546b8e120b348c954698956133aa33c0f501b1519631f82390b49518e0929461a60a1dfaa2fc63f0bfd517615c9406a8b709449085459859a0e4c1b454578c16509aa2ac7610eed514e03e82b4a8a30f1c25f544f887a117aa17c6bf285d5136357871ea897088c15254498226054aa23c6690bb2148218ac34305720c52a22c34f2869510e43e886f25261c7c2e794418cc61c32a1fcc2709223052395c6c507261caaa1ec61f0e2550ee166868ea85f1a8ca174e718c6639c2a1cc63f0d8e10242cf54378c664a4aa1ac2c523e950ce06182a2a8631a9c389542f869e1bc2a16c2c5069e0be2a15c6a90d1d50a62568522a84f0f542be5425843e0bfaa11c3a12809508610f8d96a83f2d6c2488b6488ff10fc31a847ea83b49e42ff537d8d524df2a0dc70d24361c7aa0cd34906d9505e22293c18c7e4f029d7c6a1275d50562ee8520a8271ae43965411812e00c2a07c6bb0b494fe616093f89a9f1ad435b8d4ea81b05c40a8540b843e1622a04d2551d654ad695a8312a80f159c35a8854a80b0b1c1b454038b4e1682a00c43f087a32029ffc75710c94ff63a9876aa7f708b4872528789564a1a9fcc2b9168d4fde2fe82929a1312bc2568d08a7eb05dc0ab53f384ba09029f8c4dd22dd4fbe10f8830a7db101401853eb858e0bea9f4c17302a14f9e982874ea7cb087c9f1c61b0b194f8634a9365243a471a9efc1a1253d4f7622493baa7b706849e953d98c3e1c5a9ebc4ab099546ee35785070e3e46ec2b053d584ee0d9a9e9c4490a7a14da9e8c2c70d1d145628a84a2a79f21dc3a2870ca79b1824349870ca797150438b53c984ee47fa9e3c215051d4f1625693b0a78705fc04453af8d764eba9e0c40909094ede34a86af0a0e4edc2b053bf87860f8a9dec6c10c7a1ca29ddc621018211b28d6d1ad0a42174c2ec870d24361c6a9dcc69d10a94ec634a8875235a148443b93b0a76f208440f8745232a4ed638685cf0e354ece8ca85212763176438d53af8b6e4ea29d6c8190a454ea62cf85a30bc649c49d49212a7571ffc43753a983fa16229d3c3bf08154e9631e86c1085a10d42cf53a384be484a9d0c17b06b14e7e1029212a73b498c290539b8d460d629ccc69526c94e5e66084888b0f17142c343e18c320f848e4539590a621da9c9c8190fa94dce30b9372a723) (ReplayFast.packedGroup 6 0x55de2b5856f07cd4e262b5856d27124d4cabb558b903a1d42ac4c299055d253635a83831d6608b44a655879dd2157c72e5569807a55a2ac2c56b0ada349c69885a91a59560e2b5856d00ea01cc2e6558183a60ce2abfce630aea3a8aabec23d067506a62ab8a58834b06a40d29250847719f42f685f50d1215b4027804d00a626f4281848f132e08ec4b2557b84c60882abcc24d299d4bf638c8cdb25f955de72e8eb1076a3a6aab8ced71dc61374708556f84b608f2ab4c10d01324942a05c56b0ada261604280830b9908ee2ab823a8d4b1a9438b48cd833e066c01848c58c8246223bdc6a92815143e2a98549187d0cce61e854d18950176023805d1ed90cb630d91c8825305dc278815480bb0cb435180491f1a01741938f97065a012c7d392151ece04a47d691970d421b7c7d1920d06663eda094d2151ece01247c6805d064e3e5c196850f098a04a47d1450f80923e3446282e31f0e1a849064129865a012c8cb8fa680bb0cb40258fa700ba465c7d1405daad23d9c0258fa7119a13c47d68fb509aa0cb40248f8d098a01744628559130a15cc9068f870aea0b8c7db86e11f2d01762628fb509aa001c02c805d05b204a43bd880f0ab2143aab4c32d23c31a8c90a4ddb877e0f9a4c2c00b00b2017428783db0fae2032466c32d00923e340258fa723c23edc4668fad1bb6021404381550056042c4c2823e9bb723347d6804b1f4e01247c691e11f6e376cab881549bb70cb40258fa7005a00ac085840f130b3d9c0258fa700923e342cd86710d46465c35095631f463e1c2628575130923360258fa700923e348f08fb7065a05dc0aa810b0d46465c37186a11ece3e8c7cb920d06673e1c171857511990cb60248f8d00963e9c6ed8dd92ad205dc278842d065a055401694e70b3a103a196c04f06660cb419386ef0b324d32ab6c44f091555a6ab68f8500923e340258fa72ade55a40248f8d00963e9c6ed8dd92aee00b40158115047e13dc043840eaaef05cc0248f8d00963e9c6ed8dd902aa054427b81d5040a3e7411f825b04ba3e4c1d48f96aadf0124ab78f8caaeb18ec15a556d80963e9c6ed8dd92aea13dcab6804b1f4e0124ab48f8c89ef13d427b868eaaeb01247c6957500963e9c19682052ad208faabac25b04ba3e4c1da8f96aae71e4c9828124aadb01247c6804b1f4e55bc8f0956d2ae305d437a556f86660c9c378556d82aa478401586f52ad7097411f55698b321674376521582e24852ab3c25b04d2168aab2c2cd0d920ce2ab1c221241a09942d0556185a609ec1b3555f8b4a4e8c2cf4ad3892e1254569555d8c320f7c2c6555b8c420a52aacc0fb08d5555e36886dd0d1d0f7630983dd08d54a7e0d0853d253d555607a938eaaa7013c02681e8aa9f06ac433954eaaa355341b6554f835655341b748678d1a219aaa6c5fd04f609f4439554b895e14a2aa4c39323114ec625685552761551e3589240aa8b1124298554380560882aa0c6370b72195aa9fc76d0f1d54f63089430aa771afc19c55398d5e12bc8d646618a52206443e924e8cbf19842f1865e90d3159c434553782e6054aa9ad21d0a4d54ce386921d268154c63209282aa5f0ae435b875690cf14e422a8866aa5b102436384f8a5c31abc970543b8d7e50eaa95c61b052549f693e81ab0bfa0dba8f4c56d23d150ee384943aaa5308f419b5527870a4902a92c14f09f5548e1668366aa4317843ac551fa77e0f8c1df84f8aa3b202c40b47eb8fd620baa8dc43307d554662db86f2963b0fc458e55178e0a1b14a8ac2c50d1d544e21e8e78aa2307f4909550f8d020be2a86c68106d9542e4128848aa1346549205507859604bc17d5505852e0a4c10a82790061540e33f86f2a7df09dc9f755018d7e0d3c8fd54ff832a4e1aa7ec17d0a3553ee0d094f9896a4f4aa05c61b281553de34a870ca9eb2a5c6bf54f382a60e5c0aa54f183aa0cac97c54ef8b9601b404446d3822a045c36f86d30d1d53b614e822ea9d70b8c106545f881e102c8f9945ea9d30554a73c117022a1a3aa72c015001a11e406383f30edf1f8c3b754e383a6034aa70d4d30e85503e2f185f108d511c6a0785cc88d311c42f48468a9bf0b241678358a9bb0b4c13d836ca3cf0f9c1f1861923cd534e3be8138a9a300cc0758742a99f039c019804702061d52a29c5eb0bfa11b2802c2f1026512363f18786890f121c2464ae78096011c81347b58c7a1cc2157c7510f6a0aba572c38706fe0e0c5d9420f95ca2b9c85a820f22424014998c55f22f9083e10790a3810e020432282b4841f2b94573820f216a19142af917d200a4f74890502d87ae1f363e68764a00b31fc375933095cf2b9410793bd205a0ab4a2994cf092a1564855922908222b9c85184df0a3605dc80254cf876640b2a29d02d15ca0ecc8ee8559086a42aa816c495092e40b29eed0b70a3540b6572820f0c8a40b42ae907901f61564855917f856a416e04380830a3540b624f8ae5205a416c2ae94d2a16f020ca2950638272004c117505b95ca416c2ae8f32a0b703dc32282b504ce096c1308269048a2b94059875f0aba42dc831906d210a1e743d381fb29a140b6572855d20f12b9635c8ae501fa03e43948f198be6178c1494ae58d721ca42f8872d2452083c572818103ee07440ea81d71e313dce3b48f1f902602b278cd02d092a)))) (q (q (ReplayFast.packedGroup 6 0x204ca5c55f790a620cc2cb55f588ca0f8aaf9c2eb04410bd609982ed05ea1a3aaf8c3bf2432102caf7c63f0b4157b60b294b08137026c04e85feabd711ec06354b3886652caaecc29d0189574e23c80c6ab8f0cbc9044755806a1d52ae2c3bb0b220fd2adac1dd271d5696046958d88ba02baabcc6152b1951260bb9448a95300ec07c8088a8df1e3c3b080aea69f19043985345872e484a903c3c307d146e68e085429d7b120424185fe8ec702c43b194709d57041417181248f57012420e85910ea21eac1184ea5805e00ac1f3808502653a86040807f07ce3a5e01782209d27057c0839307027139ce04091b89cc709ac13185889c3f0574a544e0783e2481c0934dcb847a009c06b4cfb89ba3852412c579104a20ca598d1ed0479235e1d883b31d191f161d883a71d41158e04f92508843157c714423b8bee1082108c34f2af504ae095861f0cea1c4c39987390bee37ec38b868b0ad615bc2a0853f07d233ec10882952b92098411d81b705e204bc9c385632b6e4d0c3bcc04f00a252722b1c2610bea17dc2b187c50ef249423e2c95b13ea125c4e3456383d617d42fb85630ef24944027804d03c11de6adb80a88ac70e743bc83b11d4108ee0f5868b0ada19d40e182fb288a1b9c374835723a2158c11d88d724a206740c987c491af06640c887c5873a1f143bc8a3f06fa28b23bcc3810ef11f16aea8de91d7a36c475a8eb71cee381c21184c52af11de61c28a20847756a411d4563809e044c928819302a108462b5856f07d233ec2fb8dfb0d121a2c33a81b9017a02dc0e08285270e0bfc6e587790ac64944080811d0422099c374883d02ea0d640a487c511ae283c1c08a1e91af3aec2ad8eb68f8b2d045c883812689158e46b88c9092e2302108d5c502ca15ac2b783e9009e494408081250eee1e7c3e285630762084473145638cea1a2c17f85630ad615b43728b311c3e2d045c48b9117162db45bf870107160b0493a86b10d3212b49ca4e1f8762379e2af8ea696632cc45948497165d1f1602792510d1619f419b8149073d1de633a868b05fe15ac2b783e90bee37ec344856d0ae201448f6823f24a20c0c080811d02920c9cae287790dca56a450c477982ca04943bb87790f3e1f146f383b11cc5379e108824f06910846757957f04a208426f2d5c71cc60b946f34dcb850a571c6e594db1bcd372eae381eb05ca387473181050dd251ba67dc5f71bf619f42f685f50d121a2c2b585710cea0a4c14781b9016e0704ae98de52af6564c11093190de63a5c043808324a2146c080811d029613c4ad2848501aa372c70f82e10bda17d42428e9703d63a347578ea51d5619242ae8cfa9c3f0594ada81249bcb1a2c33a82d905f61b9c3748e972baa4b3c6f28e1f1d22389473d80ed020a01249a74e1fabaa56e46f28e731c52387c71084c5009203b4ade4e73820a0ecc7398e930092568c0f7934e8257187c33a87170bee04ac0df8293025603f430f86750e2e1c4c39c95d90bee06fc14a821b0569579e8ca871eabb317dc0df8421852a5724149412b8c3e19d438987390bee37ec38b856b0ada15c42b7854107d2391401c95eb0ebe204c09581b703820a541498da504c25724178812f1c7a08f471a8049049610843728e59084657643a781611bfa013cadb9342884338f401c8e4d084205bc0758752825757ac3af87750ad615bc1f485f70d1619d46ee95e703720a5414995c905b20bec3748e4d2b2205a409555eb8ad615bc1f48e452bd6579c0dc95e91b49579e6ee856b0ade0fa4722868b0cea38640e18105016e57b471982ff05ca57bc71e86e70dd23964ac895e6abdf0b942fb856d0ae2059c12781250eee1de43cf87c52bae0d2471a830323da08faaf6c2852ba638e471a8049049257b4abd83af1c7957b66ee8e19020a15ac2b783e91c8a1a2c33a82d905f61b9c3748e591c9a108c0b480f1269d57ae2fb81b70382386414a82931b4a098404795d9015957a622e80eb0165579e2ba8b6eabcb0b840b38124abc70574af0c1030271577e3e883b6abbb19f434581d703a60cfaaedc75f03da1d4aaecc0dd056957161d88de6a59f109c20f8ecc9cdb57149678e6cabaf0b94a3855d582da05946f74de587663792ae9c5f71bf61a24345856b0ada15c433a805123da08fc906925105f60c9c08e55d1864e08faae7c0f3012e034a11dc23b138d573607395cb811e02b2ae4c56b0ae2525aae3c2e105be3782ae2c251049a3982a3dd47b0421570e01c80371cc957060fd87728f971dd43e555bdab7a1d3aadfc7530e9e1d7ca5cd305297156f6982812aab7711941f455b9806a00e46f555b781ee0ad2adac0ef02ca00d43bb9211084e56b2ad2c5ed0bea1214ad28df2a69f00d49a755b385e255eaad8c55f1dcd372e02480451b9556be04b80d6ab131924ac44e97ab5e3a5c1248e86ab5f09541268e72ab5b0ecc74b55abab5239342ac8e54ab53157c2ae8ee2ab4f157c6f751bf8f0604ea67dc477006a15b467d8e351ce605948df55a58ada37dc6f28de30c9237b467dc4770b2233eaad1c10525a956863248e94a40b48140f8557b8ad615c4abd559f8aea3912acec15f0275566e02580471c155666067848aab2f3944acac55f1dbd564e2b5857104ca08822bbc60b07aa15daac8ce45098a3932ac7c545095e148aac6c2b30cb9) (ReplayFast.packedGroup 6 0x1aa42c450cd845a4332b76c36f0be617f4398867f0a715bae54c8a2b045a2822b74c5670d6a08b43dc56e785ca1342b71c69907aa5b8c87ac4ad21e94d6640587e926b143d621e8526a0f743d41d9907aaa17542c32556e58eae209ab71d51d0af95b861e085feadbf178c2f88466adbb0f041f456db88620f9ab6cc6290c955b5e2db91b58d7616822c4c619239246d42c456d587820f8a2c5c5890b1610ac1df861907c55b4e0be8132ada3014c2038030ad9f17c429c56cd8b5236623fac7f5108d4e5e2f985f70bfa4e5a87dd0fb07520eac83950fba1f60eb483e56cbaabe17c41e556c9879212fa97ccfe325f2140ab63d5230be64622b62c6ff095a214a8dac21923695b0e9598596ad830b341c8836ead7f0e14aa3539da5c212bc2a9939d10ed5af630a865cad7709c4160822d0f7b0c4c15087b10f79543e338950ea78f09d49e356b982ea054ab5bc62f055a20d2b5ac0cf090d55460d59550ad67042c0a952618d1a0b2c9308538ac9f18a4b2756b18a622334b57c5330a6a12f422a80308a6312ec229853088df1124060846ead5b00bc1e3968aad57085410356a98d1217fab53c3a107365a960ca96a3858e4e1ab4fd69f0d1a14c2b50c2f729820a340da8536ad3f14d4298867709760be410a88ccad3b1854b44c277051d20d611688352d211cae39585f32d115a6e25a8858ad3309dca9152a3855a4a8ab4bc62f0b52593a946c615089e4a32aadc2cd06d9525e310955b292e0a4ab4ac60b0c063242b49c1970a71209630185a9104a5a4295ac6b5045a4ad4b48c5a91d655a3e1669386abef159cafb54ef8b9253baa4ac56d292950663849418a33b1bf48ce53cf8c0a4f3a288c1690a21046e0b0811a8ec7091c3b147ab849a1eaa17ac17b05e9381e0b28e06a94715aca5146f982da1be28ddc54d23754d263849348a69b014c9a647478c661d1a9ebc69527ad593e302964ea91f041ca47560b820e582a199c50f0665539607294e4a99f057ca67537f895a4dfa9c8c69927215a2e31e968aaa8f1894aa347358c221cd2755c1671d5558b6072962cabe303a405755d381ca574aaf5c0e52bd5571621195c4a85715aca1555d7885657c2ad2c0e52b4953ae12395d69b9703dc6e552e58c2a4b92a4fc0df293d15a612794ea877b15a41de46a58c321a92b3ac1772ce959be217966eacd70994b35457f84ca15fab20c44b2c8157ce13195f2abf705c4afd55f5886257d2a38c24728e10f7622383dc8477179411d500582f64012a61c34f298521a63168868a9e30454a7854658d925192064c0df01913dde0788f76a8f305d4a3c485b8d5a216a428c15d10a1164e356859280bb011402e4ddb8856376aad7c0f32b5d23161cb88c4ad1b10c4abb47b58d821ed29f2c6a927c94e9e21593a68603179c180535783fa4d5a907c42b241d5a2e360955ea33b159c8ce9274ad130e4ca9153cfa79e551ab2ec2cb2cb95a1e92e92bd03320db24bfc60112fe347430186070c0a34646458d1f0d4b1504352497facfa347c4bf968586ee2db24bfc98312fe18243068d192aba322a39ac7350e295a0e1b98d1ea4bf1ae492f568183ea07cc044555d8d52087c418955d04f209d401882cb025e0bfab3fc4490a7a14d2b3ec739239559ee6b68722acf31b242d256778b861dea962c267258959d627981548f73214c3dc8312ac6b0f8cb1a83e6ace71b1c2d15671808e058c3a954af810e0204aba535181ee035ca5793508f9b1aec2cf43d980d2018405987cd07b159be2cc840cacdb17a4245548d88665232b35c581044159a630a865aaccf03dc9c751a581be023423d855d2bd64694250566580460f8ab31c5e30be60a3ab30c6bd0a05597e0be81810395029605380a50bfd59761648030acb718ec22286130bfd497e39b925ea7a31c249e8565985920b2c93c56578a820cf2b2ad38723d6594e0ce819924a1594607b8cc0ac9f0ab4325564d8cee19fc378485789f61af442b84f8a353520c08391a8ac973b0c3be80c7001a04e2b24c6290545591e30b86a4ac8b085c103564390da202c2be5641817645ae13c80a88f8f09c43e34fab9f5611e48b5563f8c6e167ab1ec6370cb558ee0c687890ee152b608194acac73074429a55fd883e0eec23b95fca9a705d419181508f830f8cb0a83c109090a0e145828282370d24a6987c08233046c08c5637811a037c05756358c321622b06c3bb2c1958ce23b960ca91f0244070815f291e52842a3960aac6310b4044562f8abe07c2b16c0912ba558ae01980ef02be011cb14c74f2c4f204cae656258dae1b8c9005205a40a02bab11c79303e1588622c80aea7fb4ff4a41561fa4221e5c0f8561d8db61b3ca7354ab88b20f8a14bc43510110a3614685eb052d0a0e14185fea35346a409c4809830252a2288c51129562022ab9d57303e1586e21983e6ac3310bc207561783820a4a196c32d044150ae162942aac2b0efc21583e2ac2710c428d558d81d65632b08c08f015d583e361934eac1b10641f9560b82be4c1c09d55e1830203d40fb54ad82ba52b4af0560984ba0d62b03c0df08ba11eca4f5605811a037c0635603a9ce054ab00c32b06621a3a947c737251d57fe216840aabfb137c1f955fb8216077c0a94325864a0c6c34755f98d8a1cb2397c6410e5d532e02594ca85e70bcc175868ea973)) (q (ReplayFast.packedGroup 6 0x40ca305855832e6072c18c6c73061614e68985491a395fbe29f97eeb0a336142a48d72b09f169cb34584d84ea484a1f2c3bf07c9612e31d8488b0931254663541d8c765072c23c549283561163f183f4b087159430598418e0218cc13885e0a5570b043808549095a4aaac1fc495092e31f2c1ec497169960ee2a79290af4b0614bd25839a8723652c17d37b0e455efec1785552f7d60de30f9430b06b490493a863119f960ce2a49354b0631024281582f8c621554391582d8c62155c39158298c6660a2c15c27f050e17fac14c63115e1609e08696d2a97b159ca5e8eb2b04b16ec3638637080310042cf571f8aca0f54b8f47c78c661f1ac11c3ed090d608605c844b08d954ae13b952ab03305c40aa45d1895a1742bbdc6370d8e16d42cf5509803e606232cc6150cb1521613196628ba352142e885d72a121c32b50d77b2d41607e0e0828cb03b14f4bd2579b86d617ccbcd581b8c0a1c32c0cc07102654f2e30e93caad87100c1e553a9a39258549d452e584c6598c9724d35895a12ac69a541590d6219442a929528290566a738158900b5b0c4025817a6ca605690d924eb027065cb94581182ea05529e7c625279d601e1389806a5574ae4be588790bae215229dc4490a764aaac07c197233d49f60d5886724f9521637d885310aa21dc4359484b01b21346b692e0af971bfc38d88792f9621dabb4c6c92ed1602e42a88150a41602626792fb0a41601e31a843b107d5d3e21f974eaa8b14f4aa258058c1e4722c01c68d2e36114c29c5485a90a1c32c00d5af03c9067e0cf84550a715ffe30a8292affb18ac2cb57fb8aa629cabfcc38d2f8511be29e846eafef180c2f04dcb84b6372abfaccb719e6124c6c257e7afce2d52bf9c2cd03424e1ab8dc2cf2e355fc61b98a8cafdf065c90157edadba481c29c57eb8bfa114c22a8dfb00615fa629f94beafcf2e342498b62afcb1b0c34757e3a1f64492b77c1a10a7e5bbabf0c1a1235d5f7e01f803d05fd1a9e3539514afbb1b0c39856b382e25acabedc4090d8e18fcaaf57d9870e5f0a8cec62b23395f5e9bd871eafab4a6c52457138d021cc292dd25b238d509e3059713284d5f4e40c91c6af6b5ed45a0837718b95f467fa9179098a4592be7c61d0a821c5c33c94feaeeb5dd49c357cd8aaa2552be5c8552f93498ca0a57c78c76196abe2c55327895f0e3199240af831b246e141a9835229caa84d50910c95efe6b69340af7b49542cb57bb81860a9abdcd6c510ed5e9ebd38c5f070e2b1abdbc1e703c6027c06b57b586e60dc45c757b3951e29ec2aa8a58af6310ccabb57af885e13eabd6c4fd09f612dc20657ab852a07f459857a9ab5e0782bd3c38106fe2c52bd2c0c1038d5e8e1bb8a18af43112429e92aaaf3f1b0c39654c581025312bcec6c5072e1cb28c6c1a123195bb61ca81ab2dd95e6e3619282af33065cb3f56ff8c265bfabcbc44508d55e5622293baaf270b1c13b965510620854b435189872e4622bc8c6412a915cde081815d2e6d4dd69ba813aaf1f0e5c91d578d832a285abc5c18103ed5e261628131069a0beabc3c63d0b3d5b6615696d8af0b10c41f557838ffa132abc0c39528095dfe1ca92beaefb151c4aa577b851a070417b5391895a4e42bbcc2c526f95dde3fd84caad83053425c811ca5cf1b2c97353158cfa0b341c896c1034e4c540d19250aeeb06541d0577384ee489c5425405832a5012bb8c0eb2b7d5dbe930976d8bea1a3abb5c6bd0d460b1c9a49758a4c30b2493057698c7e167abb3d65d0d1d48de2559236aecb0dfc5055763826a088c19f575d8b4e5d72bb0c37716955d7e35f86a3069e1bcabaec3410de55d6eb9190fcaa0719dca815759858e0db2babd6a723fd1cf607284a10e7a1fbabaac6790d021bcaba9cb872ea35a9c9e4574f8c6a1782ba6c05100a616923d4c22f0f521e0aba5c08704795d263bf878b03155d1e0d096a2ae475c8c8835745a4321212ba1c1fd06755d060fe823cae7f0684b77573d818e4b4696881f0a40b023c0739204ae770ea41da9088ae7318648e45737a8c604e2b9ac10502495cce630877b168955ce08281652ae55cc601a803909a1512e31e86c10f6a16841bd944aad8f2afc561943915950e4e1c996c6ae5f1d7cae6572d8c4e192a91bc567246d5cae1b88ba0ae53113c29a42d7805a00bc16b5369a6d215f2a85c6990c0e542c93746478d32159421e860710161784323926eae4f1154229965d0062085417c542d8d4650b2b92c6d105e95c8e1d59074a8a70304a299298ae4318dcb3447eb8fd6513ab8fc4cb0ffe1f52b8ec4b50d1d5c6e1688030ae331b242d1571787ce11a2b2bc61d2cad5c56077960aae274da426852378d6621522cac2a1246e1652b88c1350a05500e3d8882b0542192c1119402ae1f169c3bd56ab85925aaab86c63d0d821682b85c10d02655c2621883e2adc35574b7056ab84ea5aaa449c5e911255c1e1e19704adc315ac30d93e52dc25c12b81c03f00760a32a15d3e50ef650ac1e19702ae0b4f943bd970388660f8ab80c6070c0632f2b7fc44508d9509608c81ac8d531aa4a1256fd87660e9484456fb8876117ab7cc1b505295bde10a8294adeb06d4178828cade7044ca6956f198020ab455c47cb953a0ab450443798f960de2aa6d54d10ce0db2b77c5330a6a1a342fe836c8b13) (q (ReplayFast.packedGroup 6 0xbf2c55c1952eb133ae66d8cea8b171b0431e97870b16168202cc7750e82016409258a9a3da0902c53c0090419570602495c0ad9f5b3c39858078e02601ac52c60927d91d763ae926eb1470dcc61d569b84b60ad2430d69b244210b443053d787aa4e649d593d6b143153c60f475d8eba4e62c4fd1950e3962761f6989b8c7612129d9d29527656266bbe8c6d9ada31b2c49c38d3125625e2018484b12b18c43198abe887710ecc21589384e239c2c47c3851051622e31983872525621690d9292a8e71824a7b54698a0e51a2a32c0c3055251ca0a6d83108124f04a32814d24f1510e8cd881928855d8ebb184e8b107068429c5881a79a21ac3fd84ad07aa4f842ac84cab0ff376cc2d574989565d229e9c19727a561f625683d509a1518e081815d28c55f162aa9290ae93141c2655733887a12b430583d50dfa159462c91c72722205c40a880b0fd217843fd926f08be18ac2688251084e03ac0b48c688fd70f543f5945686330c641f69710ad5304d41118805900a13a2b3dc3d522c5562e1b98500a5571ac495554f98d5e5f12a12c62525254fb62569532a6f706142945367895a151ca9953638c7e08e4245848501a24fb29b0c4052abd4c7e39881972d9d4b8e30294f6a43b43d490e9398a44b100c2814c6d8c62155438d484d8aa659ec4264acb887e2b2a635cddb091131a6ac585b098b3471ca8e94569473190424245018a0228e2627c42d081d310e35e86f28cd31834334866326c24d52612c82328861c7c40c866930652d1630a92e2814b0294a1245018a023162565c63127391876312939c8a032d146128acb0c3a14046218c3518da31a46358c4e98d32b2c63486110e721a7c9b34c6b887a61f49ce4c69b10a187261ac6b90e6648925a2c4910c3b18745a28c690a02310c8ca8c1318da621c5654c138a9a1abc4214b458c3a465494a8acb18261404621869f0e724d8c62788450bb24b84c40461d8c3a304a084c109057a1cd62208443003118762808c43186a141c25587f9159618745a284cb079a15046358c4f08ce10e42228845184a206424a887d18d2493c39a8c6c98d72b2c2a0861d0892119a5a2cacb0d3a595c5a24acb8a02310c6358c59159631b42a686af186a12ac34a93c50a0e313c98f87f910ca132c9b283cd08de304a98fcc59159631b42808c430d5e15348ca987d0e3531860cb949a959731ac565925f18d12b2e3828c590a02310c1078c6106f61c9c56582ad092a3094c47886d10ca1ec494a84971826111498f80c303ba592413685df108a313c31096a92935318635c988a8e23137c8b8450198b214046308c6b0d3e4dec24a8710a6f714046308c6b09221504609471198d2184439c871098c31404a7c8c1326f631b46308865252a465442e97a1189d318661a94f7279a18146308c690b860ddcb9954f9892214066128501238a313a8d8c54927892eb615c869d10a5140661a8501310646c4a7c8c59175a1c641c28549124631ac1cd854122a146c66098c3518b214045d69883236253e6636937ba4be53e28d8c6b10a92496a280cc2531062314636850106f631648d88c13186a4714627854926f64a4a8d8cc25118a31b42808c5906f6053c181988309aa61fc8d88c4f0a924a4c43b9263186a12b4a14902f0a42041c2219749028161fe6128c35312a2314636850118b20decc4189230a7a313a491c5490f674a4c43a88768a03053c490892330fe1ecc280840305a20b3cc49587f829e1b2c490892330fe0974119923b0d1a0b442818403312700c4068819303d161fe4918921029e08f4167989309f6625c28b987eb12f1b2c0a782cf0672060c490892303ce033c28b8088b12b150463558938d96053c19c892312420ff4c3f81e7019e4c6ac3fc6cb029e0ce40bf987eb1230604044842d090d549e3589526b11b0ff424354f9a9f231a43618c5931174d3cc4554f998d253e40ee988d182631641078727263f125498f8c24b11b31a424b8c58a9f353e462c58898d3e1c4aa7ccacb18d20ab41bd87051242248c1078727310a304cc448c6b29f2313cc46988f10da21ac3d887fb092a30942458485018603440ef81d72c9209b43108ebd0ad61a2c34495ab24a23184282811d0d2630d408f84ad099d623e30294f718696236222988b892a3092c44cc69310f1ccc1075885892e31a2c41d88318d218a45655883959618ccc40d25f18d961fe0fa8088b0fb18cc565587b8d721cc2ae0c2472b81418e3c087a720c561e604680c4aaeb589409940d981ee5944aba80d8b0ef055c0a886bd29cd20de0f888372bc561d62188041009a03dc9625873a2363f842629112b0e3426485584c51fad61be16a836eb0db13bc243586ba4de0f543f55869a87a19e4bba53938dfe4db42579392a31b217c29f918cb0cf04cc0e1401980321e3c0c55775aeea4f5294ec63b2539619625785512681618e21e85e0a5cb0ac497246a78e061a9aa9cc5492a71539620c94e4b05b1abcc1654578d32515abfec6ad2ff9616e3099796a62b17dc98a526f8d3249bab80c6052e0157ce10095f290bf14fc0d0836d0cf2616c42f5861809a121aa70c04929c1617e30f8714af0f1b04bc3472d87321cb22c5d3570b15139e025804709cd617625684ab1a7d616e2f48716a9430244a50585981820a32a30c15d28c1615e0cb81e0a8c3) (ReplayFast.packedGroup 6 0x97c11e4c6980fe020c0fb40b58cfa19d463486f32b2602d433a9788816b4e2433e867518d21bc437986550b92564c01f87790d160bec09780b498d300fc3bc93890bda1794634865b2b025722634c03f0ef219f42f685e50cea17242e586e52af21974044932529391eae98a93890cfa19d42d398d70de61de42f685e50cb652740bb8c692b3e4b24b4687aaa59300fc13092c88f5717b42f285a72712196c322856d0ae255bcabf85a7259e5274181867d0d160cdca9487aaab3f15b42b784f1081d54a607e98de98d319f42d398d70cea1bcc2f685e52712196ca4e8177262a1914181856d0ae201ec0408087082a145c218842d2a5255bcc6f8c690f5655fa634c56d0ae255bca4e87790cfa1a2c33a95c9050a0bec08596b32bf662e49a147ab84ae570cacf816b1cc201243d58e6701de164463447ab8aea07ec76280ef0f55398673085751cf554a633e868b0ada15c4a94531593a64c528d9c56d0ae255ba05ad2510bca15bca8280b52365274e2b589d513a617b42fa868b0bca0dccb2a8c66b1af4c541a798e531ae0ddc46f58e586ee2382c6bd315069e17b42fa868b0bca5954bb0c3732ec163362f685e50cad52762b685712ade527298ad3890b4e4c545d089fb13ee5602acfd59f1c655606baf834f0cea19f4345856d0ae20bec17c817d2b02098414298cd056608f40858089066e145cafd98d72d655606345867505f6235cac0950731c706ec0d79342a62b63544fb931515415b36b668d92b1b715c42b798dab1c318a43118b20b1bb17b42fa868b0bca2e84b2a98d586e231cac61cd3306ee2dd2a05c2bb0ead4e26c679388a69701ec03a867d0d121a2c3418675037a06cc9a55389a712502c37598c31dd2156477e58c3a7120d3c5c8812b06ee3622a05d3891e024cf42b5940b069e2e5409583771b25502e1088e6f0aea5a3476753898cfa1a2c33a98d528166374c6786f1318610d419b833b2712637e0ea81f6b1bb15ac2b6808100fe1732c6dc8cd254d56060c080f50cfa1a2c0fb81d72b0163662a28d6ab1ab19f433a812b31a9635e0ed9342b1ab1cec37758cd8bee17942b685713199235e46b8e3d075e38e2ad0d5a11de1634e72c86491c7163462f685f50d161794b2a58cf82561ceac66cb312939632e73585751d9163262fa856b0bca15bc23683e8ac5339146d98e2501ce0594b1458c786e22e7ac62c6f1086a4d4a2b1c1130ac5630e33e856b0ada19d412f86f12cf310d42e645bb8c7e1024b3c44018b761002c60c60524cd5ff695492552ff962fe858855d23056186858855f22f159b62f1966cb08b186c2db94b6a3275c6c8c949378b92172c044453b8a76246a48fcfaf08f245ba388c7112061240e029986091cb45d423c8fb48a77014c026853b126e497c49488e523626112472c929092e240a29dc07100ea146c48f8931317e239429d891291cb247c49898bf0a921af453a868d0a820144027918321de40bc374913906760c2c47258bfb17e240ab30c053009e598248fc053009e247c48998bd2cc312d4b305845892a241abbdc6c3096a29d28d8c6413089247e029804d123e121c483491f80a610fc24a892924be24dc318939d24ce243c304891f2ef646c2c5fc053009a121c2488906a363140435691b1121562f603a80710a35620e31d8053009a61162228488b0271d149e656ed8b521402b6bc63d0d825d32b57c63b0bd2195a98fc42d09094be68598591213d462e298918b2d5d27c62dc87cc937f10b409484f1005a102a4b6c96d0a9a154c6af496d9a8a152469d48398d620e1496f45979072165c4b689f1137d29d602780530a0527c654f8a8b0a9e5f8452e49bf8b2e25b454f8a750a9a2a2a4cfc68125f125b641c859712da27d40d589f12a9925b641c81ab12da26fc4e0954c92db06ac2a6854f133e25bc4b6954c933f06ac8d7899f1346553241cc59718e2316c2a6854f188a28ec8e28c2686331ab4116871d071e21ec43c92b30f760c64bfe4597a63e5bb41ca8597184e316c2a58c4510725fbc6374839a63e5bb41ca8c5b0b2e309c2a58c450d8612d4c078929124a114cbb3883386ee2d1a2cbc44f0c82121498f96ed072a316c8e28c45072e165cc09853f18de30dc283858b18c64f5c29e8c148b171a842c547bfadae186c2db9357296d162e2db858a8b2f0fb41ca8397175e471462286b7159a0dec28092190c5e08b42cb883310721d143df92df168e4f9463193cd186a31bab76ca3b111e22340d0954ca63f4c7cb76988303426112c41d8831516152c53a588394ba4d3c227867f31055bb651d931fadda1ae498f56edad9e19fc25a934f188a309c2a58c5aad9f06acb7686810d1a5b3ab9ec08d2e7958c623d949ea81b042ca06474b80a658c231ac63505820df435b822d246220e43a587bf247348e4919571f8d325c7ac22d19f0be25f72152d84500d50a7e15285db053d62ee15c869d06861ee2c5cc33703b60cea918c6b324615d9e35187070bea1154bb3576d8e0e5db429c576f8d461c1c25a86c32ede467ac5bc6ad0e454ee625693b8af775eec24758b588a2034424757f78aca5fdac59c0bd0519627ec4f8864aa8f0e2caa358b18d464d5c909825d05f109ee169827b06dd48c6316923081330264018546d8c1251b2c57c633070e1c8ab8ec7072e3962b6351803f007a))))) (q (q (q (ReplayFast.packedGroup 6 0x25c0ea80d297b739ec3d28eb502ea08bc01a85ed2b2a3b345ed95b902ca05a47228ec703aa1ba40ab9245074123ee3d28eb502ea08bc73d8049006a23ec74882490532373c0ef8151004a034c06e80f51c8a05943a79581884a4b3c3758ec691f71e9475a822f0ed2099c41e82d911f6099c73d80350cfa17b4394925f0dce560437482b51d9a3b1c06e81692b7123ee03d83a111f6077c0ed8e451b9e3b2c71295912906153cab947a58f4a0e9474856cd870a2adab2ac6490dce3b32ae1c1d303ed1e96767826702ea08bc73d8049006a1b9cac08ecd06b21ba41268ec702d21d3c345867501de03ac7228db3050a4752117ce7b0f4a0c0cae183232b2a3b341269655045e07ec1088e64acab3ad433e85ed0e620e1c03d5653849a565476655c386061dfcae1564389aa15b42b784db09be3b1c6278ec4abc70c9c18195c3abc63822adcc049049a1d3aacac6e71d9d23ee0ea81d31d6a23ec6e740b5809e042c05a81d3256d564607080e71b9e36cc0ef809701ba034aac0c56b0ada10545ed93ff1d992f6e20a8bdb083a55a6acf8ec4a8fb1a2c33a82fb2b914ffe13486550b993ba60c99250945b0e1455748fb8ada15c414e82431cf51eae2fb85e52b8502d601e98e280f702d403d838300f60dec3d58a0a91f319f433a86ef0de205f449b40b5816a2aec05a88f911f601ec1bd85f70d162b941b78ee9145939de311924a80f702d403d8e770256301273bc0b500f623e447d837331a22eca701c67d0ad615b433a98c50ddd34b62b6857104b608fa086c03d0ae215bc04f810d0061279e0ef811c91c315b42b8825f047d22c60e0934280f701ec2b588b113ce007c038931911c204cc6f249e7916204ac4f389f731b9279e1bb8d2c93cb380c70a85911c1522c64f288b10d1627942fb89e706da39dc1b98ad09cef04ac4f28b2693cf19d403d868b05f617944f381b70e2e2c9a4f3c07b0d1662b41b9965315a1279605a856d0ae2090c4f2839b1cee08b49ff8373025636624f2c68b270e15b42b880b5048601ec4f28e751cee0e840e883b11c69279605a856d13ce08b44f29652a7ff14041168ad087131ad431783892d754e2625786b727fd4bae042808706b13a267448e4886a7109c2128ee680f715ac03d856f07d20d4c96cc5f710613c062b5856f0a7a0fa2744ce350b2239624e9c45907d10d4e03d968d25b202d413186e9025655ec104807b079a2bf41a9856d0e760d5c4e98de113f636646028d8925d610aca3e8b27045a15647414de18c121a4cb2193cc93a715ac09589d297b7108c2148ec695fb15b42b8956a929b1034762407b86a619f433a8f010dda2534ad9894d1e0201ec2b58ebf038206ecc658e512b2a35f24a6ce890e723c0403d868b0ad619d44a682ff31862f6c57e8e651bd60b945d08d2d91be0dccb2a4afd8aea2bf25edcd9306ee2e5257ece69098a37824a6cf011d121ce403d8353016a17d42f2856d23a255ec16c9581050a4b3c23593891a5a2f6c57e8c95045a25329c4c5f50bca11acac29569271237aaab4d5b9271239ec7638049049a05a4bb85389aad202d434583d52eea4e22ac2cdb31b6e13146cf55818bda17941a9865b1d1155a62b589d393a6364a9c4cccb06e6306296cc35326793c063748e8906a6633203dc3531e021ba4ac080b5271202141ac807b00ea4b641a98ee71d9a56141789568ab0b02d41ac85f70d1617948ed98e9052956062fb85e504c6099c147538986a63b347738e8925b215b405a8571047e0d4c74393890bee17946fd92eb02f655a66fb84c51a666344c515389816a15b44f352eb8bca17dc6fd85ed01120accb3452d986a63c0439c8e8893cf23ec4f3822d11613a2609583531d121cec7804e899d1204ac01f856d25b24bac1b989d30b52279cc688500a5d715ac2b696cca5b315ac09592d92b0a17d42f28d9107aa4bac66452d98e763b3a744d8cf1d114936ac88ddc9d1349342b680b50ae2099c11f83530ad63c047678e6f1d1215d46c68bff045a2c6a926c3530ad63c047678e6f1d3615d46c882ad16353ba60d181a724a13afe2fb85e50529253673d845d1b5522b60eb91d28f5702d42fb868b0ae215bc4568abb11620df4568924d06dd0d4e774835315fa2c543d586e70dd602d41d0894d1d7e2c12774c7ab0dce1bac05a8bf917b60e844a68ebf17cd0d4e3d586e70dd615b405a857104d608fc2d3839b07420d4c744822d1a5a25346a98ebf8a0e3ba24a6c6e70dd6561c33e868903aa13f21a9c0b50bee15b4c5583528f571eac4a686e7016a17dc8ff8ae51d7d25363d586e7016a17dc55d91ff15a20df475f47ab8dce1bac2b680b504d6169c1ac817f2b0e0d4e5c88d83162a25345fc40b58256639c4fd9581016a4e242f685e50f561b9c1a980fb0cb91eaec7380b5069e2e8410887ab25b2639c05a834f174227ecac095690bee1a2c1b698d4b1d300ec05b812f24a1639eac0803b016a0ddc1b9834f2cab17b42fa868b0bca2d2c4709654b1cb5cac639435386a61b9ca7755818bee02d42f28211052902d605a958111ad635e2fb85e50521560605a87ab2b024e22ae1c0b705295606ac08e590caa3972ac0c3b11d5e195475840b58ada15c405a956f016a52743bc867d0bda17d42fb868b0bca0cdc0ea839f1bf6595205ac0b52af317942fb828ea62b) (ReplayFast.packedGroup 6 0x6f47129577010a021c215835301ea0134020867d0bda1a242fb85710ade3b1c0fb803103ae074c994959b09fe1cc45ed926d00f636cc7418deb1dc6384477c8ebb1be60934187803301d605a49bb4d2d819234b400980410cfa17b42fa85f70d16374c0d981bf1c4a55dc6e78dc501520db403a8081010a4d2c6e8848924a207dc0ea814b1b9a3754398835d19b611dc60f4563af62004a064cec91a5a004c2b5856f1b8e586c06440d38ad615b49ff40c99cb23ad47198251006e15b42b8842701a65a3472685631c723b5c07880c90f3a59c46fe8ddd04ba57426eece3528e20b6490a40c9819238643af8e510ad615bcadd83e91b4a116404795f08ac715bc2b180eb1b4a15acadd8e508ac73ad471991b31c6a03dc069968d1c9a032472c842704a200dc02680410bee1a2c2b8856f0ac6369404b80310202042c6fe816329c20c3c181830b1c8238f413382b506da1cdc1cd45639c6a012470c8e59084e38cc12880370ad615bc04785630e9e204cb1083e88ac738640478e352d1a39340b18dfd1c12116490a82d90ec5034e72c84271bba034c6d280eb1dd2158c0b381691c7a61d472645639d6a38cc8d98e35009239641288037008215ac2b7874f1026158c70c89d32c21158e8d98e3501ee01342b8856f013e158c0188dfd0202538418795b51c813ba60698eb531ad034e026856f0ae2010404b803101e61a2434595af01a63ba4762811c9dd317b42fa856d02965d1276bc67d0cea14143794eb59d6a39642b5856f04c655ecad982d91bba5a3472681691c1656ec01a84271b4a03aca5c95b924da38d2705c5f51c153b3e13591f89d9b15c42b7804d012e3b32764c0132d1a3b22766c0311d971a2434581d3039e0472763c04d0d121a2c0fb8ec703a60472764c0132f624cf2712cf01254d34b6009856d1c4a11cc9078d2c9d8f3b140fb4e4588e6153cbd94e25802615ac7128e451bb63922762c1911dd139160098e4501823822722cdcf1c1217d42f680c30912391275ad68d1d4719f433a86f29d2305ccc6f4e7b864e2bf2712c0130832389472897b101ca15ac2b7957707d211642328da5011a02bc3b287f709461914a6298d29c4b38940094e659dbe13747074e258bea0fb42f680c3091215ac2b78e2507d2391606198c9036617dc2fa80a91e025a3402085710ade55dc03a8081010a4d2c01884590cfa17b42fb9299256e637c0a58731293e37ac03d4e258bea06fc705d3bb1c1315ac2b783e89bd736dc6dd855925f9373e2b58dda9b6701ec33e86890ada483c2818cdb19b3336497e4d2d88f611e476b4bdbaae22f6c26b84db1c152f6e76984df1c19279e027811301312536216959e91f704ec3c3880f0a252386073960a8ee719f4344804f00a613fa37cc10702750bee0269410821b042c928401380263b22064c04d0219004e76582fb0df2391407780c91c4a004c70496432c15004e064868b0cea19f4344976d002637ac01e85f50bca013c08592510ee6025c23588b18256150a3b9c0131bd6042c01e804f019222c237cc013037a37aa17dcecb002637ac2ae81bd1c890abe40995ca8193004c0db8dea8027004c0648ea3023e094c1278e9128fa3992009c0c91d46059c0098e0902060bec0928777055e1e7c078894d1d2239eca4e8d2c85f703241708ea2855f040c02380c91d46059c01a856d0ade1dc43bb877d2422105496784191d8a103c26a813d06060c2c4708e7a802703247518167006a0abc37c877711f61dcc6e780450e9e1e6c17d8e6505c60494009820c813315c42b7803b01310bee47d82af01921dcc6e7811f0d1619d417d80c9023e51f474880451d46059c01a856b241a564c73d95891d991dce37c8777009e032475181670ee6399401f85631c4a041417081248ee71be43bb88fb055e03247518167006a0b8c092800700261dca47dc0dd01ca03ac0778dcf1b66391404b94e28df31e7c37c80f1129a3a448d98e7a8df300d415780c91d46059c9088009000a1e7c3b0811f1d9215a40568e651b6651f40df88d6855f105421284192ad23b1a117c0e92b950326064879b023e00d4344868b0ae215bc1178e7b0092253447d8e9104922f6c7228165075a3ad415782991b9e013437c8ecf007603cc04b803113ce034a767c6f917b608bc73d88fb1d2209240249581006a58a237cc8fb1d2208bc73d8035009203243cd894d04922f6c7228165075a3ad415782991b9e3c7c0ee80db08e61be476386e91d9d0abe78f9581055d3c7eb2a8ece97b703243cd822f1cf625344098bdb1b6606fc7644bdbab9638940d98ec891f723ec6e78bdb1b660234064879b045e39ec4a68f1e97b70a145ed48fb845e39ec064879b129a23ec02680c9102600fcabd828505b236cca5c95cb02ba38942b18e0897b703243cd822f11f639ea4a6c0f101d63a446d9828511f753ac732422f84ba49b2064c77f0192578c57e40c9823e00d473d8049045e0324704815d2ca656043a780eb1b661a2c07880ef1d223914133828502fe476a3d2c4d510a10326117876902ea1e9475a88fb17b63a4406495911b6625346e781df01a600940a8559197b63a441338175045e047c345828523b525363b488fb01be61e2064c56d0ade020407b80fb1b9e36cc064847308f225325edc7a51d6a2f6c06e80e901da038c6d98e451b9e)) (q (ReplayFast.packedGroup 6 0x1894325459d8d325cca2cdc69326c916661c293ce8aef159496944838d2a18149f643e58d86522a19cc3f124450a9e04680df1ee661e2148c6990aed016e36586a3058a5c7202cc60524ed015e028804f0d1a19fc19f4009aa8604ca002c0091e2e0014024900d15ce188430a861b00b240cc02d8057106e254202dc0050c36188457383e520462b9c024900d000a185430d8059206618840048f17106e11744a84009800a01248068ae70c420a2c30a861b200e016481988370012272a02cc25f085e16642e6405788561174811405586ba062a004c5752046001e21583e4800b01147b5800501e603dc03f8049201a001c909935704060a42003c0451ed6001407a900301ee404c024900d000e0c841da9018800f01147b5800501ea400c07b9013075a407a002c0451ed601248068ae70086384c708840d0906120475e8cc10406274c4ec8599081240cc1539213106e22bc00288a7110626849b180890d5e218c49383912aca068c0bf81e2800b01248068ae71c2601147b58e11081a3af410182a724262764202859913a6120c660805b0cb6001480f83212b6a075c80c8ffd20060a043418f170f3a5cba002c049201a080c9098ae70b3a01147b580a10086384c708837b000e3efc2cd8281200e001478b4007807a47e4b8d8338800b01540058009000e001402b82e500b252d2457cae7008a3dac7098049201a1034708848319823af410182a72426231424088af11e6407c8f5837f126923ce0228f6b0092403419081d715fa406241bc8370c92404a153cae7009240344ec85992066384c0228f6b081a10242ce8e111d7a09b42418cc104b608dc12e90130cb6406432488a7134223cc35b82a713e64d3c0eb8afd8762400a153c04500920e3c31982a7242e1c8a4eccae70092403470980451ed610347088ebd0406120c660804b047a090c12d825f118a404c32d90330c922764bfe89f293a7021c1ff823c881b035c01480270142028c8fb974b081920de3228049201a01147b587a984b656da2cdc27f050e166a341c049201a2b9c0048e131c221ea42cd827f0d051ea61438683a00e0b7c106459b9d7a372c2cd93508ad315a4a538eaa894f1ad4a5e42fb88f611e48ad410d821a03bc17d81bb0382394217dc10d05f606c407784a70d050bee08680ef0d121a2c08e82fb0d061a24345811d021a039417d81bf1ba51a0e0728dc6894f043401d80dd0d121a2c02682fb023a3b149c742fb807615c42b782fa89431314a56410d81d604321b7c013079a15d4730957f06163802086c4a1021a36d46d180ef1b4a19f42f685f50d1215b42b7868309fa129c216840d0916014c0778da50cfa17b42fb868b0ae215bc0eb81cf1d9603446d8836f0e6200c497f807a8d0736ec33e85ed0bea1a2c341856d0ade19d4209934d0916021c21681d724da36dc6d88dab2bba136c2ac830f17bd12860778da509421ea46dd47ab8efa04ea3d4c10d1b6a368c0778da500c6037433e86890f525e2c27e47a99b3e040c00983cd0cfa1a2c341856d0cea4d3421695851b6e136c288410d9b46129c6dd84df1b3e040c00983bb08ee0432253c0ef1b4a12860de8db8821b017c031810d02750d4e3d48138821b1e0c3ef83f281ab5154b0840c988324842032c41d2421004e009968d00265ec42b68571021a09140328ee7049a08f473f4065802633ec2b5856f2b7604341a9824d01aa3a8c06484a10abe0192250c10d048a49b2032c06500c2378c6d58e6d2af60b64253435381aa043403280611d460324ad88df706a655ec16c84a11b7e129ea5c9622894303546fb80c91d460434ad88353050a56b21a9c06500c203247368afd06060c9c41b8e1481ab0434751801319f603242b595b31bb639b40db8afd064e0d4c25095b101a91286ad98e6d15fa0c9c030824504a237347008e1d0abe582a1a9cee704a239a2086cea3002633ec1a980c9008215ac2b784a1094e56ecad98db7036e38a4b158e0d0f560432253c4a11b9e3b4c25380c901de3b9caea8def006a532c6d644a7802615ac6ed8ea3068237546d484a11b6e032407783531bd634b422c84a71c52576cb0844a799f60d4c2508dd51b6e3a8c1a08da91bd634b422c80c901de06dcaea8edc89431284ad480c88943004c2b5856f13a603240778cfb00260d4c7518ddd1b9e12846f580c902da0d047048dd11b5236743a7806b10261fdcb0884a71bda06dc71344a79be655dc0db8081010e129c3228649056a38826f9c4771be536766f580c902da0d046d4806b0fee36726e8cdd1002538261a98ea31b9e37ac064816d006a1d4c6d6c7951c1136766da84a708f219143248d9d1b5a03dca6d4e0983e20322250cdeb019205b41a080130ad615bc1f4846501de36a403587f7094136a601a8037006636a46cf4deb9b8a39ecacd4ddd802615ac6ed80c901de56c40b683531db6012c6ea8dbf0066587a6eac01319f637462b5856f2b751d5608287549b9f373c0094dcd8ada15c4ad98e6d1cce08fc26e83271c0136a66d495b31b5d0436027810c9b8b012c0248e7c9b67399476a4d2d9c12004a67dce0b002513fe0b58ea681ab38bc70a97151dce33ec76d40c98026032469684ff01aa06ecc6440d5808217b42fa856b1bb66324766848501a9158e04b809f039113fe06480132d1a34b42b181b3037e) (q (ReplayFast.packedGroup 6 0x475e1859736a3ab098c454c17503aa22a28e1c0e904924b3411748f9a9d60b943cf877713b1006e00d88f89d8b006c76251bf803663428ccc01b31b524de00d8936a327006cbb7518d80365d9a8c5c01b2d011d2e00d874aa2bb006c8c9515b8036462a813c01b27bd053600d814ca03f006cc48501380364632803c01b2839400e00d954c9ffb006cb8d4fa1803649f27cfc01b30053cfe00d976a9e3f006cbc94f0780365c9a780c01b2da1162600d85889df3006caa74ee980365b82773c01b2d613b8e00d92609dbb006caa84ed780365a7a76ac01b2d0d3b4e00d96589d9b006caae4ecb80365972764c01b25893b1e00d929e919b006c46641a58036069275ec01b2a09219e00d88669d77006ca4a4b9780362e5a75ac01b28313a9e00d94769d17006c9a34e8380364d2273fc01b268539f600d92589cf7006c98d4e6d80364662427c01b109d399e00d92bc9ccb006c93c4e618036497272cc01b24a121ce00d88729c8b006c8f14e398036477a018c01b0061022600d8088909b18cc4264e33835e38ca71acf3f08ba443a719d25f03a238bea2283a088af18e41d040a7814e115a714c01b31a236b2713c7052fc9389600d868705aa0b4c13b941c9c4306541ca979a9c3b48c492a982c9c33159434d82b910a50566344867f0d0a19dc0ac45db8baa176cc42870c9c2b12ec25a84129c2318f411e4e0d82c204e2705c6993101032602580c880db10940364e098dfe4ee205ac1790169267e346899e9c0300dcae04dfb8d326292426c6af109930962a48c249be71a549f64def8d2a4d9a67dc5fb19f533063018cc091c75a344714ded8e323912456c0f5115937ae22295989bc71a64c3e4ddd8c1661aa3f5c60b0fd5375630596e29ba715349db4dd18d46475a4ecc15d13b1373e08295e49b9b0b1c17c44018c6e10026dfc3952d9d36ee25b96c29b6f0b44b604db58d465e226d8c6a327d536b635193d09b571a8ca834da98d46545a002c0470009368e0e795548aff1a8c2bf4d9f8ce619d433b867105e9367637f94149a5b00bcb654cfb8bd64e5a41ac6231069330631192a297bf55dc8f34afd8d464752573c5e92fd527de37f974e8c8f1bfc32349f3ae765c8a4f8c3832d6d1d1e358874693d7006c21a82692331277eaf5855d25a12766081812493a716044e7c3c32c35032607780c89397057408184df002246fa036c55900d9270e0db94449317627c9b24897809a014c243889692e31a7c93549498d3e1c5a499c79913e9225e44b888b110e153c499493588f2409a499c053009a247a496d1c72a3a49ba493d2e32436304a492c177124310b4441491d86561a3a0fdc1fb0ad10bf635182fc922f1b7436894e6922303d48e9490d8b7a4c223efc4731c8a5ecc2a38a848cdf137cb05451f895a1ac4312838b2d8a19bca9088770f921c8c28f836280231db43ef80c700220fca484c575098a2dba1edc3bb082e0f6a482c25d02f60bb41ac48f584c60bc4aa1900491e3107c01c80ef02d61d3a471c17d0862146c37186d70dd6589417a9005096e58d246fc6bf0de5236636584f891ab006c33f86ed2c9a09ac9e148cb883e109c8ae48c7806a00cc78342f98d460be245ec01b0d021a3453a96c3006122de0ba939b30ed22a6191883d0d4661da44dc1db2de5226601b945a85ff1a8c16582fe900f058c09d44d3892e124c61044cd89a6199c26641ff851a0a4c0ff822080f3006c04492c504d21bba03bc60f0b8652da036c16909b6144c403885080830a74a76800f019500feab7833a807b3d3422e913e8077178c48e401b8036226c488401b807600f44998373003500f6988806c8037226401d89f700da01049f2801b113627aa00dc89911520ab4322807700f20ad444c806d1d16273c00d8899007627dc45b803d0dce48a201ec06d007a00fc17b48b7913225c424a89c28037226447a80790036484c454803b13ee5c344ef85a9045a434a036c07700da231a459c5fd08d5229635c928280db00ec036889b11bd01b644c803b06ee01b44fb489b913201b639b806c913301dc03c97032cfa0ad217dc2fb1f4211dc7cf403b80ee01e401d88bc8ba3180c1c386332546492493a438d929207c201dc03b2cfa5c0c30a82a91bf60e3413b892c871b59f42e88633007600f400d803f00f20e341b888d91d160bdc90988f5068220b435896bb13bd174601d88a90ba220dc48845d1807622a444c85d1114a18446fd827706e2226a01dc03b0ba31914488403b8ba200f401f88b30d46470c01d8373121122ce1b986151bf609dc1bb88b6911b18dc4f8406d8c2a01b22e8c98b0077223401d85d106e60ddc45988e28ba3174474588cb10ca4c5c8ca92ff24ea18ccbec92930d5e0dcc490890d255e24142a78916919701043cc837728e6232a446c03b11e23a2c46a8375124a4a6c446403b8076244603b88c780f222f615a9702807700ec1b9889b0ba309dc30a8dfa8077174438e88770e8a4e641bb803b118e22f201dc0410076112447fc61308d5231e351803d007e0dcc8e188fe910b08b441c45d1924e0dcc1c289110ba20ddc46345d1870a1ac434a85d1056e0ae4a7f888492231ac434a88b712220ae42e849278d621a543518373070a4c4448885d1056e5f7a479c2b90aed22be42188a7a436606a441c4f10a3520de39c953c8d07) (ReplayFast.packedGroup 6 0x2422189c6b1062529561e684cc835306a45308a8f0a9629e20d4c1a90a9e153452a4cdb84ae58aa66cccdb19b137b66f6854914ad336666c8ceb1ac549865d5822d159149762ba84230b652ece5d982b91695496621e9842a4ab382440a52518d460d3c377518d88a646321b4c07d06b1068e16a81a306d1485e6018bc7092e2fe212ec25d242520fe314883e84bb097412f86eea3ef12b462c855923cf0f549b59456907749c490947a38d4e22f2118c5910b6220ec3ed87a307ea005c11851a79832319c349935aa0c707940f481f302a9229e4538c12a05b0aec2bb4f738a9a152469e4f538b6a6012787c54d0aa6358273ccd6126aa32da6e1c62b0c4a469a6a9c2752c8933e61e183e699af099c131828c9737031417c82c924252c8608195e4960b037cae548fb82c623ea580c36d29ba1a2c16a900695df14fc9ec45d78bb2175cc054a9bab1a1174816418d820e0632534c56b0d421a3a526c5cf0a924eb2503d29b2d1e1ab453481a114fe2a6c5038633149a2a644918a88949b1a7c9e58a89149a2ade2e785492fa52a6e94d86ad070e281a519c5490b9e1c7c9498819288d0d4e30d94b6818b0b1417c400f8492418c3b580c5001a003c1a949e382fa584a4eec6b10b9e20642a486fd095a14842ec85dd0e462eb443b470d8d421bba2e7c9dd0a9221f4a12886f13c62a6c948871f2526198c2e786330e1a28ca54dc54910fa5132519cb2315e24abc58149e38a9221f4949887d10de15242e78b1f28821c7a4eed67d10fa1524a1289dd0e3253d4948871f252620a43578633156e2bbc0a68b0093bb18acc5b49c38aca0b9416e96e50af91a9e00392072f0a13e22dec6a7014216f46c087332f3a2a22353c6a7118a02842de89c30aa233ba4e1c3971a864a6c0a795010a020dd45c546a7814216f45444637887a54d49b245bda77a18f48c485bd0e662a322dec63d231255242ddc373146d02862a380a10b7618f49de91892a9216f4518873306e6297a2dec63d231215140a685bd186a29da2dec5450c7a46240a6954906e628ca2ddc0a10a8e16ec32095490a0223141b98c35153116ee52d929b2f3a14041b9873319f9028605085450a92354c54d929b0a02053c365814306e22e6a0a1c2c5069e0cec17c80b184b25d02050c9dd0a8e15240588a6102861a7c2a4854719b629840508143253630ac0a7837116d24f644e19445090306f40f040a38c221ce4aa040a18a92151c53081430d9256bc05080d701ee151c2a48cdb14c24a6c615897700f60dc45b486a70c3e12e425b8ebc814356bc06185490a8e29840a1929b18560dfc138807b0052028c05084811a020ab4b2487af0fb20dc45b496570c3e0a5466b8c852e0a0824a2b8cf889031c0c31b86110bfd050e94d8c2b06e6340a058c5490a8a120405885ba825b58140468f72816327742a4807b029a15142408d5714f2278c20283ff0d9218fcba6830323e637ac15685bd01120ad40ad81430c4247ac62480b10e761c0c8f4827504f23ff4018812d06e22df2058c62108b229e431f974d1d3e40548f4813f04ea09e43bf8031102606448238189016203047a145bd8d9208dc2e085a08903053453c848116090d3611b85bd2f8104b61a6812d23e92c1631f85b92cd1282e13c80b703264ca2240c48114152bce134825b1b85282e30a9540890301ec0a6848113c60ffc364863f2e9a19543298dc3091608dc067808923d631241b88db516f912064f183ff0d9218fcba684810b72370c11c82371cca05240c8918b03c1278ebb485b90c7e4dc42ddc14d1aae125c651414d8d9218fcba685bb04720534745845127810536364863f2e9a05324eec5490a8a2c8436489d70c7e5d345828a0b0b7610240a78239316a3a2c28149d78a8e152457949c9ad4609dc16386a90c36087cb7c49bba43212224d6c60f0b86196a4cdc6ff30c519963678664930f098c1ac4969870a5efa4a5d38723d60b5473248d1869e5de2174c037006a0d0c15c869d05d1199690096d28a4f19944d6852713ba220629f86a58c3e2522332c6a511a219943f3c3710a011a9629389dd2cae252c4dd84970fcd199629389dd0c3e261c3529657297e19944a589690c162722352c52713ba09dc0198039006a2344440894b018215043528f0f1ea63a94a4b48818a4e27744c384ad0d3a5cc43fe87e9006600e421e845f0c0e1f9eb3e89d68ccb149c4ee91e7006600e4b2b894b087a117c3f292950fce1fec440866721ea19940c297592cfa1ccc79f826d13ae278c73c899aa3cf149c4ee9657129600cc01b91c113921fac4c34969858e5082333c4ad2e61149e44080370072149c4a58de113923b341bb88d08a4f149c4b4860d0cce1fa443694f7130d199e01980392df5149e29389d70c7600e40098667135a261c8f3894b248e562a8f3c695095a5cc43fe87e9006600e4306944e8ccf149c4eb803900264a34ac545278a4e252c24b89ba8a4f47dc4c3852722da26b2293c4ad2e624eac01c80371bc22724293894b0c8a479c280981b0d2e4fbc46845278c8a479c2808605006600e421e845f0fca1fa494a886d26ca199c34b852711a20614b5151e7a3ce275a8fbc695130d479e30280330072479c4a5843d08be1fa44369399130d479e440803700720dd44688ecd1bc227228f1c37706e62cda8efc1070315)))) (q (q (ReplayFast.packedGroup 6 0x28419880170382478408582af0a7a0d24afd81df281a24742d1c5e50bea11aa1a4c47707da13cc29380a10662005c07581b7090e2a6c057875f0fa60834b06949f1ef50836085817109aa1534a798cea802f03ac08596d305b206dc8f082af02e2013cb4689e311c6135427684f1123a1a3c0a882ef1dc6077c54d820d08b258c47be841908ee005a106c5432f0a185ca1886e5247d005e057949f0ebe3de47ba87d30f3a093c1f9801704190cc608580a1055e13cc29387030bce17bc2fc87071cae394c72f81b70a86070470d84591b4e11ac04780eb13c602bc26a84f10ebe1d943728e4b0fa61fdc72d859f083211dc1fb93430b22192471b8e3b065e473a157c3312ce90a9e72b85591c9d028627985271c520704050424788f258b43b7960c814313cc2938e29036e042c0b882470ab23cb481d80eb014205440ef8f7f08f6520c1578768814313cc29395ab048e156472782a71e5a4784198832306560cbc3479215018a09841a4814f2e3a13dc050828701b102862ac909b08ee3dfc243960714ae424405089d321510d2690a95fb1efe581c84889d32ebd091e27985271e5e56ac71481b7207e023c0758e57054e47840858171048e0cbcae3815502a208140ef84f71f06427c05694a52c59091e2798527214e42d4ad58e29036e40fc0478247084a395c8f0810b02e241ac024834903be3e0c3e1850d02de420419193ad270a0bc417686d10dce0b6483084f70b464be43b18487092233423e1c0eb0e861d4c761875f2c0a1244057434981d6429c212810b281a534c181908102de484490a87c305b20d22153c4f30a4e38a40db810b054e077ca0694d3065e24148538f2f20d641dc81f9081084a231a482c2a703be042ca6984f30a4e156483983af20f90a9e27985271c5206dc15385591efe41cc796903b08f608bca529604854f13cc2938e291eee56ac0db82a702e2042c197815523c2429c7978e5720ee40fc7c18425048e0114117875f0eb61d4c761816f2c5a427c840890509ed38a6852855921590a9e27985271c521564797906b20ee0a9c7c14e299efe41cc79682a720cd160e84083af20ed149e085817103aa54a4a0681bb29a60cbc29381f7037a06bc07a85830ab23d6488b90e91f520a9e14c82a68b07160c2128f5d227243bc88e9057118f05bc02491c28b0744641d791348a4f0754a06810b02e247f40dd935f009e07dc0d780f51cfe231a279c035007200cc0098e290a4e05cc0ea858309e6042cb59940d23fa231e965857fa42a1a8c48e44f3a9e200e40098033006a15fc6d08f0b08624c4427984ed0d1e1b6c78945838b0615fc7864583837a06ec7ac45279c5200cc01c8527118e160c79681c12149160e0858039002600dc4f184f309da5b4c3518e8d0382394c2c1905e9d1b1a8c01c8013006600dc6d385831e41231e84981c11e511616351858385de1a3a293ce29006a3f3c7e88039006a3f2c2188177006e3f0c6ef88c700261194b0a948d07d6146c2c28fcd1faa160c279891d2752474429385911f8938a601a85591c523a347e945858b0a0faa746c0331e5e07048564e299c5206ec01981bd1eb938a601980351e2215fe07c8e90848f157c2ac90dd275600ac1238245065e484a129c1d511521c24382839c848f075408b8245009e091ca3c8323107a1af47148398848f05cca94825321be091c12490da848f05cca9490d304a600ac8658e8f1d1a091c85c857f0d9a539a86ec559277205cc0ea952902a20cbc86e82538496094c86850dd82e654a40ea94d321ba092487f50dd83aa05cc0a8832f29a6436a869d0d32786095412490dca787434c865824d2201434e125825704a6434a86fd0df0492440a9dcc5590abe4eaa9dbc655216d4eae85a93b7275641ac12686e721654ede19793b921021b9c859825104aa4eda9dcc24f04a64ede830907703fa48229d6c32330214eae840824b20d54d7e0ea95369e4f3c8c1258f2682b313dc0ac43dba6be0f6a4cfc2d5133d3dbe2568a4c801f0a64007491d89da247254dc08f011a3dba00ac1d728cd003696a84c5001a005454d539b9902324465a977d19554e5e20c89cb88ee272a9c9cf5f08ba45929c1c73323952396472847b08ee3e9a9bbc641312d20fe138883e8baf175cbe54b1d8c5a2c729b5c4af270661929b3c6a30ada1b24a8a4869b09e21a29b1c56b0c3617fa9add4090e394d36357854d0e3d4d2e21886d70dc657cc67c868e91f7041c21288faa693150c25f96c903820f0c2355347806a56fa000c0472c96031c0008742a687109c251533d882e0eec23c95a507ea4ca63f18764a637044cb5c531782065672988c1810a354c261c091ba97374d5c12f8b9aa5ff159c359850709560fc44298801244508fe102823ea09f40d418790f285770aec1608b3497c71ac435686af17c53c76827845d1e394bee624854518a94b4e07b8088a5a329c49518a8ea59b207c2b052c58b5232ca95ec4ed06754a9e2a48a868a3f0b0428f4aed8a0a5dda313c6290c4e188c5764b77a54e15242a68b76a54f2dfc2a98b78970f2e445c3854516f94a8ebfd8a7aa53f2c442498aeaa51b1a642bc527d8d6e4e4a93cd2fb238d49c62568758a4db2a14a1f8c5a950b134c53ccc0f092a301a538ca71150a151453c4a718a9a1524538526b8d7a5ebc376490985ca) (q (ReplayFast.packedGroup 6 0x157c88c494d8aba4cc2492c433000e11c2490c64524da125c24a8373190506b601a95bc813f027c0ee81ac923b059c0b2815d1ffd24161ae910a91e357a4056808d1f45231e1d88fdc9107013496947f780a202223edd0790762440a3ebc73b0d724d3a3e1cf091e863c5479a86e923ae3cea3d5c26104ce0bda3d2c6a306aa1bca3b7c0ef01d63c923b1c0ef0ec51d9624b849514811d8e07580e51e051d6e35f92508eab05ac0af8fba8ea3013407980888d0f3fdc81a9155209e5cda339c26104ce0bf230ccf010795185e1d983af210910060b284008b131914569929f15b515fe029842b011108fe11f91d123b1149e38294f30e4a539a278c175064e055209ec103027910060b4815d20010f5e0af816d1f79019602580648773044c0aa4153ac3a054a1a4d30511e10cbe36282c5066d0a9e30992a08283186c057c6a12391002e0b295ed0eaa1ddc00587d707ad005e00b814125ba02bc2ae855f0dd23b92057c017015e157475640af8762005e00b814125ba1c1c38286871cae0a9c729832f015e03ac6d381b903821ba470d8ddf23ea38fc6e782e10ee21df419884d509e221446ff433196ee2e1a197c42d02b60cbc4418dfe865f05843748e3e815f10b472b80af1bfe13c40bb851a815f0cc421680af065e109c3728e5a865f011c1958ddf038206dc28d8da71c361354a6881070f550cae02380350e8605c63be87a50a3502be02383310e0e1c14381817d1bbe00d437285190a86396c6718459084e11cc2008514802f050419580170aba394a00bc1710cf61a142fc85ef090a1c1c382832b19b2140c26a814125ba1c242ae8e4b08ee0cbc1a48331015e1ba471f81671bbe005c0db8e431c360d746158549183d0cc637286e91cb6095c71f40af88ee1064025855d239a1d3c3a1833110261f6c24b80af2c6658346d383b92bea391a1a4cdc901d656bc6d343318832012c383870306621452197c7070e0a25842a48974865705c42fc85ef090a050496e87070e0a19ec3818e571db203bc777832f0dd23ab40b586e50b3e3bec12b854308b20d2419584018c8a1cea1a4c035006637d40e08dbc8657106402587510a2a207423c85b11bae16446e58e8482e317e42f7848502821a1433d84f919c6395c2af8ee4828310040b887070e0a17e42f781410ab24b4466c8485065606041a4432b80a61c143818ee10afe07cc215873b0a4e16220a0c40102e2185c279832b1dca11642128eef036606f40df8e2d1bea36846de810502d203ac04780af0ebe204c3ba87812bca52c40928ead0a0e0b640bf86e719ae3bec1ac95b906063a140a083271c25185e777857f8e0e17e42f387030a8606fc235440182e2100477f44f38302584a200c7070e0a17e42f7855925a2336477581f306934c7c28d433188b2150a195c7070e06150c2bf4171865605c4342867b14ea0cc40e681b31dee4adc1a44331865605c4342867b14ea0cc4279840106930d242c4c7050bf617bc2f387030e76196c2e594a9052510060b886850cf629d438286870bf617e4339870301fa1cec95b89370a4e074c0a7814b010e145c8c884010de60fec9c291db23a25aac14280a9006113ce19881710d0a19ec53a87050e0613cc39d81bd0a4e145c2bfceef0ab23b82293c0fd05620222279c5fb0bce0fce0dd829286931c142f785e70e060fcc32d873a86630cc477b81bf02e24adc1a443319dee05c4342867b14ea19cc0df81f5066202241f985170dd90fce342867b086a10bc27c43318bf6179ca6a834886570cac77b85fb0bce06fc1988292869317ec2f3829286630cac77b81bf0cf61a1428184fd085a29d42fd85e729aa39b2197c7050bde179c381873b0dca196a195c5e70cf61a1428184fd085a29d438285ef0e061cec372865b056239b2106c2e128c105c6342867b02e6060427e40a193ae2c3200bc4f30a4e028419880171caa0cac1a481db03be427c81f8f83083211e4b16876b0fa605c426a83f32c1a0ee484a843107c642b40e08459293e3cba0b8c349213e042c0b8815513c60cbc84a906b2b8a146c21a90b2802f0cc405084f30a4e005c728832b0692083484e434982e22482195c10b055e5acc2bf940c841b0fb42798527002e62fc050810b02e2013c0ed81df207a3e04243962d0ed61f4c19584d5041a05548ad832f2d565b4a195c4770216013cb19960d0772424c21883e707c65b4c37285890c32608200bc3310216028415784f30a4e47840db81c12da6005c7998f1b1b4a24943ad8f2b03be11dc781962d0ed61f4c19596332c1a0ee4794843113c613b4372868f05de58d2195c4f30a4e02840e080171b4a0cc449291e10eb6077c2438f2b08ee1064085817109aa153410693ad02aa53cc28d979906060cbc64284351e4e3c8c24b82311e61005e19880a109e6149c00b832b069225347244349869211748f0875b124a185a3adc10b055e5acc48e940c8c2f077cb188f7c86932494847432b89e6149c0508331002e03ac0db91e102160abc0b8832b08ba004c81c808f06921d6c7618763123a05440ef86168ec757ec30bd5d31ef50d260db95cb20710cae23b83ed02160284b6981c1036e478419882af02e2013c30b832b1cfe121c1a48ee32e3a53cc63b854d19090cae08581b723c20abcafd81df09da5034195891d2eda22c230bc4f30a4e) (ReplayFast.packedGroup 6 0xad454d4ee59d5a06e40f04ee18dd6185a716c1971c593b66382817729ce53ca76bccfd087e35ba756ce8d0c8a3a3ea6293dc9d1b00cc78c936e9cbf0ad4130803a9c9f23945098a3106ea297a724c68f06ca0292720c2ef04ca52ea71dcecb23b138de0c1851a81c303840738f04854b125424e82a49c6b5ab425f4e2db112232a709c3c3097d371e6e391229baf06fcb6f4dcbac823b2a6e4c6210525371e86a8591222936f63249156801f038c0074cd18dde480417a4a9b80664c449c184351197150c46547db872a38da30bc6170fb5275e07d807892433f843248ff89197447c3249184918f0ab4b2448b39ce65e2a3e1c0f700f11e5e2e080888f2b477483c476fa71e121a3aac5650d264f3437f93888ad305844eb452783b65122207c5eb1165102e22580a8866f011c81240978bca17d423340338066030404b411d8d161a2408e42d784ea21ca0fccecb23e905560859818813b0dcc59d409780661c1432286e50dd21b6c739905b317a025c0da81bb02aa1c9c6de817d0e961b6c36784850bd217d404e844d056a199490093c70061055639981c1036a1914956922b1bad025ec5e86451ce6416c39986db0d9e1ba437280330e0a0554393876f02820cdc04b81f9056a1c1446b81192b6a122c20785e929823994b8693c7241907e66fa80330dd21b3c39986450dca1b6c0aa87050e4e1dbc19b905b012e1e5c3aa95af03724a0c1cb922b08161f0c208824101de231c465804521a600d4490961e812f00cc37486cf0e66191473986e50db6055419b905b1b8e025c15a87270dca416c0fc87050db61dbc0a086cf0dd2235c29383992b9e3964a60848a83f35374ae78e4f1cbd025e6e380330dd21b3c39986450dca1b6c0aa87050e4e0cdcc5e905b2a622a6c915809711ae07142a1844f05ae21cc14181f90ad2392446386490f2a2e1c1b98e46970f2cdc24b8b408f2b0b9417090b88ad333443ca8b8720ba15a481b4dc780661ba436787330c8a1b9436d8155066e416c6ded5af1bea2a6e0f085272456235a19bd05b1ce61914988978b1d224e940df8e3b2efe0e5c91582411c6e0b6471f90111fbe43f48eb90ce82ab62f482d864530f64d3c2f8922b2cc605546eb83370372068476b8e2c866f19148d5853924da1a341b891f51bbd055682d987b1c224d3cad785ed1ce61c1427981812f1606c40f494e702aa0cdca22832c8f2f05dca798527005636ac1968e128edf5e146d094a285af47d417b868b050500ce38286cf0db60b5c0be89e30a3601d4019862108d617d4449844b088e19949008215006100ce3228e7320b60ad43228e7320b63904c3d82d702fa1d2c28d8e8d082a1b94bc389e302821ccc36d86cf0dd21c146e3828d0066149c33282ef042a55f48e890d3153637243b78e35036e36f46e587971c9138d6b518e349beb1d946fa849314b138d6322926d1ca61624490827106e6390c4f88d809b9319140d781bd2d4616249368921055a0dcc71a8cb693af0c2c00747c3a0ea0ebc83f42d78c8a39cc82d82b50c8a39cc82d8e4130f6275c74781c322da188436d86cf0dd21b9438292991b8e24743b7929704f209d4293811908d602949a2875508624624aeb90d31536146c038803107860b5c16c87c3118e392401a84270f2f19243cb49d78dca372437486cf0e66275c0e181cb0a86065ca2481a11ce6416c3228e4130f60ad40a0828d1cb20e626e4c6e50dd21b3c39989d70386072c2a1819703425e143bd8dc893af1914739905b1c8261ec988818103ee074471d928303920ad42a1891d0a721a348fa8e368f87434c3b7875519a21e544eb93470f853a367468a389c830ad478c47c58f8a3902747c62120b639cc279846b1d1b0ad448e4da188625b52019c03900663682744c431078658d2742c1770771102e9d297872e1a102c0179212875b5d6c4f983ad224d375e2a18dd71b7938460fe8e108f2f48443cb81f1092e15748c78f409cbf5c3420748c78766231a72dc1e107313966a2294bb1caf483419d4e5584c252ec906949285130a0414485fe9ca760fc676983f092632c2724c3b1076644026e3c5e50bee0a4a48ec5e927ed1d563aa891c882310b4208452782ee149a6d2c0131d12371c724933d1b49393ea2c92129c9739942444e4796ba125c5c74ab59562125c55a4e4397ee12545e64e3f855a162271dc08700ea407c0eb934e9c6f1914716cddf06e249b26ebcdd72eb50cde015820102aa1b1419b4dd78c92375a70dcb4306e65bb2709cde51bbd01160258049008a3e226ffc035007200cc7854ceb865a52ec675491d923a3ee40b08fc89beb1d945244ddf8c8a5f9c24a983c9baf0eb41da912a9b97057c0b5900f0c92406a6d0cda11e791dbe078876e881f121c216840e91971064465430f86120c3c86c4dc99b92286451b83751519372624b8a2f14220dd4528411d823a396216bc56f05ad36f683a8649215d295e0238a568f2b0ebc5c3440f8c82122c243844d081d032607781f10f2a1e5c3a980c911952a6e0238a9a8eab05943aa4da7817a02226d0c6491ead33ae2b8868e99c7107c213911099a33f1c3248fd4970f41bc3249082961b4b6c09c4ad3833a00c254dc04b0092402252bc049008a3da2520d2c51961275e84b84270832575c85049d381ea05ccae14975892e125449c49618aba))) (q (ReplayFast.packedGroup 6 0x4e12003c27723064b4466c88cb07660ec4913911f227642dca628267270a220c91589c9090e001c9c94045a306188413b870919b20ecc1d8924723d2447c89d94af216e099c441922b0089029e30a8c4104ee399c38484a519b242b48c183a707660ec48a8911d2272193c36e86d123d61d9c3ed80a7079239223b3ccd9215a0ecc88e82b305620ec489c8277244e0654c55900f038912966208a710c2a1c2413b8b0108e606549689177215a05b432280ef084a1d9c2524a719882406c5388cd9032a40e630a8e25270d40de9329538a03745dc2af90ac9ccf310413b80c11062072c0e381952d664eec76a8e67042e07f4bba88f50d7e0cea807d2eb23f1402e2838faaa0134db47b9c8190b9d31066208f7318a6311c2578e7918e6393c8048c17087a4e743198acea0135e948044f739cf231041af8e4f9ee6393c6ac435f86be34f48058d1486bf0d7c6ac83810b9e342c40c84ad156e4d04650979519c10d7ec30873b06be34cc805c50722ed0d7e257837107021abc2e78a4d103206141af884526da071c2ec97cb201603045ae500b8182324c34c967719794026bca8acf18520e1c21f85cf103214a2727c5451c9d310673c8b3d86e60ddcc30873b167a30f462a8b3f0a9a1abcb3b8c4d0d261824a0d83a707460e1483f834f174d2cf61b998610e760ddc59e8c4925f62d2c257967718ce469c34986092f2a54cc6154b3d86ee402459e967718824f34432919514660e1c561500986ee54e4a7c8693201259dc6195009a9f22cea73cd0091cf230fc62f8c5d189653e46184e7986e6351c6b08d89095e1abc1c097bf0e3e33cc43b979524c639e2804d00906e64bda804c33318bd4006bf88a369fff30a42488c169ff3185493d4fdd8bd217c432e4e8f9992124468049f3b0da3a3a1d6c9f3075a41fa7eccbc90aaa2fa27eac013079a025a2ebc549095a175a7e9cc5b0702361a7e6d175230e16448794fcb886a196a7e4c419083e45627e3c4350cbd3f1621884689db7004c21184171db526e64c189b907aa25127e1cd7907aa32d27ded44310ea176443b92929f7712b4c044fa986e630da7cfc14f07353e2695785009f070ac415980889f0345542ae908c9eff0e048aa4f7d90325f327bdc3952f3d3de61b88b829eef0e041c389fe92d31ac44b44f758d6a5c7a7b4c5c326453d9637e86ad272a4aa27aecca907aa35927acd30b0dca3d5e30997c69e830d540444f3d895a4c0cbbe4f3b88063c6a79ac14f2a013cce2db81409e6315843a485ce9e5f0e144ee4f2b87020e1c5664a5d949e124452e446d9e5611b23e1c04d0f853cb622580d69e53060495b4cf59e5233d424a8c849e57111cb8b474d8c0a1d32575c0a115d53ca624b8cf48bcf179c2fc846a88ab467c8d7845501ad3c9e04889de9e4b1194b0a4f2382763c2eb13877e9bdb041cace4a61888a28e251ac19f1f3d28c651a854714610b8e86482e31fed1f7e3ef97b31bda2982712c68b1c49277e07789de976705947854795a7e61e524cfc2cd133d094e191825285770aec5d94f218a925fea09ec15d02793c7e226937687af05941eb4f1b8c764dc278ac1732a51171ebbd919286a7171c1a94e1184b238426ddc44d1b753c4e31494029e1b0214aba4f0b81ce5cf2783c6a31e0d3c263108f1e9dab17f476a4cf599ea124c65c4f038a921ab49e24eff890e3a3c24580531da53beea1d987694430e0c1bf8a209def08cc19d4ee58c0a37ba19bc04b066d3b6635e8ed90dde171c4e78ee4865705741954eefa77e58542814eeb84ea3a2a772cddb0a053b6635e8677232e140a756d10b202a0c248814e8f890e3b44746c5f50bda122a050c0a10a9e1524574418d81220632183c309060e402a742cf85293e3cca1d4d13b223e0ea48a940d581d60352727cf731aed31fe63f91209c5b3c44b1b8f649c373d7422e91629a9b0e1c1c08abc93773534a4398d91af9248692192490d05232e65c8ca50aa632623edc39f2ab60e823cad35704860b2417c47159fca0b7c7ec46d382ca3f92313cb570b522d62228c45122d50d4e10e8352808b1114a6b89bb08d100ce01992290c8a3a3c0198e8d008a56bc9de841100663baa022c6451d1e0114313803326de070478c4627808a00ccbce81550c4e56bc0dd81b503c1189e019936f008a05f429394d70bc61c5471694d70be214d44654527886a146a022c03324523ab401995af277a104477280331d5a1f6c7428e4f0d724dbc2f68ed90d3e1a8c348817729e61c1408a811714d24ef42088395008a0aa431395af11ca032470d924a819330a41b88b66808b00cc3ed8ead2b5e4ef420881771d0a393ca79802b2f3a090c02286b926de17b476c86e30e0a1b4c293802d2bea24843ca90d3006a059410780c89d0b3ab40df85269c9f57e49fa8e853001149e75687db02ee00cc9de87050d72504c914936f2b5e53cc29384110bc617cc2f6811529ce1c541b686a3038a075472747db806648a475695af277a10443ed8eeba4523b96472820f14b11f6e75680c10fb5163610b858c953703940788f928fb700cc7568eeb0fb62a6c77247db80663ab43ed8eeba45256ba3edc033153607840cb985f03ce1914747803326de598c9de92290c8a416c4658435291a17349f287da95373ab40df8ead006603e4322941326de07442f8853520b6) (q (ReplayFast.packedGroup 6 0x37f67028e3d02c237f2702c15f02d6381284fcd4d15c60dfc60c50878f06201a83fc55f229d37d63b28df4a0873c64146891d247a088200ec027003a009413c9006a02f097cc264f95a1b20a647ca4df59bea2a2a46ac6cb06750c3e35e84fb0ce213f4029926b11a901961268064834f0c3c0e881a72ac20d9c3408ea6861f13ec029830e9c730a64050485790ae38e437a4fd19e02559a7c7d1550ab2453a75ac6330545385e88a8f932226091c82342438486484a575c5eb1c2d243687c90431f1e091c87b4243921a090a2b4d03121e244ec88f85691f610c3ea868eb4860f0c3c183901681432bac0508b070aaa2c52369cfd102d61b4a7e8d07f02ce3f42824d3a32e42090a75ac4fd0ce21a3475a4f719ee24122822cf570c2658f490744018c26422423543d787ae1002820d08b0ab2421a7fdc0311d164892753c4fb00a63a9a7e7c06d222d398e6ed91970afe483c731909e8ce319c433b84fc9f73376c1a9857e9b87370c93a86ad2f793dc67fd8f71208a15a48204e2b802637c471595a31dbd3b4693683811c9d13be2778ed09f4b11dc23d8fa4880310047e781631f7145862129160a493483c796846b01024cfa796d7971e5a11aa8b0c41f084e45828eec28523b948fe5f98bf50ba22fc2908c5190a2e02228eed69b040d476e1ef940ea39b0e1435892f12a4d1e5e2df8796a07f04ac8e64a2d870228b2727ce4f207d47268e497e6a39f13ec99684fd085e540a8e6c2770c3e3c6448e85fea393377ca0f436980fe0da20ffc62103fd470e655849119cd1f5e89c855922651cbe3eb872e9c87390c60047bd8d6a18bc3de51a78736455219cc6b30671431634684a907e21acc4019235218946669d992cca32749544aa5191af0e14028bdc4913091457e35085c507c1354e1208d52a2b320ac3415135870e5b3276ec567057208b41a183830f711ef6116838305720d0c3de48f38d6e23ca433c5291ada4a420d5c1ab10ce3b7281dc6af0aa640ea7b2c5671ec944aec1b8b6aa24b5a6c134970ca2234b1c97a43ff8d4644421dcc63f07fe16fc3e641e783ce0ee40f24117822e5b2211bc6bb0b8208da463c27106fe231a888cf410de1441e31f86bb1e2505d60ba94e8945b0e1c51651058b4e02ba880d70527ca00a401783c110e511d61c087b104e20ab4c2084752c9143fe10f9844a1f71a543498c32a1d31acca6196a92a01437e6ae8be91d662c1a86ec84b2db1409626d84d72049432ec2d92191e354316bb19230a1730f3405750b38c420a0c23550af8882006239ec4270e7942b631f91b4a1571a043784e499c921e641ef8030a15321e443b97c91c11429e6458493199d42962d3928c9df306acaa98ef8a1431a5c3498b88a13f1aec3509518a13b0d0c15c83832dd1426e35b82c110a9425e2a88cf0a12b079441e81e0a0e30ab41514583a0e2160a0d2c6890cfa0692102c20504b9069634581a52ed915a60718568846f08dcaf750918bd217c432b45ef8bde17e4245508f8d021bba83accd92305418633b867f0ddd18d66a28cf118b62fd458886351afd40f6b57984a9b7b36f48854fcf87ae10047e74a21806a4f9c6e74231849a08c20c6c09101ca40f40c6849128dd168e00983cd0b4527f651089ff06fa27f219ac2630669400688383af224d2976800837306ee283a4a6d6fd220e0e9c83a47658eca29723c4c789129a41823c4c94d2155063e3c4818ea11317a42f8865aa10716e498a5081859e54ea77bc67f0d1a3bda83ec6bf16dd41de35f86f10cf20cea839d7e321f6421c1da9104a0e30ecc1d890fe8dc3252439d46d58dc21b54347506b9e3259a2833c5eb0be6196a830c5592169417e082963b2e6941765b9850716f5415e1d983a72215043eb92810f2aad413e1d99120a07b037c7eac18d2a7e520a706c3a70762449216bc707089e0b5c7fc430986123832109c213040d3a5e77191f48e870adc8fa458d8c3616321f4c3eb07d2021c74b4003a2be45ec2ba90c48003592c00087430ed6000ca404e8f86664bea330c4af087e198236cc6d90d9a1a3a73ccbe30e35393e67a8e8e96df1a8ca8a4b3d97ca141c5ec47178d2a1a4c34b8b6e86bf452c2af9088800f001c8df903d06be001c33a85e50e2e39e21afc007237e001c7ea80070cea179438b903d167a393c2b6807b265e39441af83a718a6305cbeb8c38a07b4664003503b8c4a496a816c69f2875409eb9b946891971c0481640458c4a6032003c6a5000e409c81e8045000e232c0cb97292076065cb94837330aa49b281dccf31b0a61542498cb6919740f4022873b119640ecbda503f99ea361a81ec0450e76618281dd42f0739400651e83711439011600390270089392610b8076808b400400381972e52392438397b522b614d42f88044a00339248004f4186ae3d0280dd75505f138a633b867f0dd929c6714855d14e1403e49b86ec8b6709542d94e49800e409c72480070e0e456c13a80a7032e071c0e285350be2011490a97a89ccf094492e4e57832e14d2724d01b073e39242ac90a49c930e9c2af914a988309d40184a718abe45da465d0b1074e454a3edd7550d7e5d7c72b47678f42237a252c4a5074a0e8c83744a5a0f60ebc83840a78e0e494a022c615278e08549a8942d2d4e0792003cc41014e1cec85898610e76011400343c9a16e) (ReplayFast.packedGroup 6 0x47ba2ffc00d0bfd196e006868e8bef15544aa8d6d2f8917d61568633095a4a4c43d88770f6220ac9319649285214842e9873d2db117b62aa8c6d12a917ae90d94248bcb17ac2f986568b474404bf645718ef6087c37382f68adf00a4017845310e515b653b8553150500fe015803e8ad71a5c3498b5688435a8c1e443f3abce1fe21c6c00d0ecd0dbe3038920869319e485542fd885e4b02152cbe32481090e904824284af4824824424f80fe4492096c68d1469049618e812481bf037c09640978c52025a03dc51700f5092e30a8e24847719dc7444231904619a442142119b9647d20d2c49f054905be35f8e58822304449a441438d36270a095c16d0719049612d939e823b00dc733410d8e122c02069c69923ed02e635f8142816b1acc40240998aa24daa04bc37f243d01ee338926a80871a648f3401b883a08c2009c16714410036009801b00ea003433e868914ea4c42009c0130036014c027800d0ee606fc2d18bdb1331004e00983cd012e006c02780530ee636cc4cc401b801a004c1e685f70bca15b42b8801b0302010c04c80fd13d64b3c03d80d328fa0a1413080b50e960434acd8b3101723aa46dc8e0f08ba531a069c00d003602644f5807b008617944a491bf0d160be400983cd0ad63aa47788e6b31960b7c5a18b928133010c069807b8086006c3748ef48087003400d868b037a06fc2d18043013200342f286750dd2524438981a50a85006e33e867500f61bc4751801b0bca3a8c00685f70d1604748fa9593051d04762fb85e507e5034e75483af1d2902668fa823a80f700340bf807b01321b9c06992b71dbe3bc4762811d1c9a072208ec0130d1615ac14281bb15fa39ac4848df081a71b9c00983cd012e17942f6865b1dbe56841a485591dd9026677a807b801a05fc33a81bf0b46010c95b81a51161010e2f2800d0bee533200dc0d30caa5312006c09904221a2c08e82f9050a003400d86e500f6014405c80531db6010c027804d1b4a004c01c810d1bfa1d3c4099225076236ba08ec0990422003400d86e500f6014405c80531db6004c01c8043009e04346fe874f260a54243bc805300a2013c345856b0ada51f417e8de5116a233c469836f13ca3abc5908df680f701ec108842080f7003408e821101321a2c0db81c1024a0be46d582611cfe46cc07b921109fe01ea05cc0b904ae093473a40b99d5e092c743407b813217dc345836d2b6e0264108949d00361cdc1cd80b900f5049608e81c104750476108809928fa3794006801b0dca004c1e685f70bca15b42b892cf023a07140e589e7166239ac3698e81021a380208ec11d04220264a3e92d8823b04ac2a1868b0cea1a2433e85710ade2334bb640b9945a1f1200dc09904221a2c05c82f9050a006c02681248173006c006801f2da60264ae48211003601347468013079a379446188c90922230404b8013079a17d42f2846b0086093a00dc0990cfa19d410886ef001a10d470180b900363bd205cc68b23ea0be40be92c88037026433e867504221bbc70185e50e26003400983cd0bea05bcaac846b003653bc0bb80b9037204720b7c0992b9219d410885e50e2600342b685710ade235c28c817d0a86313c466816e91af026433e867504221bbc00684351f06380a108c00d0dd23bd410880990d16235c8ec82850396026434588d723b20a142d185e50cea0034374871301321a2c46b91d9050a26dc5c48e36936f01d44db48d78132572475f800d0dd61ba42f685e50cae37a404c424f8372093a04cc00d01321ba446b4b898a8659844db4099813239724dbc5710ade150c46681c289ff48540aa95fb29850d2668e80130ad63f0a0b7c16f049f004c72e8e6f1bf238c4758824f06923aaa092c0131cba3bf46ec8dc1083e11748d2400d801a108427f81b7024913fe27f9597001a3a8c34591f52b2604940dc8ebe89ff04940068ea30d1647d4ac98de511923b1450c4125824a0034210d0f91ca105be8d98dc4824b0034092816f03823a8c33a867d0de21954ac18269047604bcadb8e7e82df003446b4125801a235c33a867d001a1bc4751865505521a2c8fa95931bca17dc1b685a702de04ac4db81251c4602745b94125a1ee004c01c80ef2b4e108427f8105024a1ddc982879f1712093c6f34b89b14e1d3a4dbc56b0ada2e245c58b6d171a2e3c34c8e7684230704726400d842239340064211842238ac7284211a1ee0034ad98013007215ac07782110dce38acacb8edf1cd63bc40b682510aea26dcb0f4e2b8382003227fc55f1cd1084600681c11de902661d98e9a801b004c1e690f70422025cacb8e2b001a004c2b589b90132040427f8ede9c5738ac108d5ab0422004c1e685f50ad617942b8856f037211ac4dc88cd11610846ad58210a44b57a40094211842217dc345836d03860a148ec812b2f69445e14281c2842356ac88b85f50d1217dc345836d0a7255e410887332532150a88bd5870bda17dc345836d2af24dbc1084999802615ac4a0897907aa2662444c1e1111143e61d88ea89c9b56cc75f4de984ce48aa27fd2d51be108461088de882df05bc27f8e4ca1ef107c0094de980f60e6c5168de8801b004c76f8df1001a36e275bc41f0019388e00983cd249937a60098eb71bd2568c71150d984ca59e271ec26505f105be0b7816d1c79381610a827f200d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e7465240458c3e062404a89410a9a1abc0c389f7248621e4401887b0f621894322939d0bbe011452191a107da37d42438a01018641c2022c62512824e7422084430bbe0114257854d0d5e490c43c880306b64a6c02591a109d224ec49e8ad5176e041c1568e7104520062025c62512824e7421c804b0cea4a6c312939d0bba01140c28acb0d5e490c43c87bb0be662ac1b682b707ea18fc0f78ad5176e2d3c4428c8e83df18949ce85d315960114257854d0d5e490c43f87d110f21eec43d882b0f62141c64e90a903de127411543f5969a382463a422b91762a945948b590b5a5b620c4c0952dde25042a686af030e27dc921887910061eec3228c8923420fb46f88a47253606545dd94dd15b2062411585f30c7e62ac654888516a508ae4a189168313178c2f48484830f02544fb89412cfa0d6c4a99013195632d435785530e3e21dc9318879100612bc2918acb0a42324422191bb250e46840f781070832062c25187e10f1d025604a864909ce5fa4b3e89f712821abc65585530e3e21dc9318879100612bc4a789510a462b2c2908c91196a06240c385df088246ec8d081ef03da106428a84a315be1fcc15587d30e8239c411583f489cf025432489f712821abc921887b0f6222fc2d384e72fd21dec6448c8d159616a463a8c8f215a088c04b8ad489cf19244fb894109ce5fa465285f515b5139e4a084ab0b4e1abc4fb924310ee498c43c880310f61ec432482d90a9a141c8d084e72fd21dec8dd8ad703da329c56e8947108a11045588096917f25044fb80950c9260dcbf488be95af21e4401854d0d5e4a1c25587fb10ee1bf42b2869910a60b0481348bf8e321abc921887b1056189445f96d90ba6180c9ce8ca719123294468877b2376141c1cd86e70dca383245fc6af248621dc9318adb15aa2b648dd88450ba60ecc490464993ee250435783712cfa2d6c921887b10ee20ac931869f0c922bbc5a98b55108a174cb6c8aa48c930dc44a089f72cfa2d6c34f86af248621dc9318879100621ec3d88625117622fc5778b4f16a62ddc5aa8845088246ec0f691a10bbe192455282a1156309342c881a4812b27dc4a08abd0c6623f43578ab1166e59f46048c0f182a12ac283854d18260ab443d887910ee21f43d8882b1006498c3a49287244652fc29f8561181a07bc0f68419109a148404a81070bbe174c0c582a12db21e2cadc4ab1981e1a7c357854d315e21e443b880324c64f642a688fd12021abc37e853f18123034255869d250e50a42eb8521012a041c15e90ae948b06147b749f78e320e141c3909f14024a6c5584941948a326464d8ca3128227dcb528c0a92832d444a08377194125065a88c99148a25046058c77194627de4fb8e6692832504809929b192e2ee456b8c770706328c4ee8c86993b12b42a49198993731dc650837716a21c2c7379781148931de3998e6a93ef0d6c7378ad713ee59f464f49f793ee328c3998033285e0dc45a849f799320ab435f837f04e20dc45a882c5069e5fa49be8c97193628cc2b286030ba221ec4fb8c9d1e2618fc63b4e6f98160dcc6504e6b9932083c92f8c9e9cd31cccc1b4e679772321c1c5837319421a7c7338b5113ba39a2733c37319421a7c7338e6995de325a733d2ab0d32326c3bd90ff15ae169c9ad8c9c9cbb15146574527858a50bc3ad93130a4d396610a8da89be3470c24b849518f12b961648df095772b9455d411d82be0472728c64f0bfd369e7c1861504ee5a7414982651b4d2aee5168aba988309e4620401181ca11e40084e4dae6e3fda50fc377143d0ce691783389c631a543498d229c57530c713c0b1285938961f880989c4702c419d409d86ee0272707c6150cad381673298970061369635886331b49380e1bb8b5295772aec1be8ad09bfb45348a084c51fd537e612597749bef06148db4df1842a0be26f4c5a72a15379e13685f30bfa49fcb2445f5959618942a9939d0bbe17d26f2c4fb03be121a2d6c2ad045a16b418b93fd053d37661b98c509b970dcc62a4dc58d4216dc30d93a88b331a542cc4dc185a65dd26dcc373175d20ce1b988329b670d1412683129b5f0dcc6174a3b86e628ea6d6d1c7103221f4a124da98d7a3a2c3b947b38c4a1eca6d2c38f305d35b625797be99a323847a14c6d8c0e182c6914bdb99fe0ab4578401d8aaa297a006c00d00392e260068e0489df00342774175801a05d25b7c00d21650b5e00682d68dab003436a4b43801a58022c2c00d0b092cc6006907c8db3003436c4289801a0a22053c00d014d2c860068ff8960300345b74a35801a555a087c00d021d2886006902c93cf003477d49e5801a580a4e1c00d19a126de00694e8850700341414159801a05620a9c00d02a5094e0068252933300349a548a9801a22a24a5c00d23a9245e006894a8ccb003433248b7801a22da484c00d122d235e006982a8f4300343d048cf801a389a02dc00d00b52326006915c91870034b8e48c1801a3c3245ac00d30ed036600680d8814b003405248b1801a401a411c00d248d201600696508f8b00349a84779801a596a3b9c00d1b59026e006809a8233003408c42f3801a0bca192c00d06490bd600682f48ecf0034b1244f7801a13da39ec00d29cd1b4e006945e8d1f00346d4468b801a50ea344c00d28d519f600692008ceb00348f54669801a) (ReplayFast.packedGroup 6 0x4354024826b22460914334911b00ce108c20e9113222a0efc1358263010e1b8cb1a4067848a440c135912300fe021c0418e4521aa012413190bb006e040483c8f4301ce19a488d835d00ce1d3c409911f02ce411c0ed81b7202a0cac7f04067a0f2019c0af816d02ca405488d8fe111360c8c0ef810b2242411c0aa81291f26135488a8dc702ce11f499483f68cd305b4214855b2c3d0d760808327a0ae41e214ec4db2241059eae68f428203010480a8263217601fc04380831c8a435408088f91fc104060dd8cd681971544b0240558082405408381030ec6411a020c0410cd2411a020c9d300820754748805513363f8474f8c691152440c0b380dd1f26520c3b58775129501564bf8f928083274c7c9899b1fc205cc885804100aa07348239121020a02441ae818b0f1a1e3c3ba876d1b9e440c23d80912906032c02f829d2e6a435416c960880ab274c7c98041221605cc976815103ee411c08080dd2242024423d94830ed21e2c02a40418606442c4cd8fe1140207340a79047224257e4082809106ba0e8c4fb818b220601843c6878f064e1e9c3b690d500820a7494297a70a962b0a500d10b13363f840b981f701ba03e47a1808d0cd2411c08289f786ba0e8c0c591030f1e0c9c3b695d921a9266e0de911e930713b417a494b9d3e5cd46e782e52206252c85d44eba08e3d0c4c187752e6a373c16c82e52206297485d826329ba13aa4c1c75f2b9526060ef905692ff11ec890497d82ca3c9a4adc1b70382334482349358372411a478c0eb2b951d8e0d78fe08cd306cc88f417182e21e42275c2d920850c7e74f816d02d6057c0b2911b220640547f0940d02165acc194831f1b3e13b432d446d8372447a1efc6171136415a188c6150019080607588f083fb24d47b5413f87be009c13b94dd032a251c310895b0cd20304763882312fa558494b813f1e2a072c2a0843906f606140fe87df12a6080450b83771505080629288190b9e287c55041fd8726054494590b70e6e491209fc3df04ee53740ca862112fa20c410b9297018204fc0e5846d010a4ada09fc3df29ba065413b883103fa3b1c4ad882312fa085c1008541027e0c42230c2e12e6d0c464a9831104ee20c494b826112fd04fe060862107be53740ca8027252e599c0d9876304ee251c4ad866908c21504763882312fa20c40fe8201005e254c09f88230f121c2437581830dae1b8c2d093850cb61cac25f84eb0fbe23947e68a5a827f1ba41eb813f0726497c1e4413fa52e03046ff8459128e1c2439d87df0caa28d4bba9161097e0c0c26a813f016638b478b8f5509423d6a09fc75f10261e0409f900d2b7240ca4bfc16f2ee90c461c9831114da0ddc50a431192fe28ac52f8a1d15062a4c1a182b90a8e159480c90db0622464a4bfd25f06ee285c50d8ee5142525f6a6e82771062085c06081b71d4a11a24adc5f107be53740ca929704ee20c410b802f04c203049dd940f0a8206cc75096db056a193c3c48953af462a321efc3df128f0b540cc938687bf030413b94971daa48f4418929704c218844a393870d020b341ef864f1ed1251e0608277292e3b5491e8199033a476c01843df9daa42dc15a813301fa55640e183df15a524f61bd8a4492771ac4c23491780ea599245fc6b50b2922ee4ad8993136a24b44ea47dd85f63fbc2628faa8e2705fc9c2406b89da13ac25b84b9096a1a1428b86bd0a321f0c26a8473090a17a42fe84450e262f7c2a1911f22e2459481883371f9203c4b0680390fba1f8c40988bb048a01ac0ae81611fea44ec1aa96d29177146428b87512bd23d7a031c06303e1217e96085328fe70d748ef45958c5e08b42ca47e19f1a0c2c7b64741a64a2792324c47b176517d60279334871b5d541c6938a8bbb50bc3ad90d9285916b621e864709d309b49ac4273ac2a3bbc28b84fa83df07bc61882291a425dfc532422983de30c44c182291a1e404c1394229845209ce68f85ad2d0908a60f78c3114ca16b45b684e915ee18cc4bf897d13024a6c5e986b1071e1c8c43d887910ee1eec93197cf191610f441c93550a4a08a433584b10966266c13980188b5b29940f796a5186113a62748d0f0aa615546828ccf14ca07bc618929b17a6065457b871d10f21eeca6e97db1a362214b518b6c89d329940f78c31130606aa273d387234646aa1c5c6e130bd07be1c58bd3088234840f78d1d06e22db44bf96bf10f61ec44158af7012e5b641b98223045a169c68f8d1b2cae42b4853444186e22db47349682871707bc68e837116da0b14532838b0b4e11041cb834f2ebe48ec01944418716169c1b88b6d03de34744bf8d210eb61cec2208d190aca16a468d8af704e2595cbf48c8b1a1e544c682814d214d11061c585a706e21dec5b6438b94ca0dc45b682c5069e0e2c1cb978f0a4e1cccb41438b9a420dc45b6834f03de34741c582ad15ed0fd6a5f861f2c2d0e2e1b88b6d058a0be410481ef1a3a0e044bf86831242212c33187d90af24df468c422b8eb65114a1785c929f907be1b9837116da20dc68f41898d7a230a0c3c1e51f3e078204ac4b5231a467a025c38b0582159434c885510f2490a022c045012a012cbea8bbc809701144a086af030e27dc921887724c6189404a827710be012cb5296a3030a329464592a32851012e35786fd191612ac5aa8bad0bba)) (q (ReplayFast.packedGroup 6 0x3e1c14283b3001502460488f6700ca5422048c0511f1a013c47c8f6c80cb01447c6804f1eda02447b3806501c203b4005828511f23e1a032c2d9009e3db40488f6713b21ddc3b09305006a057c0298fa700a23e34011805d00ca3edc0798f8701961d3ca5980511f1a0924005828504023c12065c0531f4e008c20b80ca81e70b640278f6d01223d9c4ec87770f3e0144a388f8c81230b640278f6d02be018c7cb80531f4e01447c6802300ea0bc47c380ef01223c14a388e010f3a105c3af8fa3295602ca048c1c11f61018e028804f1eda1f8404880f3020a018c7b34105820a042e0de8fb0820b0ec47c24101875e002a079c0f305c23d9a079c2d92a11032ea598fa28123014c7d3804f1eda137c7da4069856a002a031d4630279015626286eb1f59010617289d8807301249c0400ba24200e488d800b20f2010480a911f03660c248234039a23e002c83c81bf1e8606cc82381bd1fc200e48818dcf0eee1d844784039801641e488f81bf0366010480a8055037a3f840ae86eb23a6578406e865f09d61504c44966d1be9002e06580631e86039c01c904700aa0c7c88f81b71fc203cc80a800b224215740f881a10a7e1e4c51b8a8d260a0dd44ec400b8196447c07990150016446c01c9047036e3f840c180631e86039c02a831f224215740f881711f8e145c545803325a1018e88f89350073032c0799015020e011c005911b030602440778055063e1bac8918129007238dc26a813b0f06226485d82630ea23e4ca47912080730244065800b22361bac8918063223e0154218911303823f8426484c300d2002c88d8431222600e4216911501e640540838047068203bc02a831f1d3a3a6419582472c5a11e41d384e10ed646a43e982c32b8a1ee2079c00b2236015474f80f28123002c88d80551d3e3d0c080817d00ce405408291030216024428d410b8016446c20a843519b6448a082ce9f00aa002c88d810100ce40540838f43063e04140438415086a3c2c89181392c56094412683032176544486a41058016446c0488e36820306140f581c281e705dc36b86e30e8222d427687a08123041c02a831f09aa3c8a034d5cf1f25019e0be96b3281a042c90a91fd09da2c02031d4c903dd002e02a800b09aa448426d90152d66135c88a855b0a0a07ac0318f4301e6411c98d861680c744842ad8055063e002c26a84d7222a03bc0f88793260a136c80a96b31fc2141423690472bda61cc792911e801744842ad800b222a106c077812a801744842ad8055223e0c7c0f5806300ce405400583df208d002e077850500aa29cc18f806300ce405427a809101e63d0c7f081050256381c034987300165852079cfe1020a015418f80e7240a381c22c961530e5024602a8e9f281a06dc8f086891686411c4828a3680cf256c0b540638f0e1df4407879100c6144a02ac0552236109413590790abe019c7a180e70202405489084db0255019e0488055223609ac83c8101202a057c079877d0f22019a079c101202a09ac83c88511bda059c7f040918202405402a829d2235019e077962e80ab09ac83c94c904d641e4080901502be03bc02a8fe100ce040480a80551fc209ac83c80ef01223e4c07981dd22160eac88181832242057c26f911503e210b40b840f3a242040480a80551fc209ac83c80ef208e55cc749866f2c16445426a842d1c6e0d0c8814055a24202447c9826b20f2015482381dd20ad01560be826b20f2040480a815f00aa3d0c470920509aa11744f1911280ab040480a80911f2609ac83c805501e61d443a58431222a444c26f95fd091a37b2080c26b20f202444c08f92812309ac83c8091208e05b40ed901502be448488f81b902023d0a0b6c26b064d05ae4288fe0812309ac1df835d07ee09ac83c8e9f021602440b6816b2236440c157898327590246048826b20f2277c89043f784d641e47f0897d22410efe0c2928086bb37dc135c26b22410cae195842d22290cae0488431222658b41dd873e84d7010480a805504d6446c0c0832b1f26013407a874b0112445421884df222657f43f18787077d0cae135911b0082405402a832b09be4454029842d23150cae061832b04d6446c1ae8431085a385a1aec05523160cac0209015208e014c88a835d0f060efe428881086bb1db4b16432b8ec6073c7c9847b153609ac88d81810082405402a815d02064e5c88a8053085a1d2c4048f432c0a1dac3c0813b09aa39ca135c32b208e06bc135432b8082405426d8107100e1dfc409878b06563d0c1ae81d7160a3e4a184c4db0ab223ea135c041202a01b47f0405584d6010402a4067a60e4c5a02ad01500aa411c033834103a206bc75684611fc1040604689de819707ac30b400b88b211940e0911330e63f84077910d001501560338055020241e202ac0670082015480a80cb1f26075c88583090efe4c143c5835d1e8606ec6e78fe086bb442c0209015011e1fca065c06706563d0c8908041202a447c0de8fe1012205846e782e10ee2518482f8ec301950cae0df911e820307ac080426b80ce04061a0861680cf440c080907900ce09ac0948263217601fc04380831c8a435488f8245065605940e08fe0865703bc01b80490e9e1e6c0e094eb1fc1059e0da90468253109c8914067a242440c08090791e86039c13190bb006e01fc04380831c8a) (q (ReplayFast.packedGroup 6 0x36ac18b85a70b822e6ca85847124e6305c202862118821b4a18bc6b9287200cc37942af97620d0c567837b055e0c5c2228497182d0c5e15c85ff26c618846328c170aca1a6c95a927d0a024f0462342af97620ae456782ad04da09d43de85012fb61efc6238c650d6e12bc2b286030d360a76789875884331cbc1bd81dd043209ac1bb829d10da4b8c59d429d855a190438287b1170e379c14dc4450c4217fa135c37715450866914829d238a091c30286b90e5e0dec0ee88c50c820abc10c826b29ee21b4438882b0fa20a6a10cc6a324521ae438286e50dd214ec18b8219005a00940fcc67d03f10c5e3bd90fa843348a437294390a0214ec37482ad0c521a8c35c837b118a1904382981b249621b42d487b11e3e3bfc06181df01a20a7c7fd8ecb24c2086417c42af89aa181437d8473155e2b04562869529ee12b443587fb055e141437286e9099e5b1c08f8743280d0abe5608695113a1a8c1578497157a37ac18b86232496169c2d486f31592457c7a04317913a135423985012d8e10243cb814509f50abe44e82a9055e0b0e24b8abc855f616494c821504f22e5a14ec2470c0a1ae4397837b03ba1904019826b29ee21b4438882b0fa20a6c561860529ee21ac3fd86952e920f343208705053a0aa49f28ac926f22af42228b6f30b10a7643587fb28d2047c2558507118a2abc35b8641092e2af46f59799158a15146ce9119056e19cc15a429b8d460ab4b2785a70f4a1bcc1a08357076e07ac4b08a71298a0ad44418deb2ada150a135cac10c520ab41358497181109ae48586a31bd609ac2d386f31e820ee48af85010b5230ca135c90b24963b3487d424783ba2314320824704d661ec5d4837b158e07bc34a829d006630fc35b82ad0c5261ec1bd891512321ae430286a33036492c436886b10e2169c3d892b30f761f443798341084e0edc077877b18ae5a442d785012c3e3c4ca25829b062d0a760f78695055a18a448d86410e0a606c925886d0b4e1ec4a1c85010b52379c7748c5684d7077462e424783ba31740ee8377168108062cb854518a1077632088a482db4864530412b9b7e04e4bcc81970b8e04ac0b68d55092e2502095cdbf0256305a0edccff118a30020b6c701032e05b46df97990272076c4558afb15e22b842b78507118a5c1455c8b1905821adcb8f41dbaf3207741008dbf02725e644628c6103b612ec2b2970517f907766df8139032e05b4bcc8303040231840ed84bb0aca0774b828d2483bb159435b82c10e02141c0ee84972e0a32f2100ccff092e320a0edc1972f321904630867f0976076c5e284971801076e0b681db1a5e125c64941db8d6e0b04380850703ba0ab40ed41dd998e5c7cb828d8e83b70b041bf82710e02125cb829701197a1a644f887591e26330a0b6c4a90956526c66a416b8d3a48da09cc1132f69049e1b08840801b1854383800d05ad044e085811322da04e40b6812702d505c6227819710e505b61b88e4682d70dc45ce416795c2125c5914139821604e40644141a9761b62093c371024d04e6248811306e204e2089ca5d021624c40cb97b50226526cb3f856f097a305c62080a70257125c637411382165ed48b68ffe82170ddc1b997b50256042c2488b3882170dcc1bb811302162974bcc8b8682270dcc1bb88b9022504f6bb098d482775d845d04139825645b45ae412ba2da478a094d1e316b9049e08988dd06e622e2089c7070c2a003416b819714b9042e4198b9c820b183c7b440f3a0fe4232076c0f903ed032e40b887b10b902466e294ba80cb0244032967d15150196048806527062a3a032c0cb01221a7c0328a3707021894920887b0c3e2bbc0f793cb287a29ec5248dad1e4216b41b88a8714321af4070d3e50ef610cc372951e819702440708a8f0d5a2a240518a8b0d6228943578a7301961a7c57781ef279629ec5248dad029a5eca070d3830121032e502806506fe28da048ca8d0b760196048938300ca497c545409183de222c54780e11516032c809869f14f64f2c524903b14e6139c048881910fa5afc5128a0509265f6452c814d140d03862738a8f034229ec0ce81852cfa2a340f7888b29f248745398a4906ee286413b8e5910610196546864501c20ddc0328a1881c30ddc9e48a188197191438c873b01962894546860503de1a54c0d886d10562814b6c85a70eb6254a065ca8f151a16640f74091830a068487a8a7a80cb09dc545837b151a222c35197592e8e27240c2819d03de29ec90e8a49252e3c244188e59140a29cc4268a8f0e4e1ae431e8033298a4d4c3764001808e0394000406382264fa202ac581139e1612010c0651f0a00840df8fb0804301947c2810b00c63e5c0298fa700a23e340278f6d00e200847b388f91f0e015404893192cd647047db8591130e5c64469837713c10246011807507ce3d9c0278f6d00a23e3447c8f8700c63e5c17586a880ab015416c809080ab013c7b680511f1a23e47c38055263102460278f6d1e0a27643bb8761040101567d1804f1eda057408180631f2e014c7d3857300aa0f6c093406580a63e9c0278f6d02be01940488f87263215cc0658f0501c254247b380ed1f460eec079845d07b103ce0298fa71f46105c0278f6d00c63e5ca67805580aa0502076c0531f4e01447c6805d0b023edc126841d231e116448b40cb8122) (ReplayFast.packedGroup 6 0x11e47d9425f809a014c243825f0e6625da12fc733138e12544fa424f93465dec4d84247adae2674bbd89ae80df0134029848700de259439c896f0d3e01340298487279625d2037c73900a60144011804d009e01d434f806f048e598435e85f514ea1b9437484a90d1a4f2c19d83e305f64dcc4dc824f11d625a44bd424f849e250c1ea89aa849f12444b488e6848f0134029807100ea146c7d58247092a01ca123c1ef132e2bbc35785ed135101ce4d18507131d01be2a785570aaa265cb3089a880d319140378073055a01a2120cf19123a122a100cfa5123d07e60e39827039501ae363863f2e9a50e421a927304be01acc1881770112053436f84852d6a17e445a406ba87218fc372867700d6121a0eec6530bfd076e322812a82db497c095cc350255059eb8393e482570774462800302da36e40b6800303ba3ea40ee8003025619048e2816d1bb2059c9e6886b095a1a4c99d86c3118a1c141b9892918b6382c60a84451bd605142809407056e4fe418f86a30cb5059e0b681dd0256471499d8003118a059c32092450d860dcc61b8c63182a1a54256858b27321404435945d01c22d1a0b3c16d000607740b383731599059e3208deb088a05b40ee812b238a4cecb07837b0d86000c4628705028a240c1ae8e3118c6348c6c582c104e212b40b3416d83ba19040959245238a4cecb07837b0d86000c46284730e0a2c8c63789ef03b634bc6b98271058212b40b68d8f0b1636542b386b5045a62ec5ce835d01c105b66c28d2f1ae612b41bd85730d3205b422296dd0a86331c1ea81f90ab2458a0fcd71f05221ad42d3983882db2c8c0b38d95028a1024067848e82cf18bc35a822d2bee501c1f687af2f7504ae00181dd118a19042398705120604ac36083b90b16059c63781db1aaa34bc6c28d8f0e020b0435b84ab0a0e5c7c66384451bd60dc41dd829b03f22e720b3c8c50256162c00181dd06e62ebc6228c3718b6318c35b82010a0e51cc9eb886b182a200c222922307da28e2095c72f06f6000c0ee88c508e6059c5918c6f03b635546ca8d2f1b0a1c046a78567045a12ac283922931762e743ca812b1ae6151487586e91ce6416c0b641678e5e0dec00181dd118a0dcc37d8baf159a31142808c3718b6353c1008507095608b434a8edd168e1ae491481670dd239cc82d824102db0ad486d83af21a1059e351822d21d6091c9ab93f3056e0be2001c16706e6000a0b3c00302ce00cc14e820f0e5e0dec392824f0d420c9c0b683bf06e2240c462832b0b163b345cc432b853a000c0b38033041e1cbc1bd8725049e1a84193816d077e23142c5832a877f0ab410c975d07110cae24b8cc282db059c14e8327055a093c3508033118a1904239870517ca04ac5f78545092e2f14222858b167a44640b688d727c50c9e14e816716062314127820f0d42240c019864108e604ac585854515f6162c283917706a6150c0b68deb22be5ce415a918b0dce160a14ecb13049e000c462837f17ee0dc42c58b8f1b025c3c10c424f82ce000c38088c50c821ae4c3d837b049e2fdc5898d7b1a8e0efc22082c104e20ab42b286030d6e12ac34c829c849f059c00187010c8211cc382812b07be0b041278b0315f62c6435b94890a0e1a642b2971f0eae2b843fc84452e92030431083cd081e17fa127c4730256059c0198641055a093c6a58d691a4a141c2a2917722320f6c2a1424f87be0cac351800304e20b04239812b0c821ae4481816700661c044628705062e093c1f38d51092e0ee44a08deb1e821bcc19390b70f2d0f9e18b86b729120f9a127c3df062e190435c8903118a1c146958497049e324a1f3c6030aca0ab4320987b06f61ae428386992e3e214c3ac87ad1e26592466180c329b10f7e239812b02ce00cc462864117ca5bc459e8bef0a8a125c88c8bc507b742dc2228deb018218845308fb908d50cae00182710c821ae448188c50e0a0dc45c989f1092e2e645ae824f9bd60c9c0efc24f0569059e19586410d86000c46287051206059c2228deb028a077c2018621063e17fc13c83d906e22ab45cc8b33062e2e4a1ecc6a31d96196a1ddc62104ea17fa11ac62101825e5a0efc64102ce1114481960f0d861c148d881df063e140a0a2d7db24e610241dc82350fee051498e41678c824914195960f06f6000c46283bb02ce50e43728de487770cacb07837b0006231420481678776059c1dfcbf71626360418b8d7a82cf059c1388497178a32f441a8cc287770ab41df43ab86e25182195c9030e0a190446286c3248a471419583ab00060d742a180e107760dc45cc43bb86ba0cac1a9824107760efe0b38b1287770ab41168389219e0ec415a80fd20d10eae46286410d861c1447b8bf706ba125c5e2435d888a37ac9b1835304f209d49088b96865710249d7432781820ee494c828d04ea558c0fcd3611e8207e218fc6210bfe09e477542af85925aac10a82f90f2a1b9ca1c4247add25d7425341f98d4609e40fc8c4084331ad41568eb30b2a48d42ea90dc80071ae4123872f03ba231432084730e0a08645d88931159e0ab4095933b18a60abc5a480030a020c5c632877b27ca3b342e287c0862f5a443fa8cc0800730e491486410f7e319418b86e90dce50e48569787188e4d5c6ed85450a0e000a18bc6410f7e31941dc8c390d462b3c31489310e0a)))) (q (q (ReplayFast.packedGroup 6 0x5afc64786af176e25040f7814d0a9e31d2360c1ef0702324434f8aef081228cc43d882b0d560dc45a7877b191a5a54b6c8ad48d57169c3608c8f0d8e32442d486ab19191b1e1b9967d19251b063608c910d4b028c35246c18d4a1b0464686030aca169c3638ad48d531aa402246c78d3e01145779439081231d423a80ca8d83169c355c3710ef62d3a354d43918e91a961b98c928d130dc45a74673a536290a334c3ed2c2a44142c94409881219a43528d148cdf3844398440987b230bc204866f06e20dcc8958d1488130f64617967d081119be33781ef1a261cec2a08497191119be9c18d150cd336bc1ecc66907b2298a334d29b14c510261b98d1487b309dc3848bd12efe62ac0ca813f128e345c5b58af5191253741bb8d150c3e07bc1ec88790f762214688829d092233321eccaf525361c745e8406b881201aa0a9c17702a5007e00f83d8863f007c18f400d803e00320b8c01f02e104fe00f813e812b007c04a4623803e3102307c01f1c09180600f8da88beb007c6d345d5803e39622e3c01f1bf1170600f90388adf007c2b745bb803e3a5a1ffc01f07fd168e00f85a28b33007c7254597803e2e222cac01f0f2d162e00f92108ab7007c7fd41ab803e06aa29dc01f1c910b5e00f82d68a13007c80744f5803e3d02003c01f000d13ae00f8f82825b007c09644e1803e275a108c01f0421135e00f8e3a821b007c086424b803e092a264c01f1011130e00f89ea80f3007c03c44a3803e3b3a246c01f126d120e00f918c88fb007c8c54479803e2322238c01f22b511b600f901e88c3007c4584441803e400a219c01f1ff9108e00f8ae6883b007c7d0441b803e3cfa20bc01f1e110fde00f8f0687cf007c77443e3803e3b9a1efc01f1dc50f6e00f8ed28777007c766435d803e3b2a195c01f1d910a5e00f8296860b007c46642fb803e3af214ec01f1d750a6e00f8b9684bf007c745424f803e3a0a123c01f1cf908a600f8e7a83db007c7364089803e213a03ac01f1cc901ce00f8e6080e3007c439406f803e47e2018c01f006101a600f808880af15742af914c80a7046425f40518a1207b42b0404f86fe0df4559404d8c660a841d783128047413c85a40218c82208a00fc01f0042008c034807100ad008e037890312dd0086028807100424a3c0268053090e25dc1c3889e804301c40288645003e014c011804d00ea00848a48419009e3fb4114845900e60f8c8a1404f80a2007c0299149009e408420c804d004203944e591548453039425187ef0fe23b0c40994832c6e41540da8f5080e711748a981c11ea1015e481889e80a3007c029804d00a2121c472925f12ee25942a4854d05f5014692f805700a225dc038c01f00df013402988e480af007c028804d00a6612c227903d0b4e170cc419229117501461bd801f00a60144026888d090e23948ba90f300ae25ac2c8887b10ee3f3440587450b86259c03793cd12e501be9ae893924de257202bd2a9252225aa00fc04d00a6121c0388887009a014c243807100de25cc02b822900e6007c0268395032a516483142299c4201ce1b9890680e3015c0378053009e08a412f829b00e2152c123856700e613ec4ca89a52f3236fc4bc8c9b121e1a54306936510ca601c450407384be152c14d925f00e6093a038c057045201bc12f829d092a01c2039c0332ef6388419589b280e301c4029804d00ea26c4bbd851b00e63eaa14ec73700ad0a6e24a8737111d097e4d480652dae26f42b389c52f3236fc0f7894512361a54306936510ca601c451422980ae01bc11485470aa2271403289971c420dcc48d422980ae01bc029804d0452097c7d5849524be27bc372898f0d2a37cc6fd8f3d0c0242e44e6425f80de015c12f822900a6013c28284fb092a1cdc4d1425f8452125411484af09aa5b5cc32881510061cdc4ed83f10d6601cc2714229938a497c0f784831381015e037825f0536015c14e8305206e53e411443058aa2271c26a807100a6013403a851b2016264a14ec06f0536015c12f829d138e269c2a385f50a0a264c34a8dfb1e7a12544ea83cd12650a76037829b00ae097c14e80533182268c4bc888d27621ab44ce429d853601bc12f80570aaa014c028804f0bea499437286bd0dd259cc53a84a90d1a46b419d86b10d5a23ba02bc25f132227ec4e2829d2efa62644d286bd10321ac453a85cf00ae23da14ecacb13f50a6e037829b1366097c029804d132227141dd820085370a6c03781ef04be014c026820112f614f4248893e853701bc12f807100a6013403a869506ba08041dd89b50a9e0a6c4ca851b20150a6e0298051009e17d435e86e50dd229d4b39829b09521a344d788d51eca0a7447690e7060a44c21ddc02300ea14f41f196610776153c2a589a6877701d4038851b00a601340278fab0fba141c0de81b711110d76037825f138e26a4b308997249e21dc3a29399128a5e6429e889686570dcc489425f809a014c243825f12c90c9e9bd84e684bf0134029848712e625dc12f895d009a013c193895f29f2374c4b181eb30ae221a193c053111a59844b58f0312c5097e4b9897712de257434a825f114e152417dc95f2cc2258a12fc6250d2a4b8c4538865115e257c8ca86ab0d624a4c53a88e900af0dec02b406f80de1ce412f429d80a201342c884791f150a6e029804d22e6) (q (ReplayFast.packedGroup 6 0x1482070c61f0d3e4f2c03586250a921554287806518421af450581450a021ab40708c5706a60c6495986692d6a162c14d95251fc6354a18cc71910f65e9c92040e18ba22b1a035c61f00d60c64b3e8d1d27061a7c8e58d870a7e4f2c37e8d5f196a12b4070929b2d4a2c4489a977517ea2e3415b83431b4a25a434e96e912da33c40a28d7e81c3357c65a843d1b0e347462d8fd306e22e34194896d0aaa1af40708cf11af2051430594f524ea4674274887a86535f5c8e386ad0d5e20646bf8d4510fa5f140a28cf0863301ac032431584be024a16dc173256d096612c8334857747c4bd542ab84ea0b3cba1828e84df0b1435196b313ca0ca48fa416b9eaa3d6c78884a11e2d02e6839855f094901aeb3e806a815f0d2c10d80c481271b2c5804091832a09dc086406ba706024430f87030716150403580b9015e028c698816b0b9e28cc40c887930661eec2548d090cd6024c63686bd14d209bc61b837116e243fc162877b29ea2f5c2d3935b15f109be698929b2d4a2be46e28bd716e22214a7a416b86f60e0495f8c36812710f469886ff3066149425884b30126124466940938126051469440939a6226344c492a90c5621ec2f08af9012609c41378018815f02e4035838b0a82024429f861f095a02bc34c816b05765df48e394290a424e6c4a8894f19920b6c0c285df087217642e78a330e921ffc43d887915be1ec418a84cb099e15841e9816501de4f0428a94f50556089415043159416332434c85050d7a051414d94f529ba1ab47b28c1511960b045ad8bc3042a50b215dc16b015e02e4035838b0a82024440c82bb19920b6c2e742bb90361f4440b87e90c3e10f4496939107aa182c62c93590b4e1414a27820904ee09e413a80ab0abe1a7c35e828d0de60a6c15483411da20eda0b5c0af017201ac1c585410c3e19cc21e91c72722316440b8507006e4d646ab89a104da1672057c0b900d60e2c2a0816b09aa02bc93c867282d702441c58541017205ac25686ff00d61c0c15d8cc91aae471c35e8815062a31c41f980b90d7a02441c5854102d6371418c94f487e750acc6343198ace02441c5854101721bfc256816b0d7a01ac66491c7102a0c5463891cb18060b0435a8e0901c22e7a18ad29b2d4a5dd46018dc5173e0adca7a869d280d0aee048838b0a8202e40b591cb0a7e187c15d89410d7a0b6c2e78a33103221e49cd87bb01c2051456f8b5b29ea0dc44428c1525362f0a16dc37b07024afc60a42bb956e0dec1c08387257e2b320b5cd9119762adc1bd8381257e318a057c0b900d60e2c2a084d50ce6471c40c887d015e3644c458b16815f472c8e3881910fa141c30f8319015e2e7cc458aaa815f471c40a85070dfe1a749bf9469079a047c79980af29ea1b9437382db02d502e603580910a7e10246ba86fd062a02e46b391c1057634ec28384ab0d5e1c7c43c87fb06322e0c34e83712e9231441e6929b1e662c245f68edd29e90c662b893e5023e295205cc0910a7e35d418a838b0a8232ac204806b0922339c05c8d3b0d5e0fcc9bc431586f60e0495f8c508577024429f838b0a8237c405cc53f1aea02e4204406b8716024429f868900d6614c2a4854f19ce02e635e8a0b0a8214fc30f91cb028a53d415d887b10f2202c95987bb01722fb418a827704ea3144584825f05820c6205cd29b029e314405c8f78862b1ab45058cab17da0e1423c86a90412515c6b380e1042e19a45c1825f2e220c52354ca0b052a0a3c05e81c10d522e0c4428b088d535aac3d5858d8b160a6a23ccbed044647448f68839052a2e0c0e0823e828b49cca1c814d028a4d5c80b80bd05290aee35697d9161101ae048853f0d120e2c2a0861f0e0635d46988cc90dfe10f42a384ad1a021a7c8e5855914161af46648d3100d6053c39e8c0305761a9c6e280e129ea2e7c35a869d1dba2c9215dcdbb0b1a00c2035ca0b0d7a332469882731b76163414d855b04be1b94374806b128e36ac23c80af29ea0aec6018f751b21163613a858d1b221a641ea93592f051a264b68d750a8a355a339c045199114fe29f838b8c3e0e2a048c09111022a02048c09114d61a7c9c193cb149e2a7c7958ab6812329ac30f870304ee4e0c34f8971279619cc0c281b9207e0a541308a4f21ea206443e8a9f0d3e4f2c9c18549156e4aa41bd8a972d324f549e486bb012119ce34f93cb270609dc53596a323560db41bd82cd145219cc66489dd16b519ce55b8a9e8b6f19f409940a38e62325456a83870146189436386fb19261cc464a8ad501460ab4322887b105616dc64696950ba21a0c64785a703de125435445b790f21eec2db8c0913922d3c56a8731192a19cc5db8885191e192e35d8dc48b6f1cc464a8ad5070e028c15686fb1926189432286ab0da6192cb4a86c1191a16dc6478219176e234434446fb8e7e1bea3a0c54323051cfe52183732d4a3022398c7312706324a398ca4306e65dfc6044725832e0252352c19710c1028e051925f1921028e0518ad5192a1a94392472f8b9217d2392cc8f0c5e1ab41c38c93248221dc3a28725169e0dcc60489c9279a3232392c37719251a96b3e8c9081473244051925f1929028e3528c090ce607bc0518c93111a1a946048bb7070a58543cc8c8d0c121a4c49d84092e8e1bee1bb8b4e8da718941c08847232a1b1e93a9241284a) (ReplayFast.packedGroup 6 0x356c5f486990afa4b5cc47424783de0bfc1ea82471ab50bfe0228cb8848f0f5421e82179afa18746a041e7814601142838ca282d70374052821f04124e0cbf4965700d633643228e4f1ca6011424b849303de316467240a581ba187ca1886e90ae2476416482c50d1a1a0415b930f068202949c18abb01c2484c06e97e92cae1a8c035864502d6125c05181e71c9e485c60c8ae324e60efc66241e7892a125c0f38c071822091c55e41e7892e19140f38df117762b6493983bf1951079e24a849703ce1a647298a4b14160a6a0f3c4ad0a924aac7b28bb52a5a2f020b5d3831576187c06e97e92cae1a8c03581ef03ce1bf40b58adb194a32c45de8c0f0aca180c34c82710a3d079e3228e4f24e6085a0b5c4930936079c0b58a8518ae091e93985d10a01079e37e8b0f156a2c1c2b286990b5a1ac4938416b89aa19140b58bc924e648fa0b5c2ad0c4a5afc8e687c710fe582caef40a5a706037498791d9058a0384b5383570c3e1a04bf486a300d61914381816b298a48ac04488830076070c0f380a482d703748ec82c505fe4e0c98782c901c2484c30f94310dce1ba42b8868d0d025fa4b2b86a300d6598c146828f2982168405580bd0c4613d40b584970c0e2aec10b8625048e0a941fc887b07961fa41e6944f18962fa458383bf1ab9085e3228c5f242e2c541df8d8282d72aec3228045198a2b8c90b83bf1831038606e821b01c20d5417b40e180fe0374b2b861f067a01ac3228087043602bc04193830d4607040de812f052a224c1468cd70c4609a417c950f2d4e1dec379868d07d6146c1e58dbb137e5edc6fa40dda706187c4a480dd016e0cd4070813f128e5bbc035864503724e1ca6e91ab0d020b34018837b02d65314915842106a609a41f5975520b636ec7e882470146394c2c48ddf0ba22f0465989dd195105ae07080dd037246ac1bd806b128e02dca6e8031270e0b3434686810cf2139c05e80ab066a189409f96ef0c3e495c0b580450c0e085c1a98dc5054a21ec43c87e9256620ac3dd838b079a0cb42d38683092e116c71f90df00ea4e746a1866907950e2e303845f087a125c1c54217a97657cc132905b2ea905ae16694dd00621a34340864509aa05ac1f495f31b76035c10b8f011a59085e32286430cea0f1410b82478926394c24b85890ba233ba10bce3f121a394c2c48ddf0ba20d0c5e0416b86a637142c5858d0c8648f41e284f881bb0cd4070813f04ee251cb77806b0c8a187c381903f052a0aa4a6290b704c204cc441806901fa070c0ca819d0d3e472c06e8217006205ac51089e72eea0f24325868107a60114303824687a71a7c1308ea70dca09cc196438b97d23574583888516fd0c8ea148525087a028a123c62525a239cc73c975510f6169c8ac416b848e4efc1e383d281bb472c34f80e1128e01ac3228703207e42dc09994c504ee187c14a826100d203f40e18195030a0374441820905520cd409f96ef241a0fa4a5d822127aa5dd4017837b0d7e288425484bf07160c8c0b586e925790e2e30386030716028c7b78cb08647189434189211096211c33186ad0fb246542bc9293254e1f7c9398d6482d71afc181837b0b4e1bcc8b0832307b20f5c52b83f3284a05ac43b918f24c616bc2918ca687e7169c3ef90ad1482293452343d9892e01921c5c6070c06329a19ac0e107b261a407083d92eea0cd4070813f09420fa4035864507161c3c4a387030d020b4ca5d95f304c2099481f86f3016e416c1f98030894301ac32280e107161c3c1ec8335027e09dc4a3861f2d12365c14a868105a602dc01894c5079248ac1f582690de6416c1f9cdbb1c9d0f66070929b09ce06141668335027e251cb77806b0c8a187c38189491442365c0dc8209241a40fc1548261044200bc25f83d924e6393a1ecd8e107e60f6223cc1ef1afa375465c43d987b232bc6b5950b0b5235c21f9ca6f14a6375454a433581c2251c03586450c3e1c0cb238353066a4a6c51082cd09ce365c0dc819d042e40fc018824701b20f1c1e183d38cea121c7998642866b0f4c37f80e1027e192c1f9833501462f1c5af8cc5095a1a7435a8edd15c50fce070813f07a61bfc0f78b9117f212b434e82b906862fe4bba8b150d020e0c6e296e91b050f4e070806b027e5bbc65784971ac50afe33e81190385038615f80e100d619141e99383071615041b88b5e87a70afc0709383069701ac322838b0a82306215fc0e100d60afc24b938318bd0afe0709383057e0cd624b806a857f0dc45c840e180d6187c31288810d3e4f2c07082bf07020cd49ce834b0c0e125c0f78dad0aaa01941e9827106e22d8c5bc919d028a2e2a1e9c37115510d2e1c080a3095a0ca41b88b54866b0e0430f869f279601ac31285d3087a10fc02283350e4249d463d8a49028a32ca19ac87b0f624acc4158371169a2a9450888c72db20514061862716b219a424343298a92482c2e743198a92155463d42bf8d3e4f2c0358319092e0afa18cc37116a50afe1b88b7e81c31a7c9e5888100d6038460684971895038634f93cb00d6038405182bd892e07ba070c0e10d3e4f2c0358065092e28ba070c0e1057e187c34f93cb00d6189415e8501028a2a1215fc69f279601ac3128045087a4e7424b8c3e857b12b42b386ad2552496c43c887711fa240459b8e0924c60af415f94290e6a))) (q (ReplayFast.packedGroup 6 0x2a14c20887b2a8e4a4c5de854f1769079606e80d9043e08240b581a5008604bc30f833d0382034c17d82a9009600c4b2b81b72d465fa403586bd0052394c312849703de37a40f3416b81ba010c097861f067a070406982fb009600c4b2b81b7026203849c1806b0c8a531444184511c9d034e06e80d9043e082430f833d008606dcb5181c127065fa4b2b806b0c8a05ac0f28abb2d4e09b41fa94c507d6034c60c827115c5034e78e836118be30ec62a80d318cd07960b580dd01b2087c30f833d0086070402581b72d46047c9c197e92cae01ac32281e50052393a0f2c6bd0d76091a0b5c04301ba0364177821f04121a8c38181a5096e1af432d40d981ba010c381861f28620cf40e0828d01b206f4b2b806b0c8a012c014803b0f8a06dc9c196a703ca37d206cc6810cfe28d4a87404b84ea5bda014c0dd0c3e0cf402181b72d4604bc0e08131023e03849c197e92cae01ac322870300960364014816b04da17cc1c582ff048e06941048217078e0fe417a85cd0a36406a10bc28d077e0a920d2c21703490efea62828c85ff00a46dd840307d65e14040829b19f5091e12381ef05fe358c14e8d7c87171dec10f93e50b8a0a34b0a82a591061662123c49701466174123429d8c8e1ff46f1424781462f1c65f8caf18323314571869905821bfc2d484a682d7037430f833d008606dcb5181c127065fa4b2b806b0e060a54104821f0b0a097c0d28217092e2f1c60c82c102d5085e06e965700d6125c02241a58086055430f80dd067a06f40db93832fd2595c03582172d4e078c96840d98e06187c06e8043025e01d419e81b70382038401882fb141603648b5404b866a188c14e4043a706187c06e97e92cae01aca22804b1b620bdc8fa8209043e08543408043034a18940228247092e07bc10b838b28ae4bf49688381104e282c8ca835d054a0cd631f9360848f01144dd8497042d069602180dd009647d415b82f7043e08240359383288a5fa4b2b816b034a089e24b8d7c834b01ac06e96572fd24e0ca22804b05ee082410f91f5056e010c0b58db1092e089a0b5c0a319460bfc5e3895712b232fc657985d0a0e1adc2b286030d321bfc2a282472d8a1d5c1e788011042209c8d08051251a16a42d781a48087037402582f7042a01ac3229383288a595c021816b178e0cd435a8cc52fb6393a19ac0dd2cae010c05197e9270605ac65784ad0dfe012c17b821f197e1a6403586030aca32e48fa82b7042a0824a2287570faa209c40c928d2efa16a464297db198905ae06e96570086028c02591f5056e0bdc10a821f1b5601aca2297e90c4a05ac2b28699066a2ef465286b12f72549a19ac0dd2cae010c05197e90c3e01aca22804b1b5636c48fa82f7043e08540b58699056e082419a8bbb0a9212b47b28a231782051424a8bb4866b1a6430186fd0d62175c606954710f6202c946857d0b4e16a47ae8495287231e20b5c0a30d0232c45df8ca70d62626463e83351495010e03580dd2cae5fa4a22804b1b5647d417b821f042a010c0b584970d0207bc5f88d5b0d6217b40328ced066b282c1ed87a282d701ac021862501ba012c17b8215043e08246d8861f288a5fa424b81ef0716515c1c08827232a49d494995471fb25f6c5f9404380d6037402582f7043e08248fa8db10c3e4e0ca2280e12fd2595c24b8042814b11f428b9755085e3f8a021c2b703de317c6b18bf908f235f438084ad0b5a1fac0c285650d32010c3ac80ab0386019428286b508fa5d542df8d82809701ac06e861f28624e0ca2297e92cae1c0c1a080a50412087c10a95f302d60cd402583bf146a097c05b83d30552125c0f78c5f1ac62fe423c8d7d06fa16b40c287cf038607ac1db43d38052009405b82fa877f01ac30f80dd28625fa438186e7146a097c24b81e783de0e2c0f386b10d5a2fa45f88bf318b250e47ec438b8c4a315c6258ba90b5a21eca9341e78702490c43d880b28ae124c6768a0b00c9012e03580dd0c3e50c4052816b066a087caf98215288a0384bf496570e06028c0f386fd146a12a412f84b7097202dc17d86e706ae0e2c5de8c0f19621ac4025438b81460e2c35886ad17462eec5e083812872173c7be8bb487171bf4051838b177630340258ca6871702dc3228549108621dc9318323030a070c95b94c508f90cd613b9759065b06742ea41e78e060374b2b861f28624e0c03580a5042a087caf9816b146a097c52986451416393a0b5d38301ba5fa4b2b81e702d601146518e5d05fd05ae06e97e92706029410f81e713764b44b528209288a05ac113832d08121514686432db0ba034c02185071a7d089e2b281ef18be2fe46a48d3528ae1a6438086b705825b920b5c0dd2fd24e0c30f81e725a25a94052821f137605acaf98215041201aca1894450e061894199822703de0e04a2b86e7104e0cb48ca82a4844f1bf42b2854d0a9210245ee94570d3228d435882c1104e12a43ab41e783ce187c03580dd2cae5fa4a1893830c8a51140528209043e085c0b586e92be6085407086a305b21c0c24b849f093a011437386d106ae485c4ab8959197e26dc196823f198a16a481590ed1fe227640ae822727cd0cb6c5890ac848f1a649b484ca83cf01ac06e96572fd24e0ca2280a50412087c0f3821783de0bfc1238607065a10f462c821683cf125c0f3432d9ac6) (q (ReplayFast.packedGroup 6 0x31a40d9848b208600bc27491cf08261362274c8b30db613bc26cc20109b2394c8e483770d361624721882519f9136667f837716c9133e78c8277051a54ac17d8dc9094e0d94394827706da129c1ca84b10e12072c13584b794e20192258c1a10a850d961ca836505aa0b1ca5d808318d2619a253d71327a905ee0bd970a8943184c796405780ae410223cc47919ce151466f44798a96151c69d446786e633fa22fc56d1541116ebe8939301451146bac968f27090a5630a829488330e7ca9d441789d61962205cabb234d100e830853887ff16a449043f580ee235c4d643d187aa0f44a3d43f3b0c201921f5c07b09e90f5e351832528690ed6887912f076a424a1e7c69313150efe25d83ca877b19e4847405580aa50d2042c6a30109081633c820487171c0484d41218d3a0482054c70701510dd6380883e84330e0c10c42738d7a09ca1a5c3851b650cf61ad911082171c2c085431f8d0a0c7a19ad72910bd0c1e017833485ff157432442fb8e1240fa0acc68502b1011613a804485df105c09f42d7ab5e4922161c58f1b850af607d91dc854b162c42b42a38cfe431213ec6ff0bad09b603a88bc82b319dc0ac426b8db61992123c7e11f2d08ce6c980191aed089e3098466841701cc9dd4157869219e434084c30ddd0546183820a822b05440ab84b9022a233a10bc5493141084e33d868509f9082e8708307203a0c2c89341eda5b6201a008c4190021079e3b39004834b416c23640d581aa52c20c5c26103d9031635e851a80ab031435f80548287096c0f64063839a018a09ec40f081503860708d268277099c41e4123897a00c2090c1230a1a133a056c13d027500660908019005204fc6398377024202b45a5412186e600a4b9540e1833e02b461d837516e903666ed87cc815b04fc00cc18b01c200642488227015700a46c440198426038425680d900320b349c3818503ce43d200cc14301b212b4070869b07aa02b410980ab09a2048433380290c1610f40d285a70aca1bfc10b82271a060794602863f28720ae435d859f1ab20fb4a9788f30d6e209c3f288150eb2515ca2790f5077a082c0478018844f084c07080d9095a1a6c1ea80ad015613441728de0842f036401483771b31050e25680e101b21a6c1ea80ad042602ac268860b0dfe050c05685a90426038425680d90d6a079c5e78c0321ea06142e040ab84ee00a41ea860b087a12b42d3869b0aca1bfc3fe87f90ff6202c3f49359252a21aca2b944f0bc6185487a820901560614146938729ba0adc34082cd0eae48242d082170b521ad46014217a7323662109c0d9005206941bb8c7283cf0f5434d8817102a202c3fd96e728ad079601489f8834b00a406c835b06ea63920cfc0291a65062e0c580d8815b0364056818b80520ddc69940ad815a03820b5c0291995038606c802906ee332a056c4ad01b21a6c2b286ff1bba24b49378291104e20bc2128559252a1ffc87a8de301c2023c09080ad101a1e3c28984d92816062a056c0eb0ec202b2070c4ad07aa378c0b484ca81b32dd40708b5f172212445b484ad052203642d38e0b173e2e84308863b0e72195a070cb910ab215cc5c88b750a0e2df435e86a716be0f5428e9163092e150c5cf873922cd03760f481e301ea035a06ccb91092e2d7a069c27d033a0daa05dc54900c902a625a819f003d02161ff80850a11000e06c8acd15820374567800310ca02ea001c0d301522b0c35e89ff00061c945624003a32a4a545638ac101b22b340548ac300062b442a497cd25523e2455f40dd81a6036441b8acc81a709ac06940d981522b0c4ff80d9158a037455197ef06ee2b3a06ec0d9158a02a456186bd0e4a27fa06cc0dd159e0364563800315a2152456080e10f65037656380dd01b103860548ac313fe000c568837b1e6a28b206ed6570585036655180d3158e000c568854901522b0c30292670d2e2afc45786b10d5a14040a68aae8153000c5688ac70a9a00a456786af01522b34302884310ee1d14a7b8ac08153000c5688ac700522b3c4ff80a92a722b140cb80d90a7a2af42488abf14160b5a06cc9ff158e000c56880a92a722b140cb972915822afcc0a80ba81531a5c34980a881a700a456740bb86ee51cc054caa32cee2b22001c9ff24be2b34563988700062afc92f8495159901ae25785531ec901161198212808702ec17d40298c3e1c0c035864501ba595c19e938301c2010c08f81b703825a8c025802911a202a40518b31008a0d2c65f8cb90d32427c5718629055a09c406980c32b6e0a8c1e987af04be1feca348ca281a701149c180dd2cae010c097861f067a0704025806b005233d40db87031662114401883c7090d011601480dd0e0601ac322861f067a4e0c59880a901c2010c0e0804b036e5a8c0de9657008a097c1e995b708a219140c38df4815300a403580dd270623440698043023e1c0c06c80a9044d036624b8d2081a701ac15e806b01ba00a430f833d0086070402581b72d464e0cbf4870301a62cc424b8d5b2f4e40ec6d680651a82155412f8a0b19d9034e01480dd0086047c38180a987aa1a64a168b31041212a4a1340298c3e037419e80430382012c0db96a3025e04c407093832cae01ac32280d90412087c069862300620bec0b58625034a079435e8abb298a00a444180a90872394c2b286030b12) (ReplayFast.packedGroup 6 0x1b94835864f047a1c1c21188d6847b00a408885430bce2c0210dc34f285a36ac6da822b0e6e086c35f8615058a10644f18e730a361b943a5888d0a825acc11e8285057638acc5c8f15038d08f6446942d042a39cc10d86150c8a0c0c7e5908907a618ec01880d7047a0efc66c820121de460400d916e8a831afc7114419869e36ac6da822b0e6e1afc16286a30de6001c2e485f5091a07d4a9b8418859f0b3cba14045859e011229fc029153901b603687148a6f00a4b75401180225394843452b837a06bc29b4525833a4e1a28fc029154114567b9977c8a2700645ca450f8c66000a11bc63f046e0ee46f580688137026c00f441d84c252ea1a0c341083913be72882928073520c01c876a89d314ac2414339867248c226cca3523e9133e0bb89b6871712ac34c838a81cb03948a344c9858208b43179238896f0304c2c83dd043611f2258c54b25fd0ffe35683fe82330e041c38002803b2a0c00e8aa0804b00ac012811900e1129e3598e24894b36ec01844a38062097c30c448f9e9e15647a544779fce15647f5445b8d7a025222bc6cb11850d061a083b10949081e9f98206883b12941d3907a88270f6c17c40a19eee0282137c05b04dd0fce068855a87d331542a38c2a841f5a9409f410d821a0fa45fe410d821a59f45fd410d97e204345ff820f07d21ccc5fe43e9821a2ffc51383732efe2eaa086cbf1021a00a45fe410d86e62eac1f9841317d6068422783e9235e2f845ea854d0d5e249c0868bfb100662748d044138a92289c209837b1f7a2f52209c373257e2eaa1f9c37317562f2c1f98beb24d263045df8bfb04ee04fc17791ff2d4a115a1f9cbcb06e62eac0d083e907e659fc5df43f38a9e4d94c0b886517c24654948837b083a289a1f4c69517a90f2e32686510bfd0f0e03484a31c790bee17d865f1dc20bec1e1865d0c260b1c575836d2a7a06540d0854307e50f0e17d82c715d60db48ff83c3285e065422b43c38cbe17243758db1026217d217dc2c7270e0f0c098872f079606542f2875b05f50f0e1e183cb8c724dba1e1c2c723b2445c16391d9078609fc8ff43c79c9a40d21e1c1951c5d0bee1d091fe85ab0d5c0988db0852f0f1c1e1843685173fb417290c284cb123432f421d89d65af20d3c5bd1be5043643588792769039623d84771f310286bb28a3e80db0b8417290bc8027008c13b829705f65374b51836d08821a3416682d503760c1c1ca81d503ae01b40608029016e06fc01881a705160d9c9ab826514ae434c2b4873b021a422499384c9043a5e147b8832d01420f2c7ef8ce31f2243f4072801287970ebc7ca432da23a0ebc89c41a785f609dc1b68023037e0c1c01482cd052e0e540eb84412d3a5304b31873b0916002c340820523063ec471c90f080db00a401180c104ee0c1c14b81d5034e0bec1ca844100460cb403682770e76336430a810c80db06ec220854322f240c40368ff4865b0cb417d84410e810cb614b830703aa0becb51839504ee0db401181bb059a110439d969d06ce4d5c2a1902f1fe644e4877836523ad0c1e01180f923a60cb4b44861b2d3a0beca6e827706da0b5401180b700624a5c16686790d0203e4bc586f301f207dc4c283071be90cb619682fb2d4609dc1b682cd06ce008ca6e82d5016e00c494b86790d021a341f48083030252ec37985c30b020f2c2268df487d303b4011432d85f65a8c13b836d059a0d9c011828b29ba0b5405b8031037e0a5c38483c50506115c19687270dc10d9e0bf8986865b09dc17d836d00460d2413283bc85f706c4011429785f6008a132c265052d0c2e81790ef061644e217dc1b12355008e011815983421102011c3e9065a597c011806304ee5ffc17d832d253654ac14681590e7606541b681c91c820ef2196c2771b920bec2a14159ad4a261a011c32d04ee0a34a9582fb1b925ffc03183e902b2247478c873b06ce008a196c277051a54ac17d8dc92ffe018c1f48159123a3c64968854306ce071c19681f886cf578424541598fbe1c241b381592be61b5c371836d01b6196a1b3c36702b31cec0ac800a86cf1c24af986e90dae1bac371899906ce0db432d837b030a12a463f8e1b19563204a00886719910fa603182772ffe0bec48e8f192a560a341f495f306ce0db420981d103660684456873b09161f7c8c1441384ee54ac14683e92be60db46e482fb034223d497743e984ee5ffc1f4806305f61cec30b43e980c609dcbff8dc905f654ac146873b06920db40d781b31b620fa422d43659fe60b8489c414184ca1c243b9814082b30ebc89e40638d723c64031891d04ee3724bff84a7072a056413b828d2a563c6417d8dc90726129c1b2836d00c6335c20984b10395104e17893a082b322b42458df480c73c643948277051a54ac17d8dc92ffe0e4c253836506da0e549ab870900c646d42d286e504ca249436c815901b6104c0d7848f096e0ebc7a244b7875e3f9489791330fae3ada247cfdf20223f3c88e4413aa563c6417d82771b920a341c99357094e0e54394836506da018c8da86e50e121b6425b80db8a5a150a031cf1904ee0a34a95891d1b925ffc253836506da0e5403182150e121a8c08c8773033a00c41e384131472036a209c48f1be9018e78c872904ee0a34a95891d05f63724bff8393094e0d941b6839504121c2426780631b46))))) (q (q (q (ReplayFast.packedGroup 6 0x149c07f873a804707740bc9311085a06f44f181bb2f1600240e983350e76193c32983a900461c1c3e2402399b2008c8a843a98ca61b6c367989b0bf2224c135867d0b2d0cd6988842d08d24e4c4a08711230507760bc9311086a278c0dd86e9298a1e642f288f5052905e6988843502f206f44f181bb08d200240f581dd07520cd43748265272625040518cc9196a374c2eb43a98c8a1cec141c28300150cd619a873b07510cd621a906a85070e946de41dd83760a3494780330d724d3c0de81af255a077438281e70659069688483af2251008e1d191388013008c141800904365a9a004c1a50046130c0bc81bb13c60ac419a82950f32002219ac5fb04d61792141d25f00450696011925f2f16075c0d28282857b0cc43e983711d1d0a0ebc58179037a008c1418cd904ca1ba41964283ac7217a42f88fcb2621008e0bc81bb037a5e2c011963907c617a4015804b0265008e0dd81bd2f163a444f180230e761ba439380330256462423481dd1c360cb45e1969b0615077623c8d5f212e3512011c1bd0376008cbc581d713c645fc0ee803302565e749de84110c6a11a423c8e1b040232020eec179037606f44f1905b00d21d2c23684351f8a239466c939318fe3202011d78b03a20e54942873b004610840ab9386838f1c240ca84cf03c102a62ac918280e3192c1608666807703042a1402580e2154c1aa834f0e0e1b4436e86e90dce02a439b81c709d20094ba381dd02ea00ec346852d066a1c9c15e83e505e20a0c0e143e5b03e476219ac1e308e2019215ed5b71cb500ee3688553069e1c1c05480710e6e071c274974705e614e4b4981b9007610da0eec70703120f9425a85a2838f0d541ab974707c60774a6f8275042a5aac8ec8335057a071a19ac197036a479401d987a815301c42a986d10dd20cd429880a9000d0cd6374855300e20d3c38386d10dba1b9c2748025066a062425a948b0b471c941c64335ae8e1c1c2748abb2d4e05d419a969300ae019219ac52d03c60cd403242898c9e0a222afc5f30512419a238c9fd00ad0e661cc934e83bb0f8ca6f821529824764b7a853482471c1c091801e81db009c07640718da2154c03881dd09d217c41ab834f0dce4adcb9f90890e7610de1cc987a80e3154c038843706ae0d54a6f8535042a374221bc553005e009c0de80ed842a135a038c1dd0aa60d5c1f180ed122206cc8b5807083bb07742fe827904ea065c0384207983a0dcc3b041dd83ba395c36885530e0e07742388531004e007c37385e90a5e10dc39b8215040e53149e344378aa61b440ee85310e0e11c4013801f0a5e113c36e834f06ae0d54a6f88c302ea0374ba3839a83bb1b442a9835509d2077421b969283bb1c1c07e855f0e76193c0ee455f8e6e0ad221bc6e70abe1b9c2a9868d037a47641a7852d0dd21cec09593572e1a385401484372f32168a014c35508f90076014801c825300a4094445f8052117a06dc02901b5119e0148466846700a411940ad805202b2089c02902251fa60148bda8fcb00a4c1a47e3805245ea3f0c02925d10cf6014833c8fbb00a482e47d780525fd23eac02914b91f4e01497b48f9f00a476b40c980520322088c02902211f360148f0e8f9700a4c2847c7805260a23e0c0292e011efe01487ca8f7b00a499c47b380522c7a3d7c02926551e9e014933a8def00a437b47a380524cda3cfc02923791e7601492c68f3700a49794797805222523c8c02911211e3e01488da8e7700a439d478d805235ea3c5c02913d11e1e0148d928f0700a45d8477d80522fba3bbc02917c91dd60148b0a8edb00a45564769805229da3b3c02916051d8e0148c288ec300a467047578052297a3a8c02916cd1d3e0148a088e9300a45154743805236123a0c0291ac11cfe0148c468e7b00a45a44739805224ba39ac02912551cce0148a828e6300a4629472f805234f238ac0291add1c3e0148b9c8e1700a4536470380522bea37dc02917ed1bbe0148b8e8dc300a46c046d380522f32363c02918091b060148c5c8d6b00a46a346b3805228f2355c02915311aa60148cb68d3f00a4679469780522c4a344c02919f91a160148af08cf700a4593467580523562339c02918e519ae0148d988cd300a46aa466780523002332c0291b1d198e0148cfe8cbb00a459146598052340a328c0291b35192e0148c6e8c9300a46744647805235da321c0291ae518be0148d948c5300a44f6462780522e8230fc029143918760148b7a8c3300a45c2461180522e622a1c0290a8517d60148c828baf00a466345cd80522b822e2c02914a117060148cac8b7f00a45e245bd80522d722d7c029182d16b60148cc28b4b00a46b445a180522a4a2cec02919ed163e0148cbc8b1300a45c94585805231922bcc02917b115ce0148d248ae300a4697456d805234aa2b4c0291a15159e0148b728a6700a461c44dd80523352074c0e9260110668a5913f098a3fa219ac39f0831081e2388533066a14d4956868d2f0e17f41cb820680231374008455f837e41aa2aed5af0385154e09c81a10a83110409cc029027113fe01491bd1ab110660508056847b1b24a1a96b304570e7c8fd421b869e50d407fd42d042a0d3c35f82c50d4608ac6da821b037a070411e86f30caa123484180ff09fe0cea11ec21b03820d3ca168dab0456085435f861513c6) (ReplayFast.packedGroup 6 0x1d5459a405982b200de085809d06e600dc05080590152077461d93e110ea0ea43d688490776319c9e68dfb10da219461592952336177c2ec818f18e2000c30482ad2d2e441c280418f888a03041dd985b0006376c238984b055250ca054c0a9031e102461283a914660eec43b98131865063e34a8fbd031e3144b3b8c4d0c1251cca36941b10ca14043579195187a4a4c9579894831f17ac97140a983de3ef46254059814200dc085809d06e602a4199818f03de312c34a85551842069c62d8059279e14040a68ba8834f59dc9578c57254a14020c7c333033615242048695031e59dc9578c4d28da14020c7c73b031e50bc3ad82c5069e50b40a684d2815300dc085809d06e6077461d8c5f25f61a54256819b147e282c0d3873b18e24b8c43587fb01524f946338e0b046a0ea2054c6bd079a132c28280a90536150c23184650095069e61d967718ce382c1d480c130fe3c6a0cdc21707d1063e5d393cf18a1028608580a107460e941d38037021602740c7800b0e76066c053906e8337029c30a93c707a636ac01884b70a8643f20c7c3a3021602740c7819b034e055c8fa81bd2275069e04e810b014d066e04e810b031e0e8c1d380a72109063e1bd8abb1e6a008a053c34f157500de085809d006e029c39d816786f6028455d805b0a4d029e2348aba806f042c1b9818f18be0dcc04e810b006e059c0c7967718ce182438386a329ee21ac3fd916d075212449bc8c2b18920c4405391af0d7a062413a819b0d4e09b20c7c1670d2a00dc383809d0d460dcc8b683a90c1a49dc280888d0d7620b42dc82fb085a063c96093670cb60b2412b418f8e0e0c44053840509dd059e01b810b013a0dcc61d967703de45b461990fb07520f8c24892c3185a3e2460d41258e0e36d41374037821602741b980370e761c1c351823d06aa0d3c45b819708b605d433f8c6127a649b201bc10b013a069c11e834f2d4e02740858373034e08f41a7870706ee408401b8167229e058c092812f05da0bd436a86bb22ae10a43ca82f1218604bcb5590e50846380429580ef211904968a78163069e1c1c3518fed006a27640819305024a0bac17981890daa1aec8ab850123a210a487285912b72452490c846f22860ea424c92d4824b3fb41a783570d4647648618681059223e437690e52ad60494c59859482cf0d3c1aa86a30dd61b5c4e1865b05e63fb416490c311f2484c8724037808e02740858373047a0ddc25a84bb097a188c0c782f1073a20c486180092e121bac1d48167006e42348a1915702be09442ba8c631866126c1e8418f897619fc346851d23b23fb410a89d902060c14091877120aa022c0c7439d813a0d3c1b9810b05e220c41d48167240e43ec1ce908d20fe317c62d93cf17510e760de81bb272508f63518dab07ee08f489683b1075e42340058157031247d429580092c9908f66d583f7047a065cb4983df233e16ecb269061026239cc21a83c2847b0e74162805b285a50bc3ad823d09a74df486c41a78e76042e92f81a7021628ea0d3c10b013a0dcc92f8c5b025649b40958c272f320eec6288c630a8e069a25cc4b900e60c7a0d3cdfb186d042e04e86450e0a0dcc26983a907761884060810b186607bc24a8c1b08e21904095852482170dcc26983a90182188404e83bb0216069c24a852d0a625e5c6ed8a608a634b8c432929522da030431083bb1846307c518847123360aa421c85d908d6492c6ed85a70b524642296c373013a042c26983a9034e4b8c436882b092a0eec322812b184611c404e837309a60ea41dd86450256308c31080c10096181400196d92d2e169c280863d2e1a462490441a78c420304025916d077618143228c571896606c238886d055220ac032812b18425cb42d385a9034e1404904970c8a4b1114bcb880518d5134e3228373092e134c0958064821702741b9869521f60eec00190fb21fe1dec0b385010b4e1a3c10c8ba4813b0dcc1bb8b41013a5d8429688330c0a0dcc1bb8525167204ac507409d86e60ddc5a0811906e614b4419862506ee0274085452d86e60ddc085925f015a1f4c00181190c660276491809c8a4b0dcc1bb810b1bde02721c5c5650715143e1b097f6808718849e38043006113be13a8122898709dc30d8353245a5a2223cc5490a9a1cba238c0c1253261642078209079a3782236ce5f1e3110de9c6986f27150e0e1c190cc8217042c59f43e387c61abc21b854d07c61c64bd386af2f86000a21bc50f0e350f8e1f188790ff60ea436093790a650f8e43b87450b360ea61f183a9182a10dc5d185af23c611a602d821a87c70f8c60c8c0d08d215246074469981a028c2d783e3183235347de43a981460f8c60c85af075225044938c0e875316bc34a83e31832181421b8ba30752301c0a685011a9a49da21bc43718220f8c60c85af08d2604c43b44698e3a000a21bc5af23c643fc1f18c190a021dec2d3935b00050f8e517925f182a04ac53c43a9892a303a19ac0fd226d0bee37980250dd9077632381791b9506be30a82c70a4a251c13b96a327921c2435194450d1650b471981b50baa0becb6484ee82f35dccba983770c8d055635085c311bd03fe07f9029204a40ba07fc0ff22ee137c8b440ffa04a4fc2011c21b0e7500267398009262205e4011928f2989008e0d7978b0012008c0f48155242a)) (q (ReplayFast.packedGroup 6 0x261c14681bf074a454a024c35108f9006e03180491282006c00781eb01464afc1d4807b006e4c240b5407b806e1aa2024c00f0302416c05d86e900364c44218800f009201ec05380ac80930124374800f0302416c9888431011a02eea02929b06b1023603d80370702192c24b86c080f7450c8a981bf08ba3d42024c6e90dd6197c07e832b00f6178c024408b8cd61b1c33d83890ce501fe3f08003070e19ca03dc6eb0dd2197c07e832b261a018c00d807b19b2150c8c1407b801e1bac374865f01fa0cac95f818104ce1d2c446843121220c0436b86e3003600240cb83bf0a3a04e416c852702ce1e542678fed20424154b55815d0246022c82f4063a2da1b5c37186eb001e060482d806306b24c441f0843120b6030431085e708d6112c2238893086648346758117067d018e988843120b6018c00d86d70dc60024374800f05b20d3c06086210bce5e5c11f84cf19b21a1a031c6d70dd60604739905b26221d2c21880bb0b3d00ce1c3865c80371ba4a09800f8dd2003c0c0801b03ee5a94019834f0735012670794c48067003c00d818103ee5a9474888ad02da0fac9de80330822497c472804880bb1524798401b83ea003c1a780fd01f21b5c1d080630e59003e374800f003603f4005401b8dd2003c0c0801b270a002a00dc18103ee3a44374800f0dd622b4181832125360e5c09c822900f610b415e800b29b6191447290f3230e006c8ba400f85521bac4568181001e020407c83690dc61b5c18d81f500fe1c2439588b309aa115c4f985b70fbe017203fcf1926de0e7a007c2a9115a060474881f70dae023400480e9027201fc181839706420af47fb8fb5206a43cc0ae800e80ff0d9c03f40e98552004a046ce910dae01ec2c5822904c6004c03fd6630e520e6a02ec089115a01740058ff7230e3ed403f8e9104520d9c085407f84aa00d403f80f904a63d8c81a8427011a0574074410b9fee40d486482e528c103fe907823b0a0503c609483710751036e010851e81971bdc05540bd939204fa05dcdd7281d008603280210d660dc430f925f0a7e125403384970b8a02ec34784450c820d3ca1a916d0c424eec18f81108043497c29f849500ce125c01085c481771ae41cc40a986e2187a050c6b70eb1027601b853e80cf00dc3ab405981ea0c3a024c467184d01160d09422806f00dc033813f00ce011401b8377009206140ca80a904ee028402c80bb0e9a02745ad405986ee016403380372f1a012602480bd0153019c0548a1e817b0124033805906ee285c01b804923560dec033804506ee02ec508809d846230945c6404980ce02a4022873b00b200dc1bb8049253653744a39387013a004c35e861706d24724505860f290a163204ec6790d7a0f2485b8157298a0d24270854303f1012601b929b00ce02a4022873b00b20ddc95f938706f60adc3408205013a186c1a985872646130c2c0847d00920f2415a8e73069101261a9800b076654ac05e90990c2e41b4034806f0dd6012412480f1083e056c7eb98710359027606d809c80cf00dc05480450e76032c16a870925361afc1a79445285a50bc3ad8067086a0b3c28d841b033a1802065c0cb006d01160228059006e06bc01b804501970b1c0549774808b02a402c803706ee01140ca929b29ba185409f92bf01224e1c1bd8679056e042c41d882d01fe04545aa8b53154a2ca45a6831916b228cc93280cb0bb608b443c87b10f76013208ac05906ee04545bf926916c5045602c8377184a12445b040ff86ee02a407f410b827e036c07fcb9116be12445b440db81b642845aa8b2f13162aa206dc0db1c062cb455383cf1701036e612856b16ae2ca4304893a808b042c054803704ee0434022978b23a607dc0b983070caa139cbaa81b12eea0a540aa87da808b042c02286db0d9e1ba401b8277021a04fc4a380a900b21c241bb84e7033a03fcb6997750cb6036c0e581150b1613b477b825e822b1ba419885832d920a2207fc037027e02a402c8377049603fa022c037027e02a402c8045000f150c0034045806e02a40858045128e09dc38484e72eea067433c868d05a651d41c6899f00620f141e54045806e0164054810b027e09dc08689470e120ddc273938f008a03fe3ef80fe808b1af430a8461008a62340348229028e19c415593b711bd042e01b80590152042c08a8277021a04fc1bb81790152016401b83770a8661845c88b7f03de02ec0508fbc82f3162c2a183312305045615892e50c2d04361598b4482171854634830705b6524479484e706921bd40d897750b720aec83b40a9a4be02a207fca1714224f8450a40a9806e02a407f80590d721dcc13b96a3139206e40db85431b9236c41778621298a13d42f88cf92ab103fe054803700b204fc2a140a9806e5dfc03280a9006e04fc1bb8a1b06ee125c50840a9806e09dc0858199033a061403286a307260b5408a80ff0c021754b55930f015220c43ca81b52cce18f4449848b0ec903fe01b89c90d721dcc254839300b2384ca288e35034e05e4514810d00661a4c07f8bdd0c6e25020bcc05902f2063c4a0921d0c6e1a4c68341a7adbe0bba0c7cd391a762bfc18b8d3682f301640bc8a7d1502280c18b8a7e82f3563c40c886f279a2a449718a6682175a8c01b40a9ad463734b7a930e81430dec1c29523141902765be8179172a) (q (ReplayFast.packedGroup 6 0x12340194217911a00ca102d29d006507de230803283e3616c01941d9adfe00ca0e7c6450f7d06de92f803283631de401941af87ba00ca0d6d541006506ae4e880328353191485b41a7a55e00ca0d0d333006506763cc803283334c340194193905a00ca0c7d32100650606180803282f716d401941798b8600ca0b9c6450e75059e2dc803282cb1954019415d8ca600ca0adc64f0065054e3268032828f18ec01941418c7200ca09ec615006504de30980328257172c01941298b9200ca091c2b30065045615880328227195c01941118cbe00ca085c037257e0e541c882770216171cc55813f0b9a1a5c2488684821700cc01b8697041e125c2e64101a32e13da076d77f01d903f62a1986081f35d4409f40e38c060ffa066c6cd0281024630a809081931a0410240c3806e032205ac453077d028693a887b0f620a7c061864530460b0a026c38700990276143859681330b04050407183260334b204033806e14fc071837b016a192c3a180990c860dc438780330ca201c43338571156e4aac2eb869907761992038c0b50c960dc43878db501c60dec3a180990c8600cc32885cf10321cec2b88ab72f9a175c331942f285a1d6c1dd823721b100ce05a864b06e21c3c071812b072e198c05a864b0cba09c4071837b00e202643a18643013a15c44aa881b0f920d8c0c288170fda2054256866700661b0c38286ff0fc6030431083bb0096199434c94070c5e18f4aaf84b907da101c6ed847f003e030c09e40e3816a192c04e80e30ca21cec7bf40e3816a192c1b8870f013a038c3da865d0c5e38ac3ca92890ccd038e05a864b06fe197205ac53f016a5dfc39d40b580664a6c33381950e8602643218f7b0ca20e14b51870f13ba15c204ec0990c86027433185470e85027607186510f96026629f8033096a318433187432f420452019c0990066038c3284033816a190c04e864b006606141c085711ede1d0a05ac033032e14fa04ec53f032a00ca04cc033030a19a433180990ca2155c04e86610c85027604e81a10065026604c8667072602763318033030a19a4325853f016a190c2a8843f2a96205440c887d01fa194407c80990cce0e5c334868f0546027207ec6af0c620e0439140b5832e00ce3a180b50c8600cc33184910bae5e6429f403381fa02d432180990cce00cc3289791022503f607e80b50c8600cc32880e30cd20264333868f0ae2141c25482c50d4618bc36287050cc6152c19c862d07e22c7411185a7069e1d6c87482fb06760e5c0a940fd8132199c01986510c7a462429f40b58a7e044432580f90066194409586630132199c1cb86690a8a12bca8094c3026a088c05a809d8f6a18ba019c53f0cd21abc3a1854d00661c7c43c87fb013a0264333929b0c9603f4321870718c25e642b8867f0bae0dc49bc870f2856199207ec0990cce1d0c94d864b0cd200cc80485d70e321cec04c866706e21c3c1dd8db5285e1d6c2ee8e730b29027632e87190cc6026433380330216044432586690aae0dc438780232d56040429f80af01fa07d415a800b013a0a640eb8fb481fb198c3a180fd303a045624885d681fb00cc07e8662822314fc04c92850ccd042e111853f0cd202643338e1d0c5e08e432e8101250a192a080c6690aae1abc04c86671c3a18bc36486310e4621ec1b888630e1e030c07e870726ce12ec09196410bae50ac21d866481fb19a43578d6d0c85038e095853e8133026429f80e32efe1942071c0990a7e19a407186430e8619741c79009041e175a071c099035614fa04cc66901321944325874301fa21ec43c92b31006153435b83030f1618a42b8928723420e2c09b83ed0cca4ebc32e862f045a624c75983ef10c6038c2d940fd8ca21d0c2a692b90c9503e61b8870e81331d0c33480990a0e15c204cc0f90e8614fc09586630c9619a4321843f0d6e0c0c2b88845094e026440a862f07da0e2c9d7866481f314fc09586630e865e643f140b587e218b405a40f788da03dc78c40ed8e3200dc06d40e99bb647cc23540e782fa1d2a05dc0f7226d029e2d4878c808303a404e80a70082599a053c0a701763fb47a88f9d211a0bfc8aa4041808202ee0db91528083029c846804105b23fb40b2915303723d4407380bb2042276498287931f0207c205dd08d03b2455417f8f9c805f00bc0764041814e42341d8912d02f6010405d803702720dc43988fed05ce0b740c28ec10a661b047b780db015a4aecbcf816d0a021cfc258876281d306e48a940bb8082061409c80370c32159c3778f6f0c3e02b495d979f02da184430e87dd094e0322053c1b322a5010604e8041225a0ec4846815727a9010604e93c9034206541ad8fed006e4f5413b9699027e10dc81080a721860a2c1bc8040814f4e140bf8285083a46e40e5409d8176027482b908d23a603d47ce80a7013a415c846800f229e00dc8aa855908f6090434f40bb8016029c7a8809d20ae4234007914f22aa02ec0e981cf2042415426d8163045e4b6c37c40bb9f3a11ec06f40a7a0ae42340df9152813b0404896408d8f6a583c36197ac80331e8c0ee823301c212b400c85130e2e2ffc58d909d1b1901ee1c3874e80c7125c024c4950be900a6350823280371dbc0d4400f8302006c95b86e90dd6197c00782830139006e00d85170092060400786e90036145c04480290016) (ReplayFast.packedGroup 6 0x1354187800f011d016600e8051009206fc0f480592fba03dc0db4059809201440fa80590a2e11f40f481bf0d7a003c06386db0dca05cc04a8543026e036c0ad8261002e0bc43e2826f2c69036e06981a4812b025477c813881a7150c12580370dee19642a381dc818f01240288059037a003c26a808fa04244b41068fec80b351d433884fb009201440c48543037e00740f481f303ea01640468c43011e10aca07987b02e60bc2047ccd700d1023627d842f045e02340b94049a2a2012480e90510612452a024c0c7011e0124028801d03d203d400785170b16091480e9051224e041c3e982d9023605440a19000811f1af4028801d03d203d413d80d303460fcc06b4049818e014400e81e90092135407a80db203a41440f9822f01ba0484139913f011e3d340dd8fe91c3e518420c82e1001e449a047d01d09aa023a06ec0c700a200740f492030092036c828901d09aa066c0928f4d01ba09cc89f808f811e0c24ac6914b0ebe003c3c0912702c21be2092c1bb07563fa206ec01d026e608406e4121849608f40ec824104de0a141fe91972c69036e0b9915280930074bee977f2c1e56bc0a094d704e600f4542837300921aa2063c051018e048480e40c7803a031c95680db006e1cbc2a3816d0ec1036e01b86b4818f014480e80c701b6048626d84df22964514216931081b7036c0908d490d6a0dcc8d583328243152401b867481b71cbc1b991ab1879031e2b79729018e136c26f914b2bfe4512063c03709fd02f60b480d481535a9400e407b84ee489c00e4067832e150a032c331078d01460f1801c808b076c00e402180b6086a00ec03700a20d6c00e80450d7e0084032861f069e0494115406585b201441ad87d480a31acc02297f3003b011406d873300ca007435982cd0e1600e613b93d5127a0db200ec01d00ca1ccc02280db0702173c40c87ff01520954a2285a10e16047c34c84ad2efa2adc26880670b8a0f3406081f0803b00742e280390e66011402886b3059a1c2c9c381850e9e43d440c887d102e20ac303804501b60e1cb6c84932f86169c0339439140d01463a780db07020d6c00e85c50c0e1ccc21e804504e246743ea86ab288a43fc385811f053a168200ec0db0c4a008439986fd00a201ec3a780bd00ce0074be2887b10ee498c06386b304e20dc4bfb861f07761682063c73300421c2c2568326817b1d3c310803901b6031c359870904ee47a435585d1017a1682063c74f008a031c0a686aa818f036c2e885a1077602a203dc04501b60dec1c096990d65014606d807b01b618943de8021252621ec41587b10e6601942e787ff02e6110c21f85d30bbe01143cb87910e9e073c15096d92c9209342d3849f093a031c3ad876b0e16187c3a984ad024100e639980db0ed22b2c033813f0bbe174c2ec843d25c260342e2887b0f62093c01087330ed212bc06d86af08be4ecc423881f15961e440328051093e1d3c0e783872db239c4b2484270071093e02281470436208c30f83710d6504fe3b4873301b64e74319874e812f088c0c940458e92025c09f85a10aca0c443858699049e1da418385c509560c5c022861e860f12ac38480db070a1ac437e8137060e21ec43c92b31006215403285070a9a488c27283ed061a085c3558e1d10b6019c2d38147088a092c4028488849f1c2c18880970e121d2418986a3058e0c64183887724c6019435e8189049e1ccc0d8977d00cd0c662e2809706261c2c3a4804581b60e140108065156e011439943138e1604fc2d080970e92187c18b84a9095a1ccc03293db2fc20c4a18bc0db0d621bf470c8877060d0c463858749027e168406d86b1070a490c43b86fd0622187c70c82b910f2159404b8e0909561ccc3b494fb2fc20194189c5c50922019a188c09700420e849e4430781b60e1435897c30e9d04fe18380971392186c13b8709004204fc4a38dc10b8a07dc033849100c90c1e04b89c9027e0f642e2415f8c0e1ac41c2924310f21eec1d9815f1242109c24d834b2c3d025e18381cf01b61d243588385060e490c359887b0f621f543a78271012e14dc35d90ff0b42159430184751e2618fc03343078e921acc16080db070a0c1c1d7831106261eec0328879307620a493a80670a9a1aac0d38768860f1acc3a480db070a1ac43a786332ff221ec3d8923304460c1a188c223039e0c1e0c98536860b16fc1a185bc81ef191407b40bb8c8a02ea144c645066900ce14480328603191423642ff8abe00ca0aac1550065089e1138032821b043401942f5a8fe00ca10dc21b00650bce32287a885e3128401942ef91fe00ca132c26500650a5614a803285cf105c019421d843a00ca172c5e500650b6e1fa803285ab5a740194085810a00ca048c0910065077e32281de801b003401942d3b13600ca167c6450fd10b0e3228420813b027401942bda08a00ca121c24300650aee2008032856b19141e442b3a19600ca158c53b00650aaeb1f8032854f420c01942a3a0d600ca14fd06700650a667ee803285172c8401942878a1200ca141c6450fad09be79d8032820b0414019426db09600ca12bcfcb00650956b3b803284a713ac01942519eb200ca125cf5700650926434803284830a9c019423d9e3600ca11dc34d006508e65798032846f3d4c019407780ee00ca11ad091006508c6c128032845f)))) (q (q (ReplayFast.packedGroup 6 0x1b040208381006e03640238079008a1bbc3a084ad012602649e086e10d5a038c3c683bb0ef600e42d3836e81331d0425686250dfa1bdc34f92931b5a10fc43d88770072498c1dd85290a1e1e32049c7410c4a1bf42f485f9087217f42f883e70f1a159430180e30dc2051437b929310f621dc2f0926306c214a203cc4b5301e1bbc35e848280e30dc439840478082011c94d806385b21f4a023c047008200dc37d404785b21894022804101b25afc1c28343057221e443f91cd0f6e1f4402382e9076e057c01c820f0fa501161568041006e1a5a020c0370082032403183bb0d46010c0b984950cb219ec156800b0352428c2228621008a031403c87c32ab2376c243404580c6010c0b98041006e01141ad80c9092a19ec156800b0fc2030422c80bb051250bc742839b20fd018e022835b0082010c056404181b201141c08071006e010437b9425008605cc43d880b092a0e043248ab7012a00e42e983710ea20eec2ce869925561b4ca16875b04124292020c071008a0e04021817301b200dc03186210182111402081eb237611ac049872f0ece017415685050195024e0228043013201041b881bd036607ac03180c10c42282c038835b02e6036401b8017282e02841dd804b1bb6097c243809313a60122050c381014e1e3c3b686110a92017415680a11ec63fdc285850d093e08949a3404180c60304310844508d601c4022838106b6010c0b980d9006e0dc40678479284a21e43fd80df038606140c88041013e3dbc709839b0bde0f5c30c40df879a047c4f184cd01e61f74a17839a819f005c7c0878907361b2c0a780df0386061c471817d019e3b6415240df941606140c88f6f0ab6012c30c40c386e2187204cd79500c501c6bcc8062808b010c0b9810b055a002c85181a9008a0654b52929b2eea251c16181330cf21a041a4815709c2070a022c04302e6042c156803701b219cc03f8045012a01c43984095895a0ca2022c0710e6210fc0224071a2da018a022c5df087a152401c9437018221ec3d88eb501be3d8a021c03701da076c0218763092a1b02021c043092a00dc076804500e20eec3e94071806e0114bcc869700861d0421f86b90f1a15943018375108e0dc4b6c86ef0b4e03c404a404381b200dc07680452f32076c32484ad0182188435c87a70d0a0b3c138837f01861a8c08d83bb00961b4c2ce88350aca180c34c86890c7a3c4cb4580990ec212e4467840705960d74021807103bd030e0ed80ed018503660f7803701b2159c093820f00c5049e1b8853281b300dc0b084dd1416036420481972e5231840b891af07be12f410a96ab15ca00bc1f282f309e2120206cc0372d4a14cc0b084dd03b607bc28e819f0702189438085490e42173c0b9887b10ee206441580d90072150c1918607087a3bcc09340d98776188406080d9055a1c0a06cc5730c061a0c07185a70ada5e5c31f80d882c312540f7411b872e0d3ca16811b2825016e02d8118829b06544a396a52da60712085c10b0005050e23e878881e30304310804b07761a8c382863d0b3e5c346ed840f08d637248f68073214611f415f4007800e04d433a80c90072067c28384ab003a318433b867f05f6169c0bc82910f0d001e33a80f10cea00e4323936d252a207c2a2856103d6001a09ac659092200e2078c507033d00a63518028819300e424b80450155018e24b8038808b011403140a386e21d4201cc01d007200dc0b581b7007200dc0b581db00c5016e1c3810a807300dc06480a901920ea407885cd007216fc1c286b10e3e21e43dd887b0f62016c3a384c9014503c635485490a9a0582064c5bd0b9a016c01c85bf070a1ac4be188790f764b7c44280a38446053202dc6a9007216fc1c287190c4a05cc00e8143075206542e69775055a5a9433c82b70d02032400585bd060a473415a81a9214604d4378904d09c21f0c0b68f49031a091a01cc01d253603c41a786bf058a1aa49be8ae5288a36ac2c7811f01461a6402d85c1007212b41d48381003a173c40c87ff09a20f342a497cd0bea282c25681890a421abc35684391282128c2d64189895a1aa42f693b30bea1fe4a348941029e282c2ad405b80b65d1c10d8143075105b62df89dd014505360c985ac82870d6c01b80f1029a05b42df814321fe16b410c85cc828716fcb5f887b10561f040a1416d806e05342df96bf10ee21e435882c106b603c405185a70ef6163c2b2869907165b140b0c9410b821af40a8c725003905361ad80f1006e1c64a168209043e1f042c7814d0b4e05cc3ad414d81464a343ec884b02875b642e6414184a60a8a09fc27f053d01261cd8abb009104962fd827904ea0c52090c34f0d46237c1a782c504362b9415392e6823705cc35f866f065d018e031828281ef08d420140f5850a0bda06ed5ff05fa540a065c2890015029e1b88618812b029c370408fa096572c7a3408d88aa0782037c1970039016609e81ac80a3070c66b806e80930124028801d03d203d435e81bd037e07cc0478059042613ec338808d2916310c2a1809502e6032c0f8824b04ce15fa065c13705ae10340c94095afba1ed4b0785e305ad0166028801d03d201240df80f500b25f7418081b680b3014400e81e901ea162c0078059009206f404781730d7a02542a18115034a094401b80ca818f0af415d408f81ea) (q (ReplayFast.packedGroup 6 0x28603c833c813f01e455d409980f23362049c0792d4d024603c87a2810b01e43cd408380f20792040c0790f0d01fe03c839e80fb01e45f3407b80f2067a036c0790d8d019e03c867a80cb01e433a405b80f219ca02cc0790cd5010e03c8658807701e4323402780f2189a009c079004e00ec0048cd90026010a01dc02700b6002c28b85190a860304129803a804f00740cb802708b61502013c00b003a065c0088e73002a03dc117817702fa1574c2b40138022007400586bf0026065c2b7812d00ca016400a80f7045e05dcc2b833b01ae009c153405980160162032c00b1ce60166c0792210d4a08d4b3781928027016c009807d0102002c2a180bf024600ee78c821c8027004400e800b0026145c28c858b045208bc1de92e704b6185a009c05b007601e466c86bf00b6002c0098083030605dc0be913d00b205e4386405980f2002c10d8cd9060601940b782e2802708bc11a807a8023007402d800b03e607d40df822f00ce004411a969300b2003c009806d247601ee2a1851b026e10c4235406d80f2016c005801d03e607d4117805903660044172836b00ce08d4b498265022a010c2c58cd880b301e400880211f1e016c0d9800b003a07cc0fa822f05ca0dac01b807e8023016c0d981bd0022110402c94450271016603c801100b606cc220839a8023002403c839b00f2002c02d801d03e607d41178543026e1afc0eb81d500ce06fc11a805908d6483c2818cd909e640d48be917500223ed202dc01d00f2016c0058021317e07cc0fa8265045e019c03691830dea336404486bd10b20214975406d804262fc00581f303ea099402d806d022a162a036c07920e9019e830800f1c51016e0058021032e14d42f485f1035662fc14c823504d211f2026c0790735010e03c840a807b12a43ae93990b4e21ac5769502801b002c006801c804300dc01e802102b21b02010c07901561a5c1c3803d001609c401086fb05821c74031887b10f21b843d887bb0326088c026402186b6002c01087d2807f04f40a381a1033208bc173403d80f200fc1ad97a7007a007401b80ab0d2e016c37080430df6018e11682c104e249d443d88790f621eec026404386b6010c1a782c51c4e4b9a02dc0790e82002c00e80ab034e1bdc0c982230e8e1bec118823b08fa1a7c319835b2f8a018c43d86ef0f620d3c91982a90b0500f601e803f801200dc360403d807a0d6c00587d3006e086c35a87cd0d2e1bec3a38223032608b4370403d80f202ac004837318bd00b60bd8237274e0aaa00dc00b003a006c006c1970019006e00e800b028e0054004805b0a86006c09e82570a364c440be803d033a3684b849615038a00b41d6809f04d900f600d800b028e04f412b9311003a016c2a1803900120054bc2800b00f201fc01e839b075900f610d8233076a0f543c68ab70b49006e01e801d00b6150c01c8009001601e40a3801500fe0a1409e828100ee5e1400d913f1d72449c85f83d50bfe0b7c20985888037002c01e828500ee0a0400e8a0b027a002403c807f00b6150c01c8e7320b6051c00a839b043608cc00d803f00da039c13585f9090900fe3778ab70c31006e35f8543028e06640c081130a364c442ff86df02fa11340e28433003500f600e805b0a8600e4004800b00f2051c00a813d141601fc033978500f610b41dc81ab007a121436d86cf073617e422684330cb6045c01f96c880f7150c28d931102fa072a033c19d00ee05e43bd8431031607e202dc00b04a2016c0ce807722be278c0c5800b031e034415880c10322070a02dc445001604dc0a3823d263e0304074405380b6007200ac6e90029006e029865a802b005400581830dd60244172811104ce006c739874b00f60304033407b8016005437582e50016060400781c303ce0a52033c54303820a1422880b5027202dc26b401b80161bac0888267046a02440c086e30dae00540c1800f044e00e49c980fb09c20a143a581c511820d3c0ba918522ca42c48639031066e03bc08e40158122002c0c186eb022208d4133807900f606e41778e7300ce00e43a5801b002902460c1961280f7002c375811104ce08d417281810306089c01c939301f602dc14281b50e960a2c03d9075016a135c09c407bae7e002203cc00b036d014609e8112808f12cc2578510802707d40078012808b1aec12e8192802b459c22e8f62802708bc1de400981da002c03d80f9003a5dd40238009257e0244b52819504ee043400992eb00a256bc0f090950276098c16a40138d1a004c16a80452eaa05e406640138d0219e40488277021a04f4384816502b604543e297550b16071a004c19529ba4afc04896a504ee04340f980131e2a005411781150e26094c90480a52eaa10b466c80090a860d9418582011655011e03d801d2eea5a9402380130e26055a023c00b003a02440ca813d00f65dd434096a5020a5264ad7867901f2078413b810d264a0a1c022c5430299002e005801c80871bbc1b886c080831a84621400b8082010c01b80ab008200dc023800b2d4a1bba005c047008200dc3778079008a010402180d9006e1b041c081730d6a002c357924310f2024c81d803907761e3485181a90716146ca1786fa8127010401b86b50d5e0114021817300161d048b680390c0e124c490869f0b4e31848308e29214638da03cc041006e) (ReplayFast.packedGroup 6 0x36ac57280090b4a1c54398862b0d5a0e04920887b10161024005926f0d3200e4060985900e60bbc10483cd0af500ae005800300421b9c372816515ca36ac01580c12532514c03982ef0bf6015404980b900020072015c0210a92150c19640038016059c004803700061f9c3084029812a15b2001c00b0b4e054c0b286e502f200a400480370dce00ac39e858500421524954887b2566216c2c983ed001200dc001935b0f060074005822300421524954887724c621ec959802d0cda0adc9aa92e7007208f439f82490ec500b634d80210a924aa443c86ad012215dc03584a911b21cfa015c00b00421524954887b02f204ac0b283710eda162492c8039018207fa014c009004f00dc038861880330d5c09882f6802b00dc003c00b000e095400780a4800f001c007c1590011001e052800b001e020403d8699000e01b4054805b05821c040098067009a005400c802905524824013819300b2022c11683b121c206f483240298016019c09e80810aca001c036828d05264d5c2fd819300b202141168383075e1ee486b84a905d628d2013c00b0102001c054801300f6003c02680150032016c033827105b201b404182a902b648240b291b500b2022c11688bf068e0d147ed8f370b5603ac9a34019818202dc01c83d50032009c2a181bf004a03d41a040278016030409e8eb9227e481cb6e951b2f0a136401982ff2eaa0bac1474019801604bc0e081bb00623ae489f894d078200ca00ac00b004204f410a82c9009600bc5728afd03821ba41af400f8016001c05486a3027a003cb558203035a62a2007c00b000e0134033806d0026011412193fb00b1001e03d8019004200540078006803f318400e40078036001a00cc01501920082007c00b001e0074c07814f032e1a942fe823b046211f4086808c802b45b4007c015001e0dc4013400f803a002c1a782c5001e01949738125027a04348f6858b0241005600e929b00b5003e010803b001e002c28384d50d221a7434c802701020d3c35f81550036010c01684a700b1003e005803b0a8a141c26a800f002a1afc014801b008610fc2538fbb00b2047c01694350159003e00e929b014a00740058120800b018c3a380970e2900060de80090002075c2a180050016063c010804d288a00dc3d780a4800b0004004804d0002002c0eb8543031e00840f581f303ea06fc0d981bd001207540028561103e46541bd9445014a0174c1d943715d1001622c800b031e04dc117837b084a00142048141009a457c18194450156173c40c800f02d2011ca56852301aa3c5a007cfc11f7e38b4083816316190016283850d000a3f047df8e2d020e07b2002c505000a002c11784c1098e13140078f6b1e2e408ca4f8e6303f9003e01a84250016040c40394610f0a1dfc16c82e105ba207440980a51eca0134007806101d616c47b0400f811e4dd405983211ec2093479c40018a86000400481b3037e002c0fa81f3001e063c11e81f103a6376c2bf804904b201da007c00b03e607d4117800108b200240d981bf004200ac00c800f0092027c4e980c701ca123ca4f80c51f35003e00c80010056002c0f981f5045e003c004800b0042027c05f40198002002c0f981f5045e06fc00f80010d7a01f4004802b001606cc02489d30042005c0a580750e2607cc0fa822f00825d54a818019020213e203ec00b046208e423e401988b200240de81b3037e008404f8019091e11dc03e80b506e61eba03ed053229a37f405e4075801606f40d981bf0f5611f40d78231047e5904b558030805700440058137037a06cc0df802103ea07cc6db814f03d200ac0ad80170f8900ae35e822f0056021c11d835104b24cb484080ff00e60bba015c22f0b16031c27d4001801606fc0fa81f3045e0004151800b005608f40f882b30afe1aec11c402b8042005c00581370022056c3e24001801607cc0fa822f037e0a8c005818f013200440d981e903e607d41178021002e00240de81bf000205040f4800b010e457c0d782110056188c8318e55106100ae01581490442484c04f8feb20a644a486081fb21c5000600780010112242414b84be803f145c0a040138f3a028402d4001800206cc0df8089001605fc95b80210dba1b440128017003e1c4c0ba877300ea0ee400940758042002c00b815d02b61f1402681e8803f05fc36886dd0016008400b865b000206cc0df92b702ba056c01287a1064a0c740f481930f8a002c009c2b30a8500060448267001605fc95b80210dba1b440098001002e196ca6f801f25d601f416880d100ea10cc1fc82d2803f0f6c17682f505a6158c1fc801e80fb0224133800b02ba056c0bf865b29be0b440fb859907f2188a009c08902fe4adc009885925d5004e044800b02fe4adc0ae815b00421b4400b84fd09f2043c0e683fb01360722000c17f04ce1b4436e800b0042009400b865b29be0264044841502ba056c37391772302004c18187a105a20c7481790ef02c609343e2820b1f5e00e4248800080270094009407981324542009c0990012013404f91508023008400880130f11013e1c0837d009e152c03e400780f2001a064c079026900a603c8028809301e402440c580f2034a05fc07901b5022e03c808a803301e400c402380f2008a05dc0792ead02d603c819a815b01e411940ab80f20382052c0790159))) (q (ReplayFast.packedGroup 5 0x5c0048408802f0054008802108f200042a180390a0e124400b8649003645da00bc0150042002602990088003002400a81190022005c00e8099006e006403c800d0042000402b908b0dd20ec489440198022005c04c8009002a00843e38031252621e4401801901861abc00f91a108122b2c26e401f8016030c1f68217000e0fc405140198016002410d804c802f002c09b80c12f2e11140a38021002e08f416d8dda80130024008c037002215a400f9747003e003401180150042153435780110026006443d88790f621eec00580130a6615e438184c90e8e025c2b6401f82b2004401a8532802301bc008854080334d34010401180160034012870700222cc400c82c70176373436c813e8033004400f800b0e0e004459886a300321aec0c9865b005e4e7a00cc70700222cc400c802900721a8c00a86fd17c6010c34c860b07aa00ec104803d0cb60adc01f82fb0a0a0104b8f84ab040d00fe005800d002a006401480390e0e00445988be30d32182c1ea803b041200940b296a0807b0034012950e807737842be801325ae1f92008c03d001600ec00c8029240e12ec33f8039001a00942fe844f09d214bcbac80dd042e0044b3d8042807b002c01d80190052481c01c86a3001a0094ba3803f008e085c169804500221a641ea803d00264502023c00b097619fc00680250e0e037402381670772540c98884cf25620072023d619189e540a022c00b05a6010e02080370b3901062488020807f5d1c026803b80460032017c00b0256416c3d24029aa8a002c29e8449001a009425d8227139e5b6ca81401980160952008c0150042153c2a6879f183a337402786952585003601b80110016051c028800b003a04a4095847d00520064282800d01fa0082014c01d0032141400581370042004410281990256050a003c0070e2a1f3c0144019803a00bc0088019001a0084003803b0a92186400480708077002c8be8519007d00be017802d00320034003802108f21874397915500761ddc797856880770e44061873e806b0dc42b34033800e17dc0514031800e1d8c39885150a6500be003805300160034008802f007211140a380070042153435780190e3e21e44018031095e138c1f684848063002c30c8181036209dc038402f801a0084003802d2012006430c8071001a002200cc02f0022002c0c0803f00320d5c6d5809d0c2d00be00e8011001a0004003802108e600bc018915303a207540eb9059230640c47d8854d2942017c7ea4031800e0dec1c094050e6100be2a49182801b0034008402d80a6001a015c00b024a0432001c015001600ac00186e702ce05e40b285a7006e) (q (ReplayFast.packedGroup 3 0x840098031000a15e438180630e8e025c0034005801600840098015001200c4008983b10ee498c37b977d0efa00143ba40118016005401086490da61374955869904aa1672004c01500220e0400880370012005c00c80330acd00661b88010802f04e401340098022003409c8003006e00240058001034e00543d980210a924a4c43d87b106e2159c3b68ab70072092ca32818e8023002c010803702721cc400a8011006e00b2008c5490e7a1ce439a80010b9e206401881a70a0214cc35680950d3a50a4084827c801304e40534001806e000401c8011002a0084004872f0ad2014c55b4009800200e400880150042) (ReplayFast.packedGroup 2 0x78037001600240008003034e00141a782c505f202c4973807f1c5500160018009001a00041578005003a002c12a86bd14160a6c37497851b561292002c00b04aa03040f88ddb0479000e00480010d7a05440048001001a000c002975f0a32145c01580af00d1001600580150dee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36978 : (runProg 6 (evenMask 217) (s36978,get4 s36978 0) p36978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h40 h46 h64 h78 h86 h87 h96 h104 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36978 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7197,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z4925 u15 15) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,Z5504,Z1799,Z1799⟩,⟨Z2753,Z6178,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z170 68),Z3954,(R Z7441 u111 111),(R u68 Z170 68)⟩,⟨(R u86 Z1105 86),(R Z5032 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2016,Z5659,Z2016,Z2016⟩,⟨(R u121 Z2938 121),(R Z6434 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,Z4375,Z7641,Z387⟩,⟨(R Z1340 u94 94),(R Z5281 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2240 u111 111),Z5749,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4563 u106 106) u112 112),(R (R Z7849 u46 46) u111 111),(R u68 Z590 68)⟩,⟨(R u32 Z1557 32),Z5391,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2602,(R Z5845 u112 112),Z2602,Z2602⟩,⟨Z3425,(R Z6942 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7264 u64 64),(R u65 Z26 65)⟩,⟨Z914,(R Z4952 u15 15),Z914,Z914⟩,⟨(R u4 Z1833 4),(R Z5535 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6246,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4220 u87 87),Z7472,(R u65 Z213 65)⟩,⟨Z1151,(R Z5056 u15 15),Z1151,Z1151⟩,⟨(R u40 Z2052 40),Z5678,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6498,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z450,Z4402,(R (R Z7686 u64 64) u111 111),Z450⟩,⟨Z1372,(R Z5306 u87 87),Z1372,Z1372⟩,⟨(R Z2316 u46 46),(R (R Z5773 u106 106) u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3235 u64 64),Z6779,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4607,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5417,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2661,Z5960,Z2661,Z2661⟩,⟨Z3495,(R Z7013 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R Z7328 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z968 u87 87),(R Z4991 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u53 Z1888 53),Z5553,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2846 117),Z6314,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4268,(R Z7536 u111 111),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u57 Z1248 57),(R (R Z5225 u87 87) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,Z5698,Z2140,Z2140⟩,⟨(R u121 Z3036 121),(R Z6599 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4480,(R Z7773 u111 111),(R Z519 u15 15)⟩,⟨Z1394,(R Z5333 u112 112),Z1394,Z1394⟩,⟨(R u78 Z2394 78),(R Z5796 u112 112),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3321,(R Z6826 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z696 78),(R Z4660 u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1692 65),Z5449,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2701 124),(R Z6026 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3581,(R Z7065 u111 111),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R Z7408 u111 111),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R Z5011 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1955,Z5572,Z1955,Z1955⟩,⟨(R Z2911 u104 104),Z6350,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z339 4),Z4312,(R Z7601 u46 46),(R u4 Z339 4)⟩,⟨(R u30 Z1300 30),(R Z5256 u87 87),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2209,Z5723,Z2209,Z2209⟩,⟨(R u124 Z3093 124),(R Z6676 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4521,Z7810,(R u4 Z554 4)⟩,⟨(R u30 Z1455 30),Z5365,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5821 u112 112),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3376,(R Z6881 u111 111),Z3376,Z3376⟩⟩,⟨⟨(R Z753 u111 111),Z4704,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1750,Z5475,Z1750,Z1750⟩,⟨(R u53 Z2736 53),Z6114,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3647,(R Z7117 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,Z7220,(R u1 Z10 1)⟩,⟨Z864,(R (R Z4935 u15 15) u87 87),Z864,Z864⟩,⟨Z1808,(R Z5522 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2758 53),Z6202,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4088 u15 15),(R Z7457 u46 46),(R u68 Z174 68)⟩,⟨(R u86 Z1118 86),(R (R Z5037 u15 15) u112 112),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2026 u104 104),(R Z5664 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2942 121),(R Z6446 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4382 u106 106),(R Z7657 u111 111),(R u1 Z404 1)⟩,⟨Z1347,(R Z5288 u87 87),Z1347,Z1347⟩,⟨Z2249,(R Z5757 u106 106),Z2249,Z2249⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6736,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z619,(R Z4573 u106 106),Z619,Z619⟩,⟨Z1564,(R Z5397 u112 112),Z1564,Z1564⟩,⟨Z2608,(R Z5852 u112 112),Z2608,Z2608⟩,⟨Z3441,Z6964,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R Z7283 u46 46),(R u65 Z30 65)⟩,⟨Z928,(R Z4962 u15 15),Z928,Z928⟩,⟨(R u4 Z1838 4),Z5540,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z6274,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,(R Z4246 u87 87),Z7481,Z225⟩,⟨Z1182,(R (R Z5201 u87 87) u112 112),Z1182,Z1182⟩,⟨Z2083,Z5682,Z2083,Z2083⟩,⟨(R u121 Z2981 121),(R Z6518 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z464,Z4408,(R Z7702 u111 111),Z464⟩,⟨Z1377,Z5315,Z1377,Z1377⟩,⟨Z2321,(R Z5779 u106 106),Z2321,Z2321⟩,⟨(R Z3258 u111 111),Z6785,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z640,(R Z4624 u112 112),Z640,Z640⟩,⟨(R u32 Z1611 32),(R Z5424 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2667,Z5974,Z2667,Z2667⟩,⟨Z3503,(R Z7027 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R Z7349 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4995 u15 15) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),Z5558,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u40 Z2878 40),Z6322,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z304,(R Z4288 u112 112),(R (R Z7565 u64 64) u111 111),Z304⟩,⟨(R u121 Z1270 121),(R Z5229 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2156,Z5704,Z2156,Z2156⟩,⟨(R u121 Z3040 121),(R Z6614 u46 46),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z531,Z4490,(R Z7781 u64 64),Z531⟩,⟨(R Z1418 u60 60),Z5338,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2404,(R Z5801 u112 112),Z2404,Z2404⟩,⟨Z3337,(R Z6838 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4673,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5457 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 Z2709 124),Z6044,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3596,Z7071,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R Z7419 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R (R Z5016 u15 15) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1972 u104 104),Z5577,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2921 57),Z6382,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4328,(R Z7623 u46 46),(R u4 Z346 4)⟩,⟨Z1312,(R Z5260 u87 87),Z1312,Z1312⟩,⟨Z2215,Z5730,Z2215,Z2215⟩,⟨(R u124 Z3097 124),(R Z6686 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4533,(R Z7823 u46 46),(R u4 Z561 4)⟩,⟨(R Z1496 u94 94),Z5372,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5826,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3384,Z6904,Z3384,Z3384⟩⟩,⟨⟨(R Z757 u111 111),Z4713,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1763 u106 106),(R Z5481 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2740 117),Z6134,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3675,(R Z7141 u46 46),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,(R Z7234 u46 46),(R u1 Z14 1)⟩,⟨(R Z890 u22 22),(R Z4940 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1816,Z5526,Z1816,Z1816⟩,⟨(R u117 Z2781 117),(R Z6222 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4113 u15 15),Z7463,(R u1 Z186 1)⟩,⟨(R u86 Z1125 86),(R Z5043 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u40 Z2032 40),(R Z5668 u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2946,Z6462,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),Z4390,Z7665,(R u65 Z422 65)⟩,⟨Z1361,(R (R Z5294 u87 87) u112 112),Z1361,Z1361⟩,⟨(R Z2266 u60 60),(R Z5763 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3205,(R Z6745 u111 111),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z626 78),(R Z4584 u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1591,(R Z5402 u112 112),Z1591,Z1591⟩,⟨Z2623,Z5859,Z2623,Z2623⟩,⟨Z3469,(R Z6978 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R (R Z7289 u46 46) u64 64),(R u65 Z34 65)⟩,⟨Z941,(R Z4968 u15 15),Z941,Z941⟩,⟨(R u68 Z1859 68),(R (R Z5544 u106 106) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z6290 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4252 u87 87),(R (R Z7485 u46 46) u64 64),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1221 86),(R Z5210 u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u57 Z2100 57),(R Z5687 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3012 57),(R Z6530 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4416,(R Z7715 u111 111),(R u78 Z478 78)⟩,⟨Z1386,Z5323,Z1386,Z1386⟩,⟨(R Z2342 u111 111),(R Z5785 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3263 u111 111),Z6791,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z680 78),Z4636,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5429,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R Z2691 u60 60),Z5994,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3540,(R (R Z7033 u46 46) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,(R Z7366 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z5000 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z5562,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2896,(R Z6334 u46 46),Z2896,Z2896⟩⟩,⟨⟨Z322,Z4293,(R Z7575 u111 111),Z322⟩,⟨(R u121 Z1277 121),(R Z5234 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2161 u46 46),(R Z5712 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3085 124),(R Z6628 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z540,Z4499,(R (R Z7791 u46 46) u111 111),Z540⟩,⟨(R u124 Z1429 124),Z5354,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2412,Z5809,Z2412,Z2412⟩,⟨Z3352,(R Z6855 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z734,Z4688,Z734,Z734⟩,⟨Z1723,(R Z5465 u106 106),Z1723,Z1723⟩,⟨(R u53 Z2722 53),Z6074,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3619,(R Z7078 u46 46),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,Z7425,(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z5021 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1976 u104 104),Z5583,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2930 121),(R Z6400 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4354,(R (R Z7629 u46 46) u64 64),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1328,(R Z5266 u87 87),Z1328,Z1328⟩,⟨Z2224,(R Z5734 u112 112),Z2224,Z2224⟩,⟨(R u124 Z3101 124),(R Z6694 u46 46),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4546,(R (R Z7829 u46 46) u64 64),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5378 u106 106),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5831,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,(R Z6928 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4718,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1782,(R Z5488 u112 112),Z1782,Z1782⟩,⟨(R u117 Z2744 117),(R Z6154 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3690,Z7165,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7245 u111 111),(R u1 Z18 1)⟩,⟨Z899,(R (R Z4945 u15 15) u112 112),Z899,Z899⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5531,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2785 117),Z6234,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4190 u87 87),(R Z7467 u64 64),(R u65 Z206 65)⟩,⟨Z1135,(R Z5049 u15 15),Z1135,Z1135⟩,⟨(R u40 Z2045 40),(R Z5673 u112 112),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u57 Z2954 57),(R Z6489 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4395 u112 112),(R Z7679 u111 111),(R u65 Z430 65)⟩,⟨Z1367,(R Z5301 u87 87),Z1367,Z1367⟩,⟨(R u124 Z2278 124),(R (R Z5768 u106 106) u112 112),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3211,(R Z6763 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z631 78),Z4600,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5410,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2649,Z5868,Z2649,Z2649⟩,⟨Z3475,Z7002,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3792,Z7299,(R u4 (R u1 Z39 1) 4)⟩,⟨Z958,(R Z4974 u15 15),Z958,Z958⟩,⟨Z1871,(R Z5549 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2834 117),Z6302,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4260,Z7501,(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),(R Z5220 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z5692 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6588 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z514 u15 15),Z4472,(R (R Z7727 u46 46) u111 111),(R Z514 u15 15)⟩,⟨Z1390,Z5329,Z1390,Z1390⟩,⟨(R Z2347 u111 111),Z5791,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u124 Z3301 124),(R Z6815 u111 111),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4652 u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1659,Z5445,Z1659,Z1659⟩,⟨(R u124 Z2697 124),(R Z6014 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3574,Z7038,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3840,(R (R Z7394 u46 46) u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R (R Z5005 u15 15) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R Z5567 u112 112),Z1924,Z1924⟩,⟨Z2907,Z6342,Z2907,Z2907⟩⟩,⟨⟨(R Z332 u87 87),Z4306,(R Z7584 u46 46),(R Z332 u87 87)⟩,⟨Z1288,(R Z5250 u87 87),Z1288,Z1288⟩,⟨Z2195,Z5717,Z2195,Z2195⟩,⟨(R u124 Z3089 124),(R Z6644 u111 111),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z545,Z4511,(R Z7799 u46 46),Z545⟩,⟨(R Z1441 u96 96),Z5358,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u40 Z2459 40),Z5816,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3359,(R Z6874 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z742,Z4695,Z742,Z742⟩,⟨Z1735,(R Z5471 u106 106),Z1735,Z1735⟩,⟨(R u53 Z2728 53),(R Z6098 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3641,(R Z7091 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R Z7433 u64 64),(R u68 Z166 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5028 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u40 Z1984 40),Z5655,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u121 Z2934 121),Z6416,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4366,Z7636,(R u68 Z371 68)⟩,⟨(R Z1336 u94 94),(R (R Z5273 u87 87) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2236 u111 111),Z5742,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3105,(R Z6702 u111 111),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z583 68),(R Z4556 u106 106),(R (R Z7845 u46 46) u64 64),(R u68 Z583 68)⟩,⟨(R u30 (R (R Z1525 u14 14) u22 22) 30),(R Z5383 u112 112),(R u30 (R (R Z1525 u14 14) u22 22) 30),(R u30 (R (R Z1525 u14 14) u22 22) 30)⟩,⟨Z2582,(R Z5839 u112 112),Z2582,Z2582⟩,⟨Z3418,Z6935,Z3418,Z3418⟩⟩,⟨⟨Z811,Z4731,Z811,Z811⟩,⟨Z1792,(R Z5493 u112 112),Z1792,Z1792⟩,⟨(R u117 Z2749 117),(R Z6166 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3707,(R Z7172 u64 64),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7199 u111 111),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4929 u15 15) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,Z5505,Z1802,Z1802⟩,⟨(R u53 Z2754 53),Z6182,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3959,Z7442,(R u68 Z171 68)⟩,⟨(R u86 Z1108 86),(R Z5034 u15 15),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2022,Z5661,Z2022,Z2022⟩,⟨(R u121 Z2939 121),(R Z6438 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4376,(R Z7642 u64 64),(R u1 Z389 1)⟩,⟨Z1341,(R Z5283 u87 87),Z1341,Z1341⟩,⟨(R Z2241 u111 111),Z5752,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6716,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4564 u106 106) u112 112),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u68 Z592 68)⟩,⟨(R u32 Z1558 32),Z5393,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2605,(R Z5846 u112 112),Z2605,Z2605⟩,⟨Z3427,(R Z6943 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7269 u111 111),(R u65 Z27 65)⟩,⟨Z917,(R Z4954 u15 15),Z917,Z917⟩,⟨(R u4 Z1834 4),Z5536,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2807 53),Z6258,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4228 u87 87) u112 112),(R Z7473 u64 64),(R u65 Z214 65)⟩,⟨Z1153,(R Z5194 u87 87),Z1153,Z1153⟩,⟨(R u40 Z2053 40),Z5679,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6502,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z456,Z4404,(R Z7687 u64 64),Z456⟩,⟨Z1373,(R Z5308 u87 87),Z1373,Z1373⟩,⟨(R Z2318 u46 46),(R Z5775 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3237,Z6780,Z3237,Z3237⟩⟩,⟨⟨Z637,Z4608,Z637,Z637⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5419,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2663,Z5962,Z2663,Z2663⟩,⟨Z3498,(R Z7015 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3806,Z7332,Z88⟩,⟨(R Z969 u87 87),(R (R Z4992 u15 15) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u53 Z1891 53),Z5554,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2857 u87 87),Z6316,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨Z281,Z4272,(R Z7538 u64 64),Z281⟩,⟨(R u57 Z1250 57),(R Z5226 u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2145,Z5700,Z2145,Z2145⟩,⟨(R u121 Z3037 121),(R Z6600 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z525,Z4484,(R Z7775 u64 64),Z525⟩,⟨(R u32 Z1395 32),Z5334,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5797 u112 112),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3323,(R Z6828 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4666 u112 112),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1694 65),Z5450,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2703 124),(R Z6028 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3585,Z7068,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R Z7410 u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R Z5013 u15 15) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1967,Z5573,Z1967,Z1967⟩,⟨(R u57 Z2914 57),Z6358,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4314,(R Z7602 u111 111),(R u4 Z340 4)⟩,⟨Z1302,(R Z5257 u87 87),Z1302,Z1302⟩,⟨Z2210,Z5724,Z2210,Z2210⟩,⟨(R u124 Z3094 124),(R Z6678 u111 111),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4524,(R (R Z7812 u46 46) u111 111),(R u4 Z555 4)⟩,⟨Z1473,(R Z5366 u112 112),Z1473,Z1473⟩,⟨Z2507,(R Z5822 u112 112),Z2507,Z2507⟩,⟨Z3378,(R (R Z6882 u64 64) u111 111),Z3378,Z3378⟩⟩,⟨⟨(R Z754 u111 111),Z4705,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1760 u106 106),Z5476,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2737 117),Z6118,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3651,Z7123,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R Z7223 u46 46),(R u1 Z11 1)⟩,⟨Z873,(R (R Z4936 u15 15) u87 87),Z873,Z873⟩,⟨Z1813,Z5523,Z1813,Z1813⟩,⟨(R u53 Z2759 53),Z6206,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z175,(R (R Z4096 u15 15) u112 112),(R Z7458 u111 111),Z175⟩,⟨(R u86 Z1121 86),(R (R Z5038 u15 15) u112 112),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5665 u106 106) u112 112),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2943 121),(R Z6448 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4384 u106 106),(R Z7659 u64 64),(R u65 Z415 65)⟩,⟨Z1349,(R Z5290 u87 87),Z1349,Z1349⟩,⟨Z2253,(R Z5759 u106 106),Z2253,Z2253⟩,⟨Z3158,Z6740,Z3158,Z3158⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4574 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1566,(R Z5398 u112 112),Z1566,Z1566⟩,⟨Z2610,Z5853,Z2610,Z2610⟩,⟨Z3443,(R Z6968 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,Z7285,(R u65 Z31 65)⟩,⟨Z930,(R Z4964 u15 15),Z930,Z930⟩,⟨(R u68 Z1848 68),Z5541,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),(R Z6278 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R Z4248 u87 87),(R Z7482 u64 64),Z228⟩,⟨(R u32 Z1187 32),(R Z5204 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2086 57),Z5683,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2999,(R Z6522 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R Z466 u14 14),Z4413,Z7703,(R Z466 u14 14)⟩,⟨Z1379,Z5316,Z1379,Z1379⟩,⟨Z2326,(R Z5781 u106 106),Z2326,Z2326⟩,⟨Z3259,Z6786,Z3259,Z3259⟩⟩,⟨⟨Z641,Z4628,Z641,Z641⟩,⟨(R u32 Z1612 32),Z5425,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2669,Z5978,Z2669,Z2669⟩,⟨Z3505,(R Z7028 u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R Z7350 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R Z4996 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R Z5559 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),Z6324,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z307 u15 15),Z4290,Z7567,(R Z307 u15 15)⟩,⟨(R u121 Z1271 121),(R Z5230 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2157 u46 46),Z5707,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3041 121),(R Z6618 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z532,Z4493,(R Z7787 u46 46),Z532⟩,⟨Z1422,Z5339,Z1422,Z1422⟩,⟨Z2406,Z5805,Z2406,Z2406⟩,⟨Z3339,Z6851,Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4679,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1706,Z5458,Z1706,Z1706⟩,⟨(R u124 Z2710 124),Z6050,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3601,Z7074,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R Z7420 u111 111),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R (R Z5017 u15 15) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1973 u104 104),Z5579,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2926 57),(R Z6386 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4332 u106 106),(R Z7624 u111 111),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1316,(R (R Z5261 u87 87) u112 112),Z1316,Z1316⟩,⟨Z2217,Z5731,Z2217,Z2217⟩,⟨(R u124 Z3098 124),(R Z6688 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4536,(R Z7824 u111 111),(R u4 Z563 4)⟩,⟨(R Z1497 u94 94),(R Z5374 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5827,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R Z6914 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z758,Z4714,Z758,Z758⟩,⟨(R Z1764 u106 106),Z5482,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2741 117),Z6138,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3677,(R Z7142 u111 111),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7235 u111 111),(R u1 Z15 1)⟩,⟨(R u86 Z891 86),(R Z4941 u15 15),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1817,Z5527,Z1817,Z1817⟩,⟨(R u117 Z2782 117),(R Z6224 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4114 u15 15),(R Z7464 u46 46),(R u1 Z192 1)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5045 u15 15),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u40 Z2033 40),(R Z5670 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u57 Z2951 57),Z6474,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4392,(R Z7666 u64 64),(R u65 Z424 65)⟩,⟨Z1363,(R (R Z5296 u87 87) u112 112),Z1363,Z1363⟩,⟨(R Z2267 u60 60),(R Z5764 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3206 u94 94),(R Z6747 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4588 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1592,Z5406,Z1592,Z1592⟩,⟨Z2634,Z5862,Z2634,Z2634⟩,⟨Z3470,(R Z6981 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,(R Z7290 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z945,(R Z4970 u15 15),Z945,Z945⟩,⟨(R u68 Z1860 68),(R Z5545 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),Z6294,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4254,(R Z7486 u111 111),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1224 86),(R Z5211 u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u57 Z2102 57),(R Z5688 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3013 57),(R Z6532 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4418,(R Z7723 u46 46),(R Z490 u106 106)⟩,⟨Z1387,Z5325,Z1387,Z1387⟩,⟨(R Z2344 u111 111),(R Z5788 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u124 Z3291 124),(R Z6792 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4644,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5430,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2692 u60 60),Z5998,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3543,(R Z7034 u111 111),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,(R Z7367 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R Z5001 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z5564,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2900,(R Z6336 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R Z328 u87 87),Z4296,Z7576,(R Z328 u87 87)⟩,⟨(R u121 Z1279 121),(R Z5247 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u46 46),(R Z5713 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3086 124),Z6634,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z541,Z4500,(R (R Z7793 u46 46) u64 64),Z541⟩,⟨(R u124 Z1430 124),Z5355,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2413,Z5810,Z2413,Z2413⟩,⟨Z3353,(R Z6859 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z736,Z4690,Z736,Z736⟩,⟨Z1726,(R (R Z5466 u106 106) u112 112),Z1726,Z1726⟩,⟨(R u53 Z2724 53),(R Z6086 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,(R Z7079 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,Z7429,(R u68 Z162 68)⟩,⟨(R u53 Z1039 53),(R (R Z5022 u15 15) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1977,Z5586,Z1977,Z1977⟩,⟨(R u121 Z2931 121),Z6402,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4355,(R (R Z7631 u64 64) u111 111),(R u68 Z361 68)⟩,⟨Z1329,(R Z5267 u87 87),Z1329,Z1329⟩,⟨Z2225,(R Z5736 u112 112),Z2225,Z2225⟩,⟨(R u124 Z3102 124),(R (R Z6697 u46 46) u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4548,(R Z7830 u111 111),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5380 u106 106),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2560,Z5833,Z2560,Z2560⟩,⟨Z3413,(R Z6931 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z785 78),Z4719,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1787,(R Z5489 u112 112),Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R Z6158 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3691,(R (R Z7167 u46 46) u111 111),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7246,(R u65 Z22 65)⟩,⟨(R u86 Z901 86),(R Z4948 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1827 4),(R Z5532 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6236,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4198 u87 87),Z7469,(R u65 Z207 65)⟩,⟨Z1141,(R Z5050 u15 15),Z1141,Z1141⟩,⟨(R u40 Z2046 40),Z5674,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u57 Z2955 57),(R Z6490 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4396 u112 112),(R Z7681 u64 64),(R u65 Z431 65)⟩,⟨Z1368,(R Z5302 u87 87),Z1368,Z1368⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5769 u106 106) u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3232 u64 64),Z6764,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4601,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5411,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2658,Z5871,Z2658,Z2658⟩,⟨Z3489,(R Z7006 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3793,Z7302,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z964 u87 87),(R Z4975 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1874 53),(R Z5550 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2835 117),Z6304,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4265,(R Z7511 u64 64),(R u86 Z264 86)⟩,⟨(R u57 Z1242 57),(R Z5221 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z5694,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6590 u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4473 u106 106),(R (R Z7729 u46 46) u64 64),(R Z515 u15 15)⟩,⟨Z1391,(R Z5330 u106 106),Z1391,Z1391⟩,⟨Z2382,Z5792,Z2382,Z2382⟩,⟨(R (R Z3314 u96 96) u112 112),Z6818,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4653 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1663 1),Z5446,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2698,(R Z6018 u111 111),Z2698,Z2698⟩,⟨Z3575,Z7042,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3841,(R (R Z7396 u64 64) u111 111),(R u4 Z146 4)⟩,⟨(R u68 Z1002 68),(R Z5007 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u40 Z1925 40),(R Z5568 u112 112),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2908 u104 104),Z6344,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z333 u87 87),Z4307,(R Z7585 u111 111),(R Z333 u87 87)⟩,⟨(R u30 Z1289 30),(R (R Z5251 u87 87) u112 112),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2196,(R Z5718 u112 112),Z2196,Z2196⟩,⟨(R u124 Z3090 124),Z6646,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z546,Z4512,(R Z7800 u111 111),Z546⟩,⟨Z1447,Z5359,Z1447,Z1447⟩,⟨Z2461,(R Z5817 u112 112),Z2461,Z2461⟩,⟨Z3372,(R Z6875 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z743,Z4696,Z743,Z743⟩,⟨Z1736,(R Z5472 u106 106),Z1736,Z1736⟩,⟨(R u53 Z2729 53),(R Z6100 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3642,Z7098,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,Z7435,(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R (R Z5029 u15 15) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 Z1986 40),(R Z5656 u112 112),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u121 Z2935 121),Z6418,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4368,Z7638,(R u68 Z372 68)⟩,⟨(R Z1337 u94 94),(R (R Z5275 u87 87) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2237 u111 111),Z5743,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6704 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4560 u106 106),(R Z7846 u111 111),(R u68 Z586 68)⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨Z2584,(R Z5841 u112 112),Z2584,Z2584⟩,⟨Z3420,Z6938,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1793,Z5495,Z1793,Z1793⟩,⟨(R u117 Z2750 117),(R Z6168 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3710,(R Z7184 u46 46),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,(R Z7201 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4930 u15 15) u87 87) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,Z5508,Z1803,Z1803⟩,⟨(R u53 Z2755 53),Z6190,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4058 u15 15),(R Z7443 u64 64),(R u68 Z172 68)⟩,⟨(R u86 Z1114 86),(R Z5035 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5662,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2940 121),(R Z6440 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4378,Z7655,(R u1 Z392 1)⟩,⟨Z1343,(R Z5284 u87 87),Z1343,Z1343⟩,⟨Z2242,(R (R Z5754 u106 106) u112 112),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6730 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,(R Z4567 u106 106),(R (R Z7851 u46 46) u64 64),Z599⟩,⟨(R u32 Z1560 32),Z5395,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2606,(R Z5848 u112 112),Z2606,Z2606⟩,⟨Z3428,(R Z6945 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R Z7274 u46 46),(R u65 Z28 65)⟩,⟨Z924,(R (R Z4959 u15 15) u112 112),Z924,Z924⟩,⟨(R u40 (R u4 Z1836 4) 40),Z5537,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u53 Z2808 53),Z6262,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4238 u87 87),(R Z7479 u46 46),(R u65 Z218 65)⟩,⟨Z1154,(R Z5196 u87 87),Z1154,Z1154⟩,⟨(R u40 Z2055 40),(R Z5680 u112 112),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u121 Z2977 121),Z6506,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4406,Z7700,(R Z461 u14 14)⟩,⟨Z1374,(R Z5309 u87 87),Z1374,Z1374⟩,⟨(R Z2319 u46 46),(R Z5777 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3244,Z6781,Z3244,Z3244⟩⟩,⟨⟨Z638,Z4616,Z638,Z638⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5421 u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2665,Z5970,Z2665,Z2665⟩,⟨Z3500,(R Z7018 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R Z7339 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R Z4993 u15 15),Z970,Z970⟩,⟨(R u117 Z1900 117),Z5555,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2859,Z6318,Z2859,Z2859⟩⟩,⟨⟨(R Z302 u15 15),(R Z4275 u106 106),(R Z7558 u111 111),(R Z302 u15 15)⟩,⟨(R u121 Z1265 121),(R Z5227 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z5701,Z2151,Z2151⟩,⟨(R u121 Z3038 121),Z6602,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z526,(R Z4488 u112 112),(R Z7778 u46 46),Z526⟩,⟨(R u32 Z1399 32),Z5335,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2402,(R Z5798 u112 112),Z2402,Z2402⟩,⟨Z3331,(R Z6835 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4668 u112 112),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1698 65),Z5452,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2706 124),Z6038,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3586,Z7069,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,Z7414,(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5014 u15 15) u106 106) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,Z5575,Z1968,Z1968⟩,⟨(R u57 Z2916 57),Z6370,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4316,(R Z7604 u64 64),(R u40 (R u4 Z341 4) 40)⟩,⟨(R u30 Z1305 30),(R (R Z5258 u87 87) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2212,(R Z5725 u112 112),Z2212,Z2212⟩,⟨(R u124 Z3095 124),(R Z6680 u111 111),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4528 u112 112),(R (R Z7814 u46 46) u64 64),(R u4 Z557 4)⟩,⟨Z1485,Z5369,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5823,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,(R Z6898 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R Z755 u111 111),Z4706,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1761,Z5479,Z1761,Z1761⟩,⟨(R u117 Z2738 117),Z6122,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3671,(R Z7124 u46 46),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R Z7224 u111 111),(R u1 Z12 1)⟩,⟨(R Z885 u22 22),(R Z4937 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1814,Z5524,Z1814,Z1814⟩,⟨(R u53 Z2761 53),Z6214,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4106 u15 15),(R Z7460 u64 64),(R u1 Z176 1)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5040 u15 15) u112 112),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5666 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2944 121),Z6450,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4386,Z7662,(R u65 Z418 65)⟩,⟨Z1355,(R Z5291 u87 87),Z1355,Z1355⟩,⟨Z2255,(R Z5760 u106 106),Z2255,Z2255⟩,⟨(R (R Z3179 u46 46) u64 64),Z6743,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4575 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1568,(R Z5399 u112 112),Z1568,Z1568⟩,⟨Z2611,Z5856,Z2611,Z2611⟩,⟨Z3445,(R Z6970 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R Z7286 u64 64),(R u65 Z32 65)⟩,⟨Z935,(R Z4965 u15 15),Z935,Z935⟩,⟨(R u68 Z1853 68),(R Z5542 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2818 53),(R Z6284 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4250 u87 87),(R (R Z7483 u46 46) u111 111),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1191 32),(R Z5206 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2089 57),Z5685,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3010 57),(R Z6524 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z469,Z4414,(R Z7704 u64 64),Z469⟩,⟨Z1381,Z5319,Z1381,Z1381⟩,⟨Z2328,(R Z5782 u106 106),Z2328,Z2328⟩,⟨(R Z3260 u111 111),Z6788,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z651,Z4629,Z651,Z651⟩,⟨(R u32 Z1614 32),Z5426,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2673,Z5982,Z2673,Z2673⟩,⟨Z3538,(R Z7030 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R Z7352 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R Z4997 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z5560,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2890,Z6330,Z2890,Z2890⟩⟩,⟨⟨Z309,Z4291,Z7569,Z309⟩,⟨(R u121 Z1274 121),(R Z5231 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2158 u46 46),(R Z5709 u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3083 124),Z6622,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z535,Z4494,(R Z7788 u111 111),Z535⟩,⟨Z1423,Z5352,Z1423,Z1423⟩,⟨Z2407,Z5806,Z2407,Z2407⟩,⟨Z3341,(R Z6852 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z732,Z4680,Z732,Z732⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨Z2715,Z6066,Z2715,Z2715⟩,⟨Z3613,Z7075,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3877,(R Z7422 u64 64),(R u68 Z159 68)⟩,⟨Z1023,(R (R Z5019 u15 15) u106 106),Z1023,Z1023⟩,⟨(R Z1974 u104 104),Z5580,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2928 57),Z6394,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4340,Z7625,(R u4 Z351 4)⟩,⟨Z1317,(R Z5263 u87 87),Z1317,Z1317⟩,⟨Z2219,(R Z5732 u112 112),Z2219,Z2219⟩,⟨(R u124 Z3099 124),(R (R Z6690 u46 46) u111 111),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4538,(R Z7826 u64 64),(R u4 Z564 4)⟩,⟨(R Z1498 u94 94),(R (R Z5375 u106 106) u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5828,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R Z6916 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u32 Z777 32),Z4715,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨(R u117 Z2742 117),Z6142,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3684,(R Z7144 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R Z7237 u64 64),(R u1 Z16 1)⟩,⟨(R u86 Z895 86),(R (R Z4942 u15 15) u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1818,Z5528,Z1818,Z1818⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6226,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4115 u15 15),(R Z7465 u111 111),(R u1 Z193 1)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5046 u15 15),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u40 Z2038 40),(R Z5671 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u57 Z2952 57),(R Z6478 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4393 u112 112),(R Z7672 u64 64),(R u65 Z427 65)⟩,⟨Z1364,(R (R Z5297 u87 87) u112 112),Z1364,Z1364⟩,⟨(R Z2268 u60 60),(R Z5766 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3208 u94 94),Z6752,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u78 Z628 78),Z4592,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1595,Z5407,Z1595,Z1595⟩,⟨Z2635,Z5864,Z2635,Z2635⟩,⟨Z3471,(R Z6988 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R (R Z7291 u64 64) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z947,(R Z4971 u15 15),Z947,Z947⟩,⟨(R u68 Z1864 68),(R Z5546 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),Z6298,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u86 Z257 86),Z4256,(R (R Z7487 u64 64) u111 111),(R u86 Z257 86)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5215 u87 87) u112 112),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),(R Z5689 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3014 57),Z6570,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z493,Z4419,(R Z7724 u111 111),Z493⟩,⟨Z1388,Z5326,Z1388,Z1388⟩,⟨(R Z2345 u111 111),(R Z5789 u112 112),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3292,Z6806,Z3292,Z3292⟩⟩,⟨⟨(R u78 Z683 78),Z4648,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1623 32),Z5443,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2693,Z6002,Z2693,Z2693⟩,⟨Z3550,(R (R Z7035 u64 64) u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3837,(R Z7369 u64 64),(R u4 Z143 4)⟩,⟨(R u4 Z989 4),(R Z5003 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5565,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2903,(R Z6338 u111 111),Z2903,Z2903⟩⟩,⟨⟨Z329,Z4298,(R Z7577 u64 64),Z329⟩,⟨(R u121 Z1280 121),(R (R Z5248 u87 87) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z5715 u106 106),Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R Z6638 u46 46),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z543,Z4506,(R (R Z7795 u64 64) u111 111),Z543⟩,⟨(R u124 Z1435 124),(R Z5356 u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2415,Z5812,Z2415,Z2415⟩,⟨Z3355,(R Z6860 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z737,Z4692,Z737,Z737⟩,⟨Z1729,(R Z5467 u106 106),Z1729,Z1729⟩,⟨(R u53 Z2725 53),(R Z6090 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3627,Z7080,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R Z7430 u46 46),(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5025 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u40 Z1981 40),(R Z5653 u106 106),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u121 Z2932 121),Z6406,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4362,Z7634,(R u68 Z365 68)⟩,⟨Z1330,(R (R Z5269 u87 87) u106 106),Z1330,Z1330⟩,⟨Z2230,(R Z5737 u112 112),Z2230,Z2230⟩,⟨(R u124 Z3103 124),(R (R Z6698 u46 46) u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4549,(R (R Z7831 u64 64) u111 111),(R u68 Z580 68)⟩,⟨(R u30 Z1507 30),(R Z5381 u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2576,Z5834,Z2576,Z2576⟩,⟨Z3415,Z6932,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z786 78),Z4720,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1788,(R Z5490 u112 112),Z1788,Z1788⟩,⟨(R u117 Z2747 117),(R Z6160 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3692,(R (R Z7169 u46 46) u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7261 u46 46),(R u65 Z24 65)⟩,⟨(R u86 Z903 86),(R Z4950 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1828 4),Z5533,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),Z6238,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4200 u87 87),(R Z7470 u46 46),(R u65 Z208 65)⟩,⟨Z1146,(R Z5052 u15 15),Z1146,Z1146⟩,⟨(R u40 Z2047 40),Z5675,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z2956 57),(R Z6491 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z436,Z4398,(R (R Z7682 u46 46) u111 111),Z436⟩,⟨Z1369,(R Z5303 u87 87),Z1369,Z1369⟩,⟨Z2295,(R (R Z5770 u106 106) u112 112),Z2295,Z2295⟩,⟨(R Z3233 u64 64),Z6770,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4604,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1602 u96 96),Z5413,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2659,Z5954,Z2659,Z2659⟩,⟨Z3491,(R Z7008 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R Z7303 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z966 u87 87),(R Z4977 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1879 53),Z5551,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),Z6306,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4266,(R Z7518 u46 46),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u57 Z1244 57),(R Z5223 u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6594,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z517,(R Z4475 u106 106),(R (R Z7731 u64 64) u111 111),Z517⟩,⟨Z1392,Z5331,Z1392,Z1392⟩,⟨(R u78 Z2383 78),Z5794,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3318,Z6821,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z691 78),(R Z4656 u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1680,(R Z5447 u112 112),Z1680,Z1680⟩,⟨Z2699,(R Z6020 u111 111),Z2699,Z2699⟩,⟨Z3577,Z7048,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3854,Z7399,(R u4 Z147 4)⟩,⟨(R u68 Z1004 68),(R Z5008 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u40 Z1937 40),(R Z5570 u112 112),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2909 u104 104),(R Z6346 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z334,Z4308,Z7586,Z334⟩,⟨(R u30 Z1294 30),(R Z5252 u87 87),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2198,Z5720,Z2198,Z2198⟩,⟨(R u124 Z3091 124),(R Z6652 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4516 u106 106),Z7801,(R u4 Z548 4)⟩,⟨(R u30 Z1450 30),Z5361,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u40 Z2463 40),(R Z5818 u112 112),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3373,(R (R Z6878 u46 46) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z745,Z4701,Z745,Z745⟩,⟨Z1739,Z5473,Z1739,Z1739⟩,⟨(R u53 Z2731 53),Z6110,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3644,Z7107,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,Z7439,(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R Z5030 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z5657,Z1995,Z1995⟩,⟨(R u121 Z2936 121),Z6422,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4373,(R Z7639 u46 46),(R u68 Z377 68)⟩,⟨Z1338,(R (R Z5276 u87 87) u106 106),Z1338,Z1338⟩,⟨(R Z2238 u111 111),Z5745,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6706 u64 64) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4561 u106 106) u112 112),(R (R Z7847 u64 64) u111 111),(R u68 Z587 68)⟩,⟨(R u32 Z1554 32),Z5389,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2585,(R Z5842 u112 112),Z2585,Z2585⟩,⟨Z3422,Z6939,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4922 u15 15) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z5497,Z1796,Z1796⟩,⟨(R u117 Z2751 117),Z6174,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3712,(R Z7185 u111 111),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R Z7212 u111 111),(R u1 Z9 1)⟩,⟨Z859,(R (R Z4932 u15 15) u87 87),Z859,Z859⟩,⟨Z1805,Z5521,Z1805,Z1805⟩,⟨(R u53 Z2756 53),Z6198,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4080 u15 15),Z7456,(R u68 Z173 68)⟩,⟨(R u86 Z1115 86),(R (R Z5036 u15 15) u112 112),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5663 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2941 121),Z6442,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4380,(R Z7656 u46 46),(R u1 Z398 1)⟩,⟨Z1346,(R (R Z5285 u87 87) u112 112),Z1346,Z1346⟩,⟨Z2243,(R Z5755 u106 106),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6733,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z618,(R Z4569 u106 106),(R (R Z7852 u64 64) u111 111),Z618⟩,⟨(R u32 Z1562 32),Z5396,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2607,(R Z5849 u112 112),Z2607,Z2607⟩,⟨Z3430,(R Z6958 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R Z7275 u111 111),(R u65 Z29 65)⟩,⟨Z926,(R Z4960 u15 15),Z926,Z926⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5538,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u53 Z2809 53),Z6266,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4239 u87 87),(R Z7480 u111 111),(R u65 Z219 65)⟩,⟨Z1155,(R Z5200 u87 87),Z1155,Z1155⟩,⟨(R u40 Z2056 40),Z5681,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u121 Z2979 121),Z6514,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4407,(R Z7701 u46 46),(R Z462 u14 14)⟩,⟨Z1375,(R Z5312 u87 87),Z1375,Z1375⟩,⟨(R Z2320 u46 46),(R Z5778 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3246,Z6782,Z3246,Z3246⟩⟩,⟨⟨Z639,Z4620,Z639,Z639⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5423,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2666,Z5972,Z2666,Z2666⟩,⟨Z3501,(R Z7021 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R Z7342 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R Z4994 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z5557,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u40 Z2865 40),Z6320,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R Z303 u15 15),Z4282,(R (R Z7563 u46 46) u64 64),(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z5228 u87 87) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2152,Z5703,Z2152,Z2152⟩,⟨(R u121 Z3039 121),Z6610,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z529,Z4489,(R Z7779 u111 111),Z529⟩,⟨(R u32 Z1400 32),Z5336,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2403,(R Z5800 u112 112),Z2403,Z2403⟩,⟨Z3333,(R Z6836 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4672 u112 112),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1700 65),Z5453,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2707 124),Z6042,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3591,Z7070,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,Z7418,(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R (R Z5015 u15 15) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1971 u104 104),Z5576,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2917 57),Z6374,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4324,(R Z7615 u111 111),(R u4 Z345 4)⟩,⟨(R u30 Z1307 30),(R Z5259 u87 87),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2213,Z5728,Z2213,Z2213⟩,⟨(R u124 Z3096 124),Z6682,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4532,(R (R Z7816 u64 64) u111 111),(R u4 Z560 4)⟩,⟨(R Z1495 u94 94),Z5371,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5824,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R Z6900 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z756 u111 111),Z4708,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1762 u106 106),Z5480,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2739 117),Z6126,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3674,Z7140,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,Z7227,(R u1 Z13 1)⟩,⟨(R Z887 u22 22),(R Z4938 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1815,(R Z5525 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2780 117),(R Z6218 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4108 u15 15),Z7461,(R u1 Z180 1)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z5041 u15 15) u112 112),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R Z2029 u111 111),(R Z5667 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2945 121),Z6452,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4388,(R Z7663 u46 46),(R u65 Z421 65)⟩,⟨Z1358,(R (R Z5292 u87 87) u112 112),Z1358,Z1358⟩,⟨Z2264,(R (R Z5761 u106 106) u112 112),Z2264,Z2264⟩,⟨Z3196,(R Z6744 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R Z624 u14 14),(R Z4576 u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1571,(R Z5401 u112 112),Z1571,Z1571⟩,⟨Z2613,Z5858,Z2613,Z2613⟩,⟨Z3446,Z6971,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R (R Z7287 u46 46) u111 111),(R u65 Z33 65)⟩,⟨Z938,(R Z4967 u15 15),Z938,Z938⟩,⟨(R u68 Z1854 68),(R Z5543 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),Z6286,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4251 u87 87),(R Z7484 u46 46),(R Z250 u14 14)⟩,⟨(R Z1205 u22 22),(R Z5208 u87 87),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u57 Z2095 57),Z5686,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),Z6526,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4415,(R Z7708 u46 46),(R u78 Z472 78)⟩,⟨Z1384,(R Z5320 u112 112),Z1384,Z1384⟩,⟨Z2339,(R Z5784 u106 106),Z2339,Z2339⟩,⟨(R Z3261 u111 111),(R Z6790 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z679 78),Z4632,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5427,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2679,Z5986,Z2679,Z2679⟩,⟨Z3539,(R (R Z7031 u46 46) u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,Z7362,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z4998 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z5561,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2894,Z6332,Z2894,Z2894⟩⟩,⟨⟨Z316,Z4292,(R Z7574 u46 46),Z316⟩,⟨(R u121 Z1276 121),(R Z5233 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u46 46),(R (R Z5710 u106 106) u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3084 124),(R Z6626 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z538,Z4497,(R Z7790 u64 64),Z538⟩,⟨(R u124 Z1424 124),(R Z5353 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2409,Z5807,Z2409,Z2409⟩,⟨Z3351,(R Z6853 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z733,Z4686,Z733,Z733⟩,⟨Z1720,Z5463,Z1720,Z1720⟩,⟨(R u53 Z2721 53),Z6070,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3617,Z7077,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,Z7423,(R u68 Z160 68)⟩,⟨(R u53 Z1036 53),(R (R Z5020 u15 15) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1975,Z5582,Z1975,Z1975⟩,⟨(R u57 Z2929 57),(R Z6398 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4352,(R (R Z7627 u46 46) u111 111),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1322,(R Z5264 u87 87),Z1322,Z1322⟩,⟨Z2223,(R Z5733 u112 112),Z2223,Z2223⟩,⟨(R u124 Z3100 124),(R (R Z6692 u46 46) u111 111),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4540,(R (R Z7827 u46 46) u111 111),(R u4 Z566 4)⟩,⟨Z1499,(R Z5376 u106 106),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5830,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3390,Z6917,Z3390,Z3390⟩⟩,⟨⟨(R u32 Z778 32),Z4716,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1773,Z5486,Z1773,Z1773⟩,⟨(R u117 Z2743 117),Z6150,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3689,(R Z7155 u111 111),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R Z7244 u46 46),(R u1 Z17 1)⟩,⟨(R u86 Z897 86),(R Z4944 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1822 4),Z5530,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),(R Z6232 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4120 u15 15),Z7466,(R u65 Z202 65)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5047 u15 15),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u40 Z2044 40),Z5672,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2953 57),Z6486,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4394 u112 112),(R Z7678 u46 46),(R u65 Z428 65)⟩,⟨Z1366,(R Z5299 u87 87),Z1366,Z1366⟩,⟨(R u124 Z2276 124),(R Z5767 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3209 u94 94),(R Z6761 u111 111),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4596 u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1598,Z5408,Z1598,Z1598⟩,⟨Z2639,Z5865,Z2639,Z2639⟩,⟨Z3472,(R Z6991 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,Z7295,(R u4 (R u1 Z38 1) 4)⟩,⟨Z952,(R (R Z4972 u15 15) u112 112),Z952,Z952⟩,⟨(R Z1865 u104 104),(R Z5547 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2833 117),Z6300,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4258,(R Z7488 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1235,(R Z5218 u87 87),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z5691 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),Z6582,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z503,Z4420,(R Z7726 u64 64),Z503⟩,⟨Z1389,Z5328,Z1389,Z1389⟩,⟨Z2346,Z5790,Z2346,Z2346⟩,⟨(R u124 Z3295 124),Z6809,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4651 u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5444 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u124 Z2694 124),Z6010,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3566,(R Z7036 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3839,(R (R Z7392 u46 46) u111 111),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),(R Z5004 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,(R Z5566 u112 112),Z1919,Z1919⟩,⟨(R Z2906 u104 104),(R Z6340 u111 111),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z330 u87 87),Z4300,Z7579,(R Z330 u87 87)⟩,⟨Z1282,(R Z5249 u87 87),Z1282,Z1282⟩,⟨Z2194,(R Z5716 u106 106),Z2194,Z2194⟩,⟨(R u124 Z3088 124),(R Z6642 u111 111),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z544,Z4509,(R Z7796 u64 64),Z544⟩,⟨(R u124 Z1436 124),Z5357,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2418,Z5813,Z2418,Z2418⟩,⟨Z3357,Z6861,Z3357,Z3357⟩⟩,⟨⟨Z739,Z4693,Z739,Z739⟩,⟨Z1734,(R Z5469 u106 106),Z1734,Z1734⟩,⟨(R u53 Z2726 53),(R Z6092 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3637,(R Z7081 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R Z7431 u111 111),(R u68 Z164 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5027 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u40 Z1982 40),Z5654,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u121 Z2933 121),Z6414,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4364,Z7635,(R u68 Z366 68)⟩,⟨(R Z1335 u94 94),(R (R (R Z5270 u87 87) u106 106) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨(R u124 Z3104 124),(R (R Z6700 u46 46) u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4552,(R (R Z7843 u46 46) u111 111),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5382,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2581,Z5837,Z2581,Z2581⟩,⟨Z3417,Z6934,Z3417,Z3417⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4730,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1790,(R Z5492 u112 112),Z1790,Z1790⟩,⟨(R u117 Z2748 117),Z6162,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3696,(R (R Z7171 u64 64) u111 111),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7262 u111 111),(R u65 Z25 65)⟩,⟨(R u86 Z908 86),(R Z4951 u15 15),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5534,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6242,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4212 u87 87),(R Z7471 u111 111),(R u65 Z212 65)⟩,⟨Z1150,(R Z5053 u15 15),Z1150,Z1150⟩,⟨(R u40 Z2050 40),Z5676,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6492 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z440,Z4400,(R (R Z7684 u46 46) u64 64),Z440⟩,⟨Z1370,(R Z5305 u87 87),Z1370,Z1370⟩,⟨Z2310,(R (R Z5772 u106 106) u112 112),Z2310,Z2310⟩,⟨(R Z3234 u64 64),(R Z6778 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4606,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5414,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2660,Z5958,Z2660,Z2660⟩,⟨Z3493,Z7009,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R Z7304 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z967,(R Z4978 u15 15),Z967,Z967⟩,⟨(R u53 Z1885 53),(R Z5552 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2844 117),Z6308,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4267,(R Z7535 u46 46),(R u78 Z269 78)⟩,⟨(R u57 Z1245 57),(R Z5224 u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2131 u106 106),Z5697,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z6598 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4476 u106 106),(R Z7772 u46 46),(R Z518 u15 15)⟩,⟨Z1393,Z5332,Z1393,Z1393⟩,⟨(R u78 Z2384 78),Z5795,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3319,(R Z6825 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z693 78),(R Z4658 u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1689 65),Z5448,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2700 124),Z6022,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3579,(R Z7050 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3861,(R Z7407 u46 46),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z5010 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),(R Z5571 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2910 u104 104),(R Z6348 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z335 4),Z4310,(R Z7587 u64 64),(R u4 Z335 4)⟩,⟨(R u30 Z1299 30),(R Z5254 u87 87),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2207,Z5721,Z2207,Z2207⟩,⟨(R u124 Z3092 124),(R Z6674 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4520,(R Z7809 u111 111),(R u4 Z551 4)⟩,⟨(R u30 Z1453 30),Z5362,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u40 Z2472 40),(R Z5819 u112 112),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3375,(R (R Z6880 u46 46) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z748,Z4702,Z748,Z748⟩,⟨Z1744,(R Z5474 u112 112),Z1744,Z1744⟩,⟨(R u53 Z2735 53),Z6112,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3645,(R Z7114 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R Z7440 u46 46),(R u68 Z169 68)⟩,⟨(R u86 Z1103 86),(R Z5031 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2003,Z5658,Z2003,Z2003⟩,⟨(R u121 Z2937 121),Z6430,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4374,(R Z7640 u111 111),(R Z384 u104 104)⟩,⟨(R Z1339 u94 94),(R Z5277 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,Z5748,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6708 u64 64) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4562 u106 106) u112 112),(R Z7848 u64 64),(R u68 Z589 68)⟩,⟨(R u32 Z1555 32),(R Z5390 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2601,(R Z5843 u112 112),Z2601,Z2601⟩,⟨Z3424,Z6941,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4923 u15 15) u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z5498,Z1797,Z1797⟩,⟨(R u117 Z2752 117),Z6176,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3713,Z7191,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36978 ok36978)
