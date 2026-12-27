import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31940 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 17181573200) (lf 155653)) (node (lf 88253503491431971867082756) (lf 1144016570537721914) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 1026937269984641108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 1153030365788028942) (lf 892971) (lf 892971))) (node (node (lf 2885787659) (lf 102265185689658) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994319) (lf 1135020364117164076) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 1022435872064864268) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056371) (lf 103364159832086) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1135020364721520718) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 9298167915131978907694) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1044959919260631078) (lf 1761367) (lf 1761367)) (node (lf 1148555360443678910) (lf 10738188320) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 102815008776339) (lf 102260621656092) (lf 102815008776339) (lf 102815008776339)) (node (lf 16912982202) (lf 1135009369000984634) (lf 16912982202) (lf 16912982202)) (node (lf 53332689952801) (lf 828750301761896460) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 855787295641944124) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 1008922875367522388) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 1026938369496268886) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 87970862596116) (lf 1958059) (lf 1958059))) (node (node (lf 42334217805837) (lf 125353251864620) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 15033172012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632368042000) (lf 1022413882368851988) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980549861) (lf 828759098794573850) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004497941) (lf 1135024762768031830) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416614568) (lf 927840485325258804) (lf 12416614568) (lf 12416614568)) (node (lf 1108004270019068054) (lf 1507427) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3383707) (lf 6936768496512700645414) (lf 3383707) (lf 3383707))) (node (node (lf 33537050976269) (lf 116554273030172) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551768223) (lf 963882476483821644) (lf 140200551768223) (lf 140200551768223)) (node (lf 843875) (lf 882806691430170636) (lf 843875) (lf 843875)) (node (lf 3375425) (lf 108863999950918) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 1135030262003892320) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 1035953265466703962) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 855785094202769428) (lf 16980484301) (lf 16980484301))) (node (node (lf 113810124972175) (lf 98964972716084) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187619) (lf 7896044228741662457902) (lf 3557187619) (lf 3557187619)) (node (lf 5704933443) (lf 1022405086678351898) (lf 5704933443) (lf 5704933443)) (node (lf 1007707) (lf 118757591285786) (lf 1007707) (lf 1007707))) (node (node (lf 118208171548823) (lf 16912523388) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399583387) (lf 12080332852) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509781) (lf 1044959921408114758) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227925) (lf 17181229094) (lf 3227925) (lf 3227925))) (node (node (lf 855771900802187414) (lf 1135030259721961500) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624713411) (lf 954876376740692046) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 140746884366348) (lf 1892455) (lf 1892455)) (node (lf 3457359) (lf 114361826410556) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384583) (lf 2953019399) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 918833285130780716) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697860) (lf 138553766936676) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958547) (lf 17181081620) (lf 958547) (lf 958547))) (node (node (lf 3288473613) (lf 12482723847) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 7896161322331974303790) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308436063486623812) (lf 1022435873407041568) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153060609606910140) (lf 936849888300892192) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14563877015) (lf 123151745122332) (lf 14563877015) (lf 14563877015)) (node (lf 33539064438813) (lf 8265069188806141919290) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696388194831515674) (lf 140753059471464) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326241) (lf 104465416306736) (lf 3326241) (lf 3326241))) (node (node (lf 123156108132504) (lf 139648580960300) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670170696942895236) (lf 1144027563506221134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274569) (lf 1153012773601722382) (lf 7047274569) (lf 7047274569)) (node (lf 3342681) (lf 8560262135479863541828) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 17181638744) (lf 286739)) (node (lf 125906229469349) (lf 13691502668) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 1144030862041104468) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 17181032462) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 117658348462166) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 14227767340) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 1022398488803180558) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056518695862450) (lf 891795195900248086) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 1026937272199315540) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 9298185929530488422446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 1022435874480783408) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304291885280) (lf 828759099465662500) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 102265185853578) (lf 1144016568389681180) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228341807) (lf 9298185936127558189114) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457250336) (lf 7231862344203410636812) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 12617973820) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 1035923583082487942) (lf 1135023664934125652) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 123159664394326) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 7010501419716539875348) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017453136398098436) (lf 139646903238700) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288719377) (lf 15301640236) (lf 3288719377) (lf 3288719377)) (node (lf 123709085573321) (lf 1022435872601735188) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443547829) (lf 8560081968405024210970) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980732527781374738436) (lf 737287) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716906541208) (lf 954862083089530932) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 17181376611) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 8560081975002093977638) (lf 3260681) (lf 3260681))) (node (node (lf 88521357615255) (lf 1144030862041055260) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228358193) (lf 1008918473160212556) (lf 4228358193) (lf 4228358193)) (node (lf 1892579) (lf 7674692288364302270476) (lf 1892579) (lf 1892579)) (node (lf 3522881) (lf 118759604600920) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 1135032461027147876) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 1135033558256894042) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 140749837598740) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198828687) (lf 12080685108) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550840499) (lf 9297996778346138517550) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 1022431474957811738) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 828752502127362080) (lf 2056379) (lf 2056379))) (node (node (lf 963853893275631750) (lf 17046757502) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 125356405981236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509721) (lf 1044959922079203408) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227927) (lf 891813893100847152) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 1135032458745249820) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9371900865823608832078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208364209366475784230) (lf 81373390077966) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3260753) (lf 127555966140476) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384581) (lf 117656804573212) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 12080021548) (lf 12550758539) (lf 12550758539)) (node (lf 1062962225558880396) (lf 139653412798566) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 828750302432985110) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 963882479369502796) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 8486457132691753697326) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 1022408385884373028) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884832075870) (lf 7969840204539308245024) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12416458905) (lf 138546786959388) (lf 12416458905) (lf 12416458905)) (node (lf 4094074909) (lf 7896161328929044070458) (lf 4094074909) (lf 4094074909)) (node (lf 69825498701915) (lf 7010402336126691033100) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 107763951239216) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 1135002774213197870) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 125358150811726) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 8560081961807954444302) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473755) (lf 140750642462788) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 2097246) (lf 1335429)) (node (lf 1026919682161262724) (lf 113260301598798) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416069) (lf 9298167936022699835476) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 7969669061156398088212) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 1294469) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 1135024762163740716) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416656526) (lf 1022413881966198798) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958549) (lf 1153049058022850582) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (node (lf 4228276247) (lf 138550143057966) (lf 4228276247) (lf 4228276247)) (node (lf 12617996333166656897094) (lf 140749300326448) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3195139) (lf 936849888569327652) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 1144026463994478620) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341871) (lf 139650460008506) (lf 8523341871) (lf 8523341871)) (node (lf 141302345441441) (lf 828759097855049740) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522871) (lf 12752191550) (lf 3522871) (lf 3522871)))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 1026938373388664918) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 9371972927815693402198) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 91269397528596) (lf 8389501029) (lf 8389501029))) (node (node (lf 112159850864772) (lf 11677319173) (lf 112159850864772) (lf 112159850864772)) (node (lf 97318457376912) (lf 16912449580) (lf 97318457376912) (lf 97318457376912)) (node (lf 1008921229322191048) (lf 1022413882503069718) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781975) (lf 140749837647898) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136316053) (lf 1144037459580928096) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124558541550665754) (lf 9371900851529957670964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288983) (lf 15235252284) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 1044936279760633894) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282391) (lf 14362001436) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021685296) (lf 9371954907919625748556) (lf 175926021685296) (lf 175926021685296)) (node (lf 57731139018789) (lf 104463000387596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 2097336) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335877) (lf 3473791) (lf 335877) (lf 335877)) (node (lf 3154485291) (lf 16912728188) (lf 3154485291) (lf 3154485291)) (node (lf 12249124496039062568972) (lf 125359358771296) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718439) (lf 855765299369590804) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600842271574581174406) (lf 1144013269854748679) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550824083) (lf 9298077843139431333934) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1022407286104293408) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756220) (lf 7010555469509138186272) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2214797335) (lf 125354929586204) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 139650057355316) (lf 1548349) (lf 1548349)) (node (lf 8265118743802991411352) (lf 1044959922616074328) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3244315) (lf 101166881685552) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777233) (lf 17046683676) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926090784102505085681668) (lf 8486466157483194499150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 6125012664882062114830) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424597) (lf 114361960628286) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646737) (lf 126452897726492) (lf 1646737) (lf 1646737)) (node (lf 33538393350157) (lf 12482723884) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 1022399588180606988) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007251) (lf 828759098526138390) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 1135019265209892940) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 8412679163596036030510) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 15235055652) (lf 134704738771093) (lf 134704738771093)) (node (lf 14093884496544365527102) (lf 1153025968949411872) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 32437539397651) (lf 837768490630152220) (lf 32437539397651) (lf 32437539397651)) (node (lf 8389107741) (lf 963872580879171642) (lf 8389107741) (lf 8389107741)) (node (lf 52232909938767) (lf 828743704692031500) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522861) (lf 114361021104176) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 1144013272002838580) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 139651802185806) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541542568) (lf 12349194254) (lf 128108541542568) (lf 128108541542568)) (node (lf 3318163) (lf 13288325190) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 6912598055) (lf 1135020366399242318) (lf 6912598055) (lf 6912598055)) (node (lf 7047094345) (lf 126458065109076) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 1153006176934510612) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 102263507337260) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 737324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 15234875406) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 1153009475872096282) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 1035945568885194759) (lf 14161240211) (lf 14161240211)) (node (lf 170428463464470) (lf 102266661453876) (lf 170428463464470) (lf 170428463464470)) (node (lf 118211661586583) (lf 124808529903696) (lf 118211661586583) (lf 118211661586583)) (node (lf 3416479) (lf 846766896207855652) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025421) (lf 1008919572671741980) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 8265096220299510841420) (lf 8523341871) (lf 8523341871)) (node (lf 140752589619360) (lf 792710506539778060) (lf 140752589619360) (lf 140752589619360)) (node (lf 3473723) (lf 140750643200068) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 7046832169) (lf 123155906297946) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 139652339056726) (lf 6107521091) (lf 6107521091)) (node (lf 8389500973) (lf 96766955749396) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370723237347941498886) (lf 1144009971790233646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879645328) (lf 98967723868206) (lf 11879645328) (lf 11879645328)) (node (lf 1008921229187940496) (lf 1022435872735952918) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 25233883224) (lf 855768597904474138) (lf 25233883224) (lf 25233883224))) (node (node (lf 954862087250813060) (lf 1135032459349426276) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105016045559979) (lf 117659824472116) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385241) (lf 1022431477910601798) (lf 5973385241) (lf 5973385241)) (node (lf 3244303) (lf 104464745218086) (lf 3244303) (lf 3244303))) (node (node (lf 105014032031887) (lf 126450683035676) (lf 105014032031887) (lf 105014032031887)) (node (lf 175925887369248) (lf 9371972922318135263308) (lf 175925887369248) (lf 175925887369248)) (node (lf 9003074085041039229124) (lf 118756651761676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342663) (lf 107764756545596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598041) (lf 126452897726469) (lf 598041) (lf 598041)) (node (lf 3959808043) (lf 95663551791148) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 139653010145376) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 114359142055956) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731791) (lf 1008908580038639674) (lf 2214731791) (lf 2214731791)) (node (lf 29140480991253) (lf 8265069182209072152622) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 1022421579755667488) (lf 48933972369477) (lf 48933972369477)) (node (lf 141304224653501) (lf 792721501656055840) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972959257) (lf 98959536521244) (lf 5972959257) (lf 5972959257)) (node (lf 8389107771) (lf 9298077849736501100602) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627771322520) (lf 2097251) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178785) (lf 7969840213335401267248) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954585) (lf 123155906297900) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 1008919572671840334) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 7674566188674247294990) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 17181425726) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7379454317793767374980) (lf 1105948) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 963883575726948396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465358) (lf 1022413881831981068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023635) (lf 101165136855062) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 963883579015348302) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 1008901980485795886) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070630109332) (lf 1022425978204897318) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153061709118619886) (lf 114359947362336) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 50031738707987) (lf 1135006070465789980) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570745373) (lf 9371909862027747311674) (lf 68723570745373) (lf 68723570745373)) (node (lf 12913288357932668993614) (lf 6493947545257412608012) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244337) (lf 11811930160) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 102265185321018) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 8486466160781729382484) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108407095464) (lf 104463134605326) (lf 128108407095464) (lf 128108407095464)) (node (lf 3490145) (lf 972891875030270032) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155659) (lf 3457381) (lf 140751447769168) (lf 155659)) (node (lf 99517145063587) (lf 963882481047224396) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489772093574) (lf 1035944469373599828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 114358739402766) (lf 909411) (lf 909411))) (node (node (lf 1812062219) (lf 113260301951054) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 1144027563506122796) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 15234859020) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859795) (lf 846759199626461206) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1144027563976278094) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 9371954891426951331886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721043) (lf 1022424879364341808) (lf 52232775721043) (lf 52232775721043)) (node (lf 141304359002337) (lf 127554087092256) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 102815008776331) (lf 1026922976333217820) (lf 102815008776331) (lf 102815008776331)) (node (lf 16912982196) (lf 123157785346106) (lf 16912982196) (lf 16912982196)) (node (lf 53332287299617) (lf 87970325725196) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 882808893406216252) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 783718705347707014) (lf 1026937273877037140) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 14362034262) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 1153009475469443092) (lf 1859787) (lf 1859787))) (node (node (lf 80999653353768227677749252) (lf 360453) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 1135030259721961516) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 124806918995988) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980549845) (lf 6936768489915630878746) (lf 16980549845) (lf 16980549845))) (node (node (lf 46731190542357) (lf 1144031962022789206) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416614552) (lf 113261777895476) (lf 12416614552) (lf 12416614552)) (node (lf 9076770979996205891734) (lf 1859768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 7010555472807673069606) (lf 3178761) (lf 3178761))) (node (node (lf 10478020867438799962132) (lf 1008922871206674460) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139650796044462) (lf 8265105227498765598796) (lf 139650796044462) (lf 139650796044462)) (node (lf 811075) (lf 936849886958714892) (lf 811075) (lf 811075)) (node (lf 3408193) (lf 13960151120) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 1144037461258649696) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 15301640282) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 882806691967041556) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 1026919680013271092) (lf 113811198713999) (lf 113811198713999)) (node (lf 483379) (lf 8264979110216524578862) (lf 483379) (lf 483379)) (node (lf 5704933395) (lf 1022407285701640218) (lf 5704933395) (lf 5704933395)) (node (lf 1007675) (lf 10335535130) (lf 1007675) (lf 1007675))) (node (node (lf 118208171532435) (lf 17046683653) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 1144013269855060020) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764553) (lf 1022435876628267088) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277077) (lf 846777896827060272) (lf 3277077) (lf 3277077))) (node (node (lf 855771900802187406) (lf 1144037459110920220) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14161584323) (lf 8265096221399022469198) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1153049057351761932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 118759872987196) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646727) (lf 98964972404764) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 963869282075574316) (lf 12550791339) (lf 12550791339)) (node (lf 936861435992506508) (lf 139653278580836) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958515) (lf 140747421237268) (lf 958515) (lf 958515))) (node (node (lf 5435957261) (lf 1135009369605242938) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 954858784554647598) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623764) (lf 15235022880) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1139548161054703804) (lf 12349341728) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780629) (lf 125351036813340) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 8412643141396086767674) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825607806998102042) (lf 6124958620587021942796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3391779) (lf 855780692532379696) (lf 3391779) (lf 3391779))) (node (node (lf 123156108132496) (lf 1008901984646594606) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172895966150788) (lf 123159127523406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274537) (lf 7674638246268285353998) (lf 7047274537) (lf 7047274537)) (node (lf 3359067) (lf 13154107460) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 140751984640088) (lf 77978150488493595035746308)) (node (lf 810740302977712260) (lf 1144026466142371916) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416071) (lf 8412724220483030745172) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 140747018584078) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 10604290138) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 117653784674348) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656582) (lf 1022399588314824718) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007157) (lf 936831192174034966) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 14227767301) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 9371972905825460846638) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 15235153968) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304291885280) (lf 96768029491236) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 102264984453258) (lf 1026932871938015260) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 9371972912422530613306) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 738667311011233804) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408183) (lf 103366441812028) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106501) (lf 3408249) (lf 106501) (lf 106501)) (node (lf 1035923583015338118) (lf 1144030864188883028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335817) (lf 9371954913417183887446) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 7231862348601457147924) (lf 1663147) (lf 1663147))) (node (node (lf 79174300680324) (lf 810743599364210734) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288703017) (lf 1135032458745249836) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573265) (lf 15234924564) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443416757) (lf 1153018271965249562) (lf 16443416757) (lf 16443416757))) (node (node (lf 83418980840614172431630340) (lf 1106010) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 8265096207105371308084) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 17181728952) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 1153018272770555942) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615247) (lf 117653784674332) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228358177) (lf 13690945612) (lf 4228358177) (lf 4228358177)) (node (lf 1859779) (lf 103363488743436) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 140751985377368) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 1144039660281905252) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 16912449626) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 103364025614356) (lf 8523735119) (lf 8523735119))) (node (node (lf 6420178585566483398790) (lf 12080021511) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170915) (lf 9371783754641110941742) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 1022435873004388378) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 7969741125347505913888) (lf 2072701) (lf 2072701))) (node (node (lf 963857191877664902) (lf 102265185058844) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9224227824150619963546) (lf 126455917625396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622493385) (lf 140752723771472) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277079) (lf 936849889374634032) (lf 3277079) (lf 3277079))) (node (node (lf 2214830105) (lf 1144039658134208540) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 963883575995449422) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 6124994650483552600078) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342673) (lf 17181409340) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646725) (lf 8926216220) (lf 1646725) (lf 1646725)) (node (lf 837765199679471754) (lf 1135006070465789996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062963875027648652) (lf 139654889193596) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13651140117477859147826) (lf 7969714098252183502870) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 9731956877) (lf 112159112249420) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 116559910174766) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 1022425978070679588) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884832075838) (lf 103364830920736) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14563942553) (lf 139646432804892) (lf 14563942553) (lf 14563942553)) (node (lf 8389107765) (lf 954865381624414266) (lf 8389107765) (lf 8389107765)) (node (lf 53332690001999) (lf 78074720927756) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391789) (lf 7969885249331675054128) (lf 3391789) (lf 3391789))) (node (node (lf 87650737709102135901454371) (lf 918833290633904180) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98530627489893313900199942) (lf 9298185947122674466894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659657) (lf 1153018271159943182) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490139) (lf 114362497499206) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 17181769832) (lf 1138823)) (node (lf 1026919682362613892) (lf 1008919576832639054) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973286981) (lf 125358553464916) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 82473304375316) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 1294343) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 1144031961552699436) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416623758) (lf 124806918946830) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958517) (lf 6493974574551758274586) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 1135023663256404052) (lf 12013723795) (lf 12013723795)) (node (lf 3422871575) (lf 139649654702126) (lf 3422871575) (lf 3422871575)) (node (lf 12617996333166656897046) (lf 103366441852988) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3227907) (lf 12349374500) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477275) (lf 954876376337989660) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341807) (lf 9372080998813587701818) (lf 4228341807) (lf 4228341807)) (node (lf 141302345375905) (lf 6936768482219049484300) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359035) (lf 104465953439806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3506553) (lf 1155205) (lf 1155205)) (node (lf 7046766631) (lf 14362591318) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 126458199326806) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 828759098391920660) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 11678031918) (lf 1171471) (lf 1171471)) (node (lf 11879694504) (lf 17046683692) (lf 11879694504) (lf 11879694504)) (node (lf 941365585509941392) (lf 124806919012374) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139654554501334) (lf 7674692296060883664922) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 810731505810817156) (lf 1035953267547095140) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 963869282344288308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401625) (lf 1022431477373730878) (lf 5973401625) (lf 5973401625)) (node (lf 3260685) (lf 140749837746214) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282383) (lf 1144031961552699420) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926021685280) (lf 8486529206778466173004) (lf 175926021685280) (lf 175926021685280)) (node (lf 107598678076773038304280644) (lf 855760901323079692) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211591) (lf 17181376606) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204817) (lf 3506559) (lf 204817) (lf 204817)) (node (lf 3020251171) (lf 17046945918) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082885) (lf 9371972933313251541088) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 8560172037099036901396) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574514024582) (lf 954865384510095418) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 837768498751226002) (lf 7822347324439237607470) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 1022408385615937568) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065690684) (lf 7674638256163890004000) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972893719) (lf 1294364) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 9372080995515052818484) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627905638552) (lf 140751984681048) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277083) (lf 1044936280431722544) (lf 3277083) (lf 3277083))) (node (node (lf 6509830173) (lf 1144052852273938460) (lf 6509830173) (lf 6509830173)) (node (lf 117111747289283) (lf 117661569302606) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 7010456380421731205134) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473749) (lf 936853182406590526) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384601) (lf 229381) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 1135009369000722476) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784527) (lf 1022401787203895308) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007219) (lf 891813891356016662) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 954876376337989637) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 117659421818926) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 1044959919126413348) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358953199) (lf 107762877497376) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 50029725442067) (lf 98962086723612) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661785629) (lf 8412679170193105797178) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451415) (lf 81373255860236) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408175) (lf 936845485825196080) (lf 3408175) (lf 3408175))) (node (node (lf 11476983971) (lf 927843788423544890) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 963886874530332756) (lf 127007486189767) (lf 127007486189767)) (node (lf 1049465172316979368) (lf 101164599984142) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375457) (lf 17181491270) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1144027565653999694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 138552693194836) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 6493974571253223391252) (lf 1958115) (lf 1958115))) (node (node (lf 42334217674763) (lf 113258757996588) (lf 42334217674763) (lf 42334217674763)) (node (lf 8781442908838841073806) (lf 138546787336236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 1044959917650018318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564565) (lf 90170288537626) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 1035945571099918422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170428463366166) (lf 9297996781644673400884) (lf 170428463366166) (lf 170428463366166)) (node (lf 135804116066455) (lf 118759604641880) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 17181212708) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 13825064988) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911243935) (lf 8412670172889455689804) (lf 105015911243935) (lf 105015911243935)) (node (lf 1153045214162190496) (lf 1153018271025725452) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3506491) (lf 936857586492899398) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 1294426) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 15033172058) (lf 6107521035) (lf 6107521035)) (node (lf 7315497005) (lf 8560081965106489327636) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593105863934074886) (lf 927840488210939956) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1466419) (lf 9297969756748374245422) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 15234940950) (lf 1728595) (lf 1728595)) (node (lf 25233784920) (lf 107762474844186) (lf 25233784920) (lf 25233784920))) (node (node (lf 1237015) (lf 15435874309) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 9298122882434240004148) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288969) (lf 1022435875957178438) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 855775194974240806) (lf 3260687) (lf 3260687))) (node (node (lf 105014031999119) (lf 737308) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 126457528238156) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 9396011020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440973) (lf 7969885255928744820796) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605869320014184452) (lf 10604290076) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3154468875) (lf 1008901980485435436) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 9372081019704308629600) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040714415) (lf 118757188632596) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473615) (lf 1026922978548154426) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 8412643134799017001006) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369429) (lf 1022424878290599968) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153060609606975724) (lf 846777895753318432) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268893333) (lf 102258474057756) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 7822347331036307374138) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696389844703002698) (lf 2097379) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211553) (lf 103365904662576) (lf 3211553) (lf 3211553))) (node (node (lf 123705863954577) (lf 125354929586220) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377247941) (lf 1026933971449757774) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 720654012013346830) (lf 1908841) (lf 1908841)) (node (lf 3178841) (lf 140750239809598) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 138547391594524) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 113255738097708) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 1022421578413490188) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023603) (lf 140749837615126) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 113258623877198) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025317) (lf 1026916379263713326) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 1022431475763118118) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445881521099734106302) (lf 936836689732173856) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738707979) (lf 1144013269854748700) (lf 50031738707979) (lf 50031738707979)) (node (lf 139100906021045) (lf 1008908577555562554) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 84671790792716) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 127555160834096) (lf 3260721) (lf 3260721))) (node (node (lf 29140078370853) (lf 1026922980225876026) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 117661971955796) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 855762000834707470) (lf 909421) (lf 909421)) (node (lf 3514795) (lf 8560262142076933308496) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286731) (lf 3506533) (lf 14496284760) (lf 286731)) (node (lf 125905424130211) (lf 112160789971020) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 14227816532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 1153035863346249742) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 113260301967438) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 116554273030188) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 124803965763596) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859763) (lf 104463671476246) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1144027564110495822) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 8486529190285791756334) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 1022425978875985968) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304291885280) (lf 17181179936) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 86871821664394) (lf 12482723868) (lf 86871821664394) (lf 86871821664394)) (node (lf 1564735) (lf 9298167921729048674362) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1153009474932572172) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473717) (lf 936852088934760508) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1035944473131794516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1135024762163773526) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 828752501322055700) (lf 1859755) (lf 1859755))) (node (node (lf 81000833945388945089052676) (lf 1089580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 1144037459110920236) (lf 3288719405) (lf 3288719405)) (node (lf 123709085573325) (lf 1022425976996937748) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549813) (lf 7010555466210603302938) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801187861) (lf 737285) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716906541208) (lf 9371873829932193398836) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270018969750) (lf 1507451) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211529) (lf 96768163708966) (lf 3211529) (lf 3211529))) (node (node (lf 10478020867438799962124) (lf 1035944469373550620) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 139650796044446) (lf 8486466156383682871372) (lf 139650796044446) (lf 139650796044446)) (node (lf 811043) (lf 12349177868) (lf 811043) (lf 811043)) (node (lf 3440961) (lf 114361558089808) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 1035953269224816740) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 1135032458745249882) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 936849887495585812) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 1035926879268028468) (lf 96217938911371) (lf 96217938911371)) (node (lf 417827) (lf 8412553062806469427246) (lf 417827) (lf 417827)) (node (lf 6107619411) (lf 1022413882771505178) (lf 6107619411) (lf 6107619411)) (node (lf 2072827) (lf 127553684439066) (lf 2072827) (lf 2072827))) (node (node (lf 711652314142883974) (lf 17046741118) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911211163) (lf 123157382692916) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764505) (lf 15235416144) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162391) (lf 855785096081817648) (lf 3162391) (lf 3162391))) (node (node (lf 855771900802154638) (lf 1035953265466703900) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13624729795) (lf 8412670173988967317582) (lf 13624729795) (lf 13624729795)) (node (lf 13208364209916567371846) (lf 6124985643284297842702) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3211601) (lf 972880879913992252) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1187973) (lf 98965106622492) (lf 1187973) (lf 1187973)) (node (lf 11745452171) (lf 98962086723628) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 9372081021903331885156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 1153049057888632852) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1144016568860000314) (lf 3288604689) (lf 3288604689)) (node (lf 11363716799950764670996) (lf 8265096203806836424750) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12544308434414017740820) (lf 124805307940896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089087) (lf 101165807943712) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 126450682658844) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 113262180548666) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034775) (lf 6493893502061884063756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 8560145030894435418160) (lf 3227941) (lf 3227941))) (node (node (lf 1008894837821472912) (lf 1026916383156109358) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172896167501956) (lf 9371954909019137376334) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047258185) (lf 96766553096206) (lf 7047258185) (lf 7047258185)) (node (lf 3391835) (lf 127556503011396) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1153049062452035672) (lf 1138821)) (node (lf 1026913085091496068) (lf 954876381304094798) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 8486511196778003169364) (lf 5973286983) (lf 5973286983)) (node (lf 1007659) (lf 5903633724897170210836) (lf 1007659) (lf 1007659))) (node (node (lf 10403045515) (lf 126454441484390) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 1008923970718318636) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 1022405085873045518) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1024117) (lf 17181098006) (lf 1024117) (lf 1024117))) (node (node (lf 12013707411) (lf 14228168788) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 126455514972206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470487) (lf 124806381682736) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249059040) (lf 792723700679311396) (lf 17249059040) (lf 17249059040))) (node (node (lf 837756402512576650) (lf 1035940071326973980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 516143) (lf 126456320278586) (lf 516143) (lf 516143)) (node (lf 141302345441489) (lf 7010510422517748121612) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 140750106329148) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 117658348109910) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 8486529212276024311894) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 8560027921910960783380) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918813498284261508) (lf 837765197128482862) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288702993) (lf 15435874348) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556937) (lf 1022405086409916438) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783975) (lf 846777895350665242) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235091) (lf 138547391594586) (lf 117108257235091) (lf 117108257235091)) (node (lf 32439015923739) (lf 8412670159695316156468) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401685) (lf 1022435875286089788) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 855785095410728998) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282395) (lf 1008923970718318620) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228259873) (lf 123158993305676) (lf 4228259873) (lf 4228259873)) (node (lf 1859747) (lf 846753702068322316) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 1507422) (lf 3195205) (lf 3195205)))) (node (node (node (lf 139271) (lf 3408255) (lf 139271) (lf 139271)) (node (lf 15637881001) (lf 15436333158) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 17046683738) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735087) (lf 1153024868632461332) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600770206283894702214) (lf 1135006071070359604) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 8265060175009817395246) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 15234973722) (lf 14295916739) (lf 14295916739)) (node (lf 1711436586065756268) (lf 828759099197227040) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963857191810515078) (lf 116558836432924) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224218816401005428890) (lf 9371981916323250487348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622493337) (lf 15235481688) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293463) (lf 972878686393663536) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 15435874332) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505150531) (lf 8265105228598277226574) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 675618015739559950) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375445) (lf 140750105591868) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253521) (lf 125353251864604) (lf 1253521) (lf 1253521)) (node (lf 33538393350181) (lf 1144013269854748716) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 1022395190134030348) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 87970996813846) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 1026932874152804428) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995749) (lf 963865983809404974) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771141) (lf 1022431475628900388) (lf 134704738771141) (lf 134704738771141)) (node (lf 1720444884831944766) (lf 1153024869437767712) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 14564139161) (lf 954858784151683100) (lf 14564139161) (lf 14564139161)) (node (lf 4094009373) (lf 8412670162993851039802) (lf 4094009373) (lf 4094009373)) (node (lf 69825498701911) (lf 6051198665889813790732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440941) (lf 891809489551409200) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 1008905283181477940) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 126457662455886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659625) (lf 891813890819145742) (lf 128108608659625) (lf 128108608659625)) (node (lf 3539291) (lf 936857580453101638) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 140753058463838) (lf 1204359)) (node (lf 1368103) (lf 1026933975342153806) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 9298185950421209350228) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 8559964871516177481748) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 1294471) (lf 13624369291) (lf 13624369291)) (node (lf 131404458745999) (lf 123151745499180) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071970524325265550) (lf 1022431474152505358) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566565) (lf 87971265249306) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 1144030862511161428) (lf 14161207443) (lf 14161207443)) (node (lf 4228177943) (lf 9372080992216517935150) (lf 4228177943) (lf 4228177943)) (node (lf 12617996332616565440534) (lf 103366442049596) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3260675) (lf 1044936279626416164) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 963883575726948380) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 7822347340931912024140) (lf 8523341883) (lf 8523341883)) (node (lf 140752589619408) (lf 7010555458514021908492) (lf 140752589619408) (lf 140752589619408)) (node (lf 3391803) (lf 140750240546878) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3539321) (lf 1220741) (lf 1220741)) (node (lf 3288670245) (lf 1135024764445753430) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 9298194958719975735382) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 6936768486617095995412) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961448974183116652550) (lf 11677319175) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879694480) (lf 1144052852273938476) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322190992) (lf 1022425977131155478) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206715971502168) (lf 103364428267546) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 954846693886673028) (lf 1035953267681312868) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178115550791936065562) (lf 8265105214304626065460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288981) (lf 15235268670) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 103365233573926) (lf 3162383) (lf 3162383))) (node (node (lf 87421577519247) (lf 123151745499164) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441185969645944864) (lf 125358016593996) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076773038304280612) (lf 108861046964236) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227975) (lf 140753059119208) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335889) (lf 3539327) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 918829986595848236) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 126458870415456) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 108861583835156) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 963872583764852794) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 7896134300734210031662) (lf 1482805) (lf 1482805)) (node (lf 963886882651390098) (lf 1022413883174158368) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 14020088513050675347516) (lf 7969786161343779700768) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797333) (lf 138549069316124) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 8412634134196832010298) (lf 4094124077) (lf 4094124077)) (node (lf 977398781112287384) (lf 1859678) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3375389) (lf 140749837828144) (lf 3375389) (lf 3375389))) (node (node (lf 6509830161) (lf 98966650126380) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311491) (lf 9298122896727891165262) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 84671925010446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490133) (lf 118760007204926) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1646745) (lf 1089564) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 1008918473160097836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 1022407284762116108) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056439) (lf 972878684648833046) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 954876376337989639) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 9298122879135705120814) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070630109380) (lf 1022413883576811558) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141304358953151) (lf 108862389141536) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 50029725442059) (lf 1008905279020367900) (lf 50029725442059) (lf 50029725442059)) (node (lf 68723570810925) (lf 117660227125306) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451407) (lf 1153002877862707212) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457327) (lf 118759067680816) (lf 3457327) (lf 3457327))) (node (node (lf 12013854883) (lf 954865386187817018) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 8265105231896812109908) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 140749837549582) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408225) (lf 140750776680518) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 127004935774371) (lf 963886879093735508) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490512069) (lf 139652204838996) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 828750302298767380) (lf 2056431) (lf 2056431))) (node (node (lf 42333143965709) (lf 116557158711340) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715651726) (lf 139646433181740) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396576851988690042896) (lf 1022401787740766228) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852564533) (lf 7010510430214329516058) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 14362386518) (lf 1220629) (lf 1220629)) (node (lf 1396149972701069334) (lf 112162266251316) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1108004270019068102) (lf 124809066774616) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3514795) (lf 140748494979108) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477269) (lf 1144027563506122780) (lf 33537319477269) (lf 33537319477269)) (node (lf 140200551866543) (lf 8486457149184428113996) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214162190496) (lf 846777894411141132) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522875) (lf 972886383511928902) (lf 3522875) (lf 3522875)))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 139648580960346) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 1135030259721961562) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 1153018271562596372) (lf 16980484325) (lf 16980484325))) (node (node (lf 96216999387275) (lf 954862085975212084) (lf 96216999387275) (lf 96216999387275)) (node (lf 434227) (lf 9371756733043346669614) (lf 434227) (lf 434227)) (node (lf 5839167571) (lf 124804636852246) (lf 5839167571) (lf 5839167571)) (node (lf 1024123) (lf 108861986488346) (lf 1024123) (lf 1024123))) (node (node (lf 10256777027746147745798) (lf 15436128358) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399648939) (lf 9371909858729212428340) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 15235334214) (lf 6510288921) (lf 6510288921)) (node (lf 3326223) (lf 1153025969352065062) (lf 3326223) (lf 3326223))) (node (node (lf 7010483411371519295630) (lf 139646433181724) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4765294659) (lf 138552156323916) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 127552744914956) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457357) (lf 891816086621175868) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187975) (lf 2953019397) (lf 1187975) (lf 1187975)) (node (lf 3959775267) (lf 11677319212) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323533) (lf 126459138850916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712428351662) (lf 9932881940) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5435957263) (lf 12482723845) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950764785700) (lf 113261375242286) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 46734814781461) (lf 1022425977802244128) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513900345131196) (lf 855785095008075808) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805780631) (lf 112155286667292) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504349) (lf 7896134307331279798330) (lf 33539064504349) (lf 33539064504349)) (node (lf 12765696389844703002650) (lf 2097403) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244321) (lf 846773493277622320) (lf 3244321) (lf 3244321))) (node (node (lf 88521290481808) (lf 1294380) (lf 88521290481808) (lf 88521290481808)) (node (lf 7822338331541218279556) (lf 13825163342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274597) (lf 91268994875406) (lf 7047274597) (lf 7047274597)) (node (lf 3227993) (lf 7969930296323065118788) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1006739467) (lf 139646903238684) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 1008919572671741996) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 1022425976460066828) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056419) (lf 7305757412386998288406) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 13825515598) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 11677679662) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 1022435873809694758) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153061709118619838) (lf 118757993938976) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10404224881745549475850) (lf 927843783054671900) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685099188) (lf 1026922976333479994) (lf 12685099188) (lf 12685099188)) (node (lf 53332690018385) (lf 1153006176397639692) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 17181311024) (lf 3309873) (lf 3309873))) (node (node (lf 55528894308389) (lf 12483543098) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 9371909876321398472788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 1153025967741452302) (lf 893027) (lf 893027)) (node (lf 3375461) (lf 13959413840) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 548875) (lf 3539301) (lf 127557845188696) (lf 548875)) (node (lf 125906229436579) (lf 1008918477321011276) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1135023662652145748) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 9530228750) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 116558836850772) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 1026937269984591916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 1044959917515800588) (lf 113813078204559) (lf 113813078204559)) (node (lf 1728691) (lf 108861718052886) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1008922873689800788) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 125356003328046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 1022431476434206768) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249059068) (lf 140748226543648) (lf 17249059068) (lf 17249059068))) (node (node (lf 102265185853586) (lf 1135009369000722460) (lf 102265185853586) (lf 102265185853586)) (node (lf 516155) (lf 125356808634426) (lf 516155) (lf 516155)) (node (lf 1585320401457315872) (lf 828752500785184780) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522869) (lf 972880885953790012) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 14228373588) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1144031961552732246) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 6936714443421567451156) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017446539126980612) (lf 138547391594540) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719401) (lf 1035953265466703916) (lf 3288719401) (lf 3288719401)) (node (lf 114912858316945) (lf 1022431474555158548) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443547861) (lf 96767358402586) (lf 16443547861) (lf 16443547861))) (node (node (lf 83417800140907063963435012) (lf 1089626) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416516248) (lf 7896161325630509187124) (lf 12416516248) (lf 12416516248)) (node (lf 1108003719927611542) (lf 127558584041576) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227913) (lf 792724800190939174) (lf 3227913) (lf 3227913))) (node (node (lf 10478020865789331144716) (lf 14227767324) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139650795946142) (lf 117661435084876) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876195) (lf 140749837533196) (lf 1876195) (lf 1876195)) (node (lf 3473729) (lf 14497022040) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 15302115428) (lf 15637749925) (lf 15637749925)) (node (lf 927853687049044106) (lf 15435874394) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927759) (lf 12349243412) (lf 7449927759) (lf 7449927759))) (node (node (lf 113810124955787) (lf 12080021509) (lf 113810124955787) (lf 113810124955787)) (node (lf 417811) (lf 102266258800686) (lf 417811) (lf 417811)) (node (lf 6107586627) (lf 124806919045146) (lf 6107586627) (lf 6107586627)) (node (lf 2089211) (lf 17181130778) (lf 2089211) (lf 2089211))) (node (node (lf 7895918115861830975622) (lf 17046683655) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150620029098) (lf 9371954894725486215220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509769) (lf 124808529166416) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211543) (lf 882806693846089776) (lf 3211543) (lf 3211543))) (node (node (lf 855771350710796430) (lf 15301640220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14161600707) (lf 116562057658446) (lf 14161600707) (lf 14161600707)) (node (lf 13208364209916567371814) (lf 7010429358823966933006) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3244369) (lf 12617236540) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253509) (lf 102263507337244) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 1008905279020367916) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697804) (lf 138553901154406) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 84672461881366) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 927853682350473292) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447603) (lf 8412670156396781273134) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307530437) (lf 1044959918857977888) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 140749837697056) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563877013) (lf 360476) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 9298086856935755857978) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034767) (lf 828740406157099020) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 1153025970023153712) (lf 3162407) (lf 3162407))) (node (node (lf 123156108083344) (lf 11678236718) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630279) (lf 8486529207877977800782) (lf 1630279) (lf 1630279)) (node (lf 7047258153) (lf 792711606051405838) (lf 7047258153) (lf 7047258153)) (node (lf 3440987) (lf 17181474884) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 15570108510) (lf 1204357)) (node (lf 8412526037914533249156) (lf 963883580558852174) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 123159530176596) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 828744804740546580) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 1294341) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 14362001452) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781587041621250719886) (lf 1022407284896333838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958565) (lf 140747555454998) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 14227767303) (lf 14161191059) (lf 14161191059)) (node (lf 4228276263) (lf 9298194936729743179822) (lf 4228276263) (lf 4228276263)) (node (lf 52232641372183) (lf 1044959919931719728) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249042656) (lf 846777896021753892) (lf 17249042656) (lf 17249042656))) (node (node (lf 18143888236565) (lf 13690830876) (lf 18143888236565) (lf 18143888236565)) (node (lf 1040447) (lf 138550948364346) (lf 1040447) (lf 1040447)) (node (lf 123709622460577) (lf 91268860657676) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473719) (lf 891817192172601406) (lf 3473719) (lf 3473719)))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 1008923974879150166) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 125358687682646) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 7010510426915794632724) (lf 1941613) (lf 1941613))) (node (node (lf 112159649513604) (lf 954858787440328750) (lf 112159649513604) (lf 112159649513604)) (node (lf 11215841098488869093392) (lf 1135033558256893996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556881) (lf 1022408384944848918) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783959) (lf 12349292570) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283283) (lf 15033475168) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665770) (lf 116560312827956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348809) (lf 12617277500) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 12349390886) (lf 3195149) (lf 3195149))) (node (node (lf 88521357582479) (lf 1035945568885194780) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094042145) (lf 9298167931624653324364) (lf 4094042145) (lf 4094042145)) (node (lf 1876069) (lf 1153024868095590412) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 15570763880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 139269) (lf 3441023) (lf 139269) (lf 139269)) (node (lf 1400875) (lf 1135033560538775654) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386380) (lf 1144052852273938522) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449731119) (lf 104463537258516) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 1144013269854748677) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 112161863598126) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1044959918455324698) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050675347516) (lf 6936768493214165762080) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910037) (lf 123155906297884) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 138550545711156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008925627905638600) (lf 124809066037336) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326231) (lf 12349472816) (lf 3326231) (lf 3326231))) (node (node (lf 2214830097) (lf 16912449564) (lf 2214830097) (lf 2214830097)) (node (lf 55531042086981) (lf 8412679181188222074958) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288199) (lf 1153003977508569102) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391829) (lf 891817186132803646) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1384593) (lf 125353386082332) (lf 1384593) (lf 1384593)) (node (lf 26941055082509) (lf 1008908577555300396) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784583) (lf 1022398488668962828) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007267) (lf 720658410059857942) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 13691297868) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995733) (lf 8265105211006091182126) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307415701) (lf 1022435873675477028) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544365527102) (lf 104464342564896) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 11677319196) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 116560715481146) (lf 8389107757) (lf 8389107757)) (node (lf 69825498701903) (lf 6493920523659648335884) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457325) (lf 7969930285327948841008) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 12080889908) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 138552290541646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 936849887092932622) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244383) (lf 1153035867104346182) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 13825720398) (lf 3154452519) (lf 3154452519)) (node (lf 5973352521) (lf 9371972926716181774420) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 84672327663636) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 138549069389948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 126450683035692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1022435872199081998) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 720660609083113498) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 117656670388310) (lf 12013756563) (lf 12013756563)) (node (lf 170428463464486) (lf 7527109350565335220276) (lf 170428463464486) (lf 170428463464486)) (node (lf 119311441649815) (lf 124807321944126) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326211) (lf 140749837729828) (lf 3326211) (lf 3326211))) (node (node (lf 33537051025429) (lf 113255738097692) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705583) (lf 113263388508236) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709555343520) (lf 96766418878476) (lf 123709555343520) (lf 123709555343520)) (node (lf 3440955) (lf 13154844740) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 1144031963700510806) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 138552827412566) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 7010555462912068419604) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 11678048302) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318457376912) (lf 8264952088618760306734) (lf 97318457376912) (lf 97318457376912)) (node (lf 1008921229322158224) (lf 1022431474689376278) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25233883240) (lf 104463939911706) (lf 25233883240) (lf 25233883240))) (node (node (lf 954862087049461892) (lf 15301910628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 8486466143189543338036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973385289) (lf 15235317828) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 846767995719483430) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031895) (lf 125351037190172) (lf 105014032031895) (lf 105014032031895)) (node (lf 175926021586976) (lf 9298185946023162839116) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678076771388835266596) (lf 114358605185036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260743) (lf 104466221613116) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598033) (lf 125353386082309) (lf 598033) (lf 598033)) (node (lf 3154468899) (lf 963865983540641836) (lf 3154468899) (lf 3154468899)) (node (lf 112713566560397) (lf 138553498501216) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 8560181044298291658772) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140973581) (lf 102263507599418) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834773) (lf 927837186790375470) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 124806919094304) (lf 1744981) (lf 1744981)) (node (lf 141304224719037) (lf 96767761055776) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5972893717) (lf 139648580960284) (lf 5972893717) (lf 5972893717)) (node (lf 4094124061) (lf 112162668904506) (lf 4094124061) (lf 4094124061)) (node (lf 1008925627905540248) (lf 15571116136) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490077) (lf 7010609521500759752752) (lf 3490077) (lf 3490077))) (node (node (lf 10625756950164750401552) (lf 10603937836) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125908377182403) (lf 9371909873022863589454) (lf 125908377182403) (lf 125908377182403)) (node (lf 8781695141208057757862) (lf 6493974567954688507918) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424599) (lf 12751454270) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646761) (lf 229383) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 13690830892) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465414) (lf 1022408384273760268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023651) (lf 12349259798) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 963883578881130574) (lf 14026940557) (lf 14026940557)) (node (lf 134702859493557) (lf 9371909855430677545006) (lf 134702859493557) (lf 134702859493557)) (node (lf 972894631594852500) (lf 124806919143462) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141304358887615) (lf 891800693458386976) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 50031738724379) (lf 12080021532) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570810909) (lf 9298122885732774887482) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418639) (lf 82472767504396) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178801) (lf 972874282844225584) (lf 3178801) (lf 3178801))) (node (node (lf 8338730055520019054755) (lf 963872585442574394) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 8412679184486756958292) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541313192) (lf 846754801579950094) (lf 128108541313192) (lf 128108541313192)) (node (lf 3440993) (lf 118761215164496) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 116558836482132) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399367) (lf 1008923970718351446) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 7969714097152671875092) (lf 1958091) (lf 1958091))) (node (node (lf 42334217707533) (lf 123154228576300) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 1026943867054456876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396644407632502259728) (lf 1022405086275698708) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7852433461) (lf 91269800181786) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801122323) (lf 14362402902) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716906541208) (lf 9371864822732938641460) (lf 101716906541208) (lf 101716906541208)) (node (lf 972895731106496662) (lf 118759604838488) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567))) (node (node (lf 33537319477261) (lf 963886874261880860) (lf 33537319477261) (lf 33537319477261)) (node (lf 140200551866527) (lf 116561923440716) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 855785093665898508) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 13289062470) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 15033679968) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 1144037459110920282) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 846777894948012052) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938927759) (lf 963869285229969460) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959857203) (lf 7600896323561772761134) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 1044959918186889238) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 114359544709146) (lf 1040507) (lf 1040507))) (node (node (lf 118207768879251) (lf 15436144742) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399648923) (lf 1008905279020679220) (lf 103916399648923) (lf 103916399648923)) (node (lf 103971162662587912732344344) (lf 124807858077766) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195157) (lf 891803991993270310) (lf 3195157) (lf 3195157))) (node (node (lf 720663361889681550) (lf 15033171996) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13356277955) (lf 139651667968076) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 17181016076) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490125) (lf 7969930291925018607676) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253511) (lf 8925839388) (lf 1253511) (lf 1253511)) (node (lf 3959775243) (lf 837768490630152236) (lf 3959775243) (lf 3959775243)) (node (lf 130305886822541) (lf 9371981942711529554020) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 127553281785876) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 12483338298) (lf 2214731789) (lf 2214731789)) (node (lf 11363716799950764785684) (lf 9298086850338686091310) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48933972254741) (lf 1022431475360464928) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153060609606975676) (lf 882806692772347936) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416393367) (lf 6040158236) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 927843783860142138) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696389844702937114) (lf 17180680286) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277089) (lf 7969849220534656024624) (lf 3277089) (lf 3277089))) (node (node (lf 1008894837821472912) (lf 138549069316140) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412634141899923931268) (lf 1135020364117262414) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 747675609777618958) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277145) (lf 8560226106682844512324) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1812045835) (lf 102265185673274) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 13825065004) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1022431474018287628) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 7969840199041750106134) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 13825531982) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 123156980039726) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070629994644) (lf 15235072038) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1153061709118554302) (lf 972865486751203360) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10404368996933625331722) (lf 963872580610506780) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 138551150198964) (lf 12482986042) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690018337) (lf 6493974566855176880140) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 140749300285488) (lf 3375413) (lf 3375413))) (node (node (lf 55528894341157) (lf 1135009371282964538) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1008922871206723668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 108861181181966) (lf 893003) (lf 893003)) (node (lf 3391845) (lf 127557308317776) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p31940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb636183950dd9416e82d87e2a1431b14850512581f207923ebc82f0fad3c767f485b11e39448e3d5879ca2431e3c407c819101d428e36183952145447e15282869093212485a511d8fea161a88dd05d1075446636183872145445e2bd870ea22b13142b2855aa22703f425c911180ee0ae2887c83f0fe9429e2d090a6a21b191437450578ff2415a885c43d08c1415636486df0dc219cc82a51098ebe441e394805aa20b091c2fb50ef8a8243ba881c6c9073a1bfa390c7210ed120563f286e88c23205430851018142370287fc6af0df143f635e86ec8e331c6441e50a5814236ea3f2c6c110922134390871910761f9485285ff0da542de36084350c6e42da87dc2630c5943e616782d1218218b287bc6c904c60e7432c87010cf60d3a87ac2b31ef143ce0648490a1e30f6c23050ef89961482876c6730d0e13e2875c6c904c60e7432c83470cf61c02874c84b0fc5415e3609056a1cf181437446ef8d7e1bba872c6bd0c720dbc15286d3076a438e41e883f0f451fe635e8849109a1c8438c883b0fca438a38ec71d0ff1438e2af855d0bfe1984366414d82220532870c38f1fad437e1c78fdaa1bb1a8c27c45538a56144a2a7c54f00ea154a292c4cd099e009a15ac6c9073e1c02159c2b500de0aca28fc5250cf2147a375c64d0d7e0e6437550db888a110c01350d98d7e1b3486bd0a921ab1afc32286ea8b9316842e450d38b52194c1fd86b10bb143461ce86faa19f090411d85baa19b16a42d68224902718441428813107e1dca865c71d0fd5432631b90c78aea1afc86286cd10761c844248e26a18b15d421b864b0d7e198437484b50ab5430e41f87e4a183110421f8026896b12d43f250bf80460612406c80d109d42f62d585ad004d42ee2bb86e88f7b20643de50b98c821b8285bc84d0e321f94424872110761b34330855aa16b1afc37550b38c7e18b2858c5a70d4218f42dd50af8d7e0e3c37550ad8192098c1cd829ca157098c14e50a9a13a2122406c82f1019429e1f485c8a14b1b042ad86610da1428e161832e8dd31afc37450a18d461b6a84fc7e3213b212c41d477590321dd284dc7751032214284cc2230caa089a84bc049044619548364729902e1ca284ac3bf07fd0c3601b823b03da083a181c3030ce60c32849c0f903cd424639f908f90721d6a02ac10f021a1a22028c05500a201fc051508d85920d1a845c67b0d0e1472844c03502ca01e2843c1ed0419421602583c5087a0ff2841c41d083e1182840c65320ff10f4316507d809208fc03c507b821604ca83cc10b02ca04ca83bc16903b941d6025842300f10fce1f983f516b941ce2d486c70d5a1a2218fc2f3063d41c608582f9026502ae01980aaa0d70124835506d847641b2837c16903c941b602481ed044d41ae113801100f141a6024823d04511ec641b87b0895b12b403c46d58e4220ec36a506783fe0dcc38d50658d8a18f435086dc9003200436a883b0e421e4c40d832f0c1619aa400c5fd0c0219ac197876d903e20bc3cb471b879e1a6c050859f0b6e200438d876d0f7609e43078450a0c712f42958510a0334064623506183a6161a82fc65b092941764258792a0b7212c3f944b58e322132258c4b100e212d282cc4990866113a811c3f7004d406e24c8588a03327345268c6920321c843d0901b02de05dc5c686c920b6074c82c834f04c62c341c89022a0b70e141cd8b0d20472ab480ec2a52039406e63489cd20321c843d0901b20462e323cac6bf0f2a1e6c38c871d109a1fac82bc6e90c0a157a13cc63b04f1408e0e9835707160eca80dcc69139a4064390883b2036408c633501b98d2273480c87210ffa1fcc3e687a10eaa15a482b81d30b0e14a482c901b06a20dec0d181a5155a2d2c08e8125014230645dd84ff07960f6c62e903f8b3e1a7431a903ea0371b242b486bf20360e14823884d0e321f942af843517761904371505985922d2c1b4838f0765415e34586a50d462d2c60c8535097e049427150558c320d1a80cc56910921f8c35f86ed0dd20e1430290190abe05dc5c6505385920c2a2dcc5a70b7141463a488270e71389e35f864b0dd11ea60928e268e3f1c7c3d4504fa0421fca826c3d5004d408e35f90231559412e2d383db0b7d412634c863906ea1b3a823c6bf0dd941164269043907e1e5213cc0a104f1410615f832ea07f07fc2db503d86423b9a81dc4990b0940e621485f6a06f1afc3f187e50e421c6441d884d0d9a17ec37450198d921afc37490190c0a19342af8b0d02de098c1a750358e6a20dc3e1501b8d92406c1a350338a6a1ae2191c6bf0c9a09443758611109a20fc4094321864601cc19050318d1a18dc367502f85860cd2816c53120571a4c35c50298d8212fc2ad5027854a19341c883b10dd640963d090219096212280dc6c9069205bc55686210d82406c6338639204620ec39087e30abe40842ae50238c721b4c1bc89cca043181436084c50cc230cc366883b0e4221243748c690d5e1c0280dc6c9069205bc30c86c12036157425f8c19203f1a8c371501b955a098c58687e30e421e84152901b139a40760e9836d0769406e1c68b0ca0330b3c49f86ed0dd20e141cc86430c9629345868bed04c60324150829d047a089a0f1c36d014206920f0c1e100da078a80bc3c5080917c60368073057117be2f780770be1) (ReplayFast.packedGroup 6 0x409a38dc63b0e3520962ba8e2690471b0c8204821807e2f9240dc5a122b9206635f909c902f1b0488a4201805e0802408c6bd225520260b29070863f091418f43338d860cca2d9c59f0b65049e01681268b8b16842e243d180620f42053c02b014d028e01580a2814b00ac052413d807e04f2095c02d025502d601e80b4817300f405c40bb807a02ea10dc041043504a601681288fff1b0c81743ed80860fb21f7c04307dd0fae02183ea8b8f16842e341eb907e07aa3b5c83f0ed51f3e41f87ce8ff720fc3ff472b90961caa3e4c84b10111e2642587888e2b205c38a4733902e1cca3bdc8170ef51cee40b873a8f6f205c3e447b5902e1eda389c8270e251d2641387488e83209c3a047ab904e1ed23c8c7ab0f211e1e3d587868ee31eac3b847d98ff61f623eac7fb0fa91efe3fd87be8eaf1fec3ab4611903218423e8c82f10591e0e41787828f5f20bc3e8479f8f3e1eba3f8c79f10211f863cf87e08f971e7c3e547b98f3e1ee23bec7f10ef91c4641c87108f5b20e43d64767906e1d9a335c8250cd51d8e411866a8e5b2084335472b903619aa0f5c76303d5016e396805a8e4b1cac02d47238e4a016a38bc72300b5002e38b800a8e2b1c5400547138e26002a388c71100151e763ce87ab10aa1bba197c6c3065d0cde361833686631b0c19843358d860cd2366c6bd0d991b4e35e86d2a0631af4818455f8d82157a2b1c6c10ac5156e360855a8abb1b042ae45618d8215822dac59f0b6916de2cf85b6a0cf18ec833447d809611f2847c047211d440e32c9102a1ff1b1c87f50978476425a84cc0492131469607a80aaa03f1b1480f50cf8b4e433a84ac04b212942b632d90ac829b011c0a650b98d8a42e285dc64b21754236364908ca10f08ec8435079806a41e283dc03520f5468e04380aa84470124111422580920892113c049044d08ae024822a8803012c2004405809610121ffc04b07fd0ff602583fc8807012c20150178096405a37ec6c70df91bee36386fa8dff1b1c37f46f98d8e1be2380c6c70e0108a60248228841b00dc106434f8d920d3a36fc6c50dbd02be01980ae83ef16b40fb43c98b560f2209bc035026d04d601a8134826700d409940cf808a033a069c04501a517662d485d8828f011c0a34149808e05220a5c0470295034602280d08197011406540cd808a0332056c033015902c601980b0828b011c0a24139806a04e22ddc5a70b7516f62d385bc8baf16a42eb45d58b5217522e9c5a90ba5082e01b820a842700dc109420f806e083a108c03704210f7e01c83de87bb00e41ee43e380720f8a1f0c03907c10f9601c83e4868f1b241a343498d920d221a5c6c906950d36364834ca0931af482445bf8b4e16fa371c6c50dc51b8636286e08dbb1b1436e46db8d8a1b6a5c0c6bd1701433602490cc8123032c04780910c59468658882a51561467e20085ab078e1a228cec6890236465a8cdc62504d2099c344919989a2134c01351978c4a188c04b90bc888f008c00d844688fb11f41e283fe97031b043618b8084eb18d40ff82749e7b012c28f4dfd9bfa09fc79e5195899613ea8c9cdb11c9e066c7775191888a031c04b518f82d6079a8c6c18f033635ea8c5c43d09213f4e72e819b1b753f3e6fd8fd308e23f3a8c4c013002a0612520ca4103a6255236ac6bd0da9461e2d08649230d443e1cb8848907b443c41e51878432171a424c64d0f271af442447218e421e4a8c2c6950c621b3e35e86ce8f1b1e5c417878d0631460e3c2876f90321dba8c0c437205133060ca8cc0a2ff3a4c70d81951afd409681283b2a2fb0864796517b84b24462368c6bd0da145e610c9168a083096482051779c4606546c251759c4636140ca8e98a13b13142b9855c90931b3c84e88488f8320643e051738ae61ba236ac6d50f2545c6423871f0761435e35e90d70d9d200e0ff8802a2df0afc16e516d85a61a22401c6350b3e1a741b382bd0b6a0b7440188190f0945ae12a8355223145861529160a2d30af418b51678eea1e623b6c76d0cd508be1178d00a2a7454c02d40a980b6454c05451659e2e16c47cc5163a0ba1e828b0c25105091f8e3f1884b0fe6161239ac819100502de01e88370e6a02da8afc03d016d457632285c48e4f209c393805a8ec31f2c0eb879f0ec1456e24f9139a272016a8acc7db0e8b20dc3a25157901e1fa240ec83f103a19aa8aac50b11f1450e0eb91430e911cfe41c873ea2a745043924be5820204f25e6cbcd0aca159c2b48bd6979b2f345f2857118552f362b9857517992f665ec8577183d2f86613856b17c145462b6856f1795423e0b081448e5f423c397514f8632213c8a6c82f0f19452e1b48a6b86da29aa8a4c69d103f20bc40f866a8f0320fc3c051478eb2451641b87348fbb1f748a1c8270eb944ce8a191331849450e2b9857717bd1f163e2914190721cba89fc0fb00f144f601f874702791ca602d87290fbd44ee02d84a122731c9c41387c6a26f01141504765904e1d9289ac0f100f11fae81283b08de305b403c41898ae613142ae87eb0ff61e6c42983330c0e1bc20c3c1890036061a899c57517a944c681486970bfe1b3227fc3332252158a100c235040113de27b867109fd44be1e383bf09e944b603a84b6a25718e41b786d2a1a31b1c32c90d0a2531e743d587eca24f1b1c35686510df5)) (q (ReplayFast.packedGroup 6 0x4d8622d80f7003e02b208bc117010e0cfc0c5535f8e821ce29aec1170d114d6e080812883e307c410753598476088a9abc48308054d562778134a6a7145c0a45351821604d29a7c5d10bed4d3604380aca697024c0c2534980fa457c0529347a2821cda9a2c12725e204f205cc07d01714d0e03685568ea304140bf813d0e921d429a0c08501d6033299fc667208b42d4822832ea0474664989851d0286408a99ec24504194cee15e82dc8ff315a43fc5339882e160c073915a87470e8c06483a4a66f1f4435b52298ae648a299ac4c5097a301a537ca6f06de2e12999c5310aca1442998c35712f54cbe355852509f54cb62fd90b4a6571cac4145329858620ba769c0db01b23b4a993c16505ea0ca2992c08322bd375e07380dd1bad38ae0168031005e38aa991c4171a914c860b2830aa63f34ec67e85c31aa14c7603a8077064d4c3e037930ea63701bc0368328a633131425e8c08a62f1a3435b88311056203c38c85c50bf61b3a98ac15f064d2cc6348869316614c4e8cc8520901b4354406881aa62319ec3438520a61f01b4193483f883a20fa986d0d52617479c984c7d1109d4c1e1a9836706d2256a982c36f06b20dac52f523f85920d3491f8348a60718e4369530182ce04e297fc3691dd94bf660e8bbf16a2318c8338ab2a5f742a436952f985a20d3297bd0a90da14bd62958125097a138a979c0f30161052e0ae814aa5e31cfc3a352ef8ca618b2976c08703094bae0468184a5d303ac05852e78f060b7a36ec6a506f60b2436e861906994b9615e92e3824a0b7a970d03117554b7e24c8ba6a5bb08dc88352a58d1a1b423a1c63325491cce3998742a5b70d5c1b68a70a5b301b415b52d784c60d3a96ac43508a14b4e3268afe8eab43a43aa52d18fee161a967c5310a6a2fea966d19b068d1f1615e83672559029e3e280a6a5970dc495941478222051a964c2bd06314b1e5b2849916ad4b16310834ea5871aac34452c18ca61ac41fd85d2a57f10bc2fc52bd824a27422dac1ff0d3a16d295dc2bd103d4ae63188b86a56f0d7c41152b58c9a1bba959c6970da14ac635286dca55f180436752ad83fe0b72944c63725114aae318863915514aa625f855ca54f19641ce8700a54b0f3c2db52a38e321b3a950c36b07654a7e21b864f08f53bc619f86889d333bc419d8e98a53b1b348549046a537466c1a6526b8dfa1bfc33d926aa533129494bc43d245f194c91752958d5216e2949c085004d4a463268b0c831305dc0c451fd8d3247f2947c6b10bb1473e31b91cea51b056c0a2528b84320a12944c63914ed44868908316a50f168440f528585920d223fcc7f9208d212e327884aa50709a41a5528186ee1a64368527f8fa21ae293ec72b107549ee3938738a4f301dc03985588aa712f42a952778d1a46ba93ac4c5097e2fea939c2c3066149c69388b4f06ba2e3a938c37706ca2c62937c7870cd549b611f8228a4d718841a352698d4e10741ef526789f213dc35383dea4cb0a941d85263899613e2930c169064d497e1e984f4a4bb0dc4369525b80da12e292cc2c9060d495e19d8186a4ab1abc380525382ba0512928c06d0ab1493e2ff86cca49b0dec371524b86aa095419952498cb618b2923c7d10f2d49162959047209e161a921c33b074949061648688907b1a5c29586d1107a161a91fc263074d44e689c849ca47b432c91dc853208d48e642687190d9948de31886950d9948d613382690a4948ce04480aaa46312fc416522f87f6122a916c6ad0ca21be2915c16f069d48a634690e6a44f18e41b786cea1cf40dc2ad85ff0c0a1b3485486e8905b1a5c41690370ab6213487352258a62161a911c7ab0f8d488681090e70ab516ce39a85b2a43f0074169521d8bb60f9c2e9521ba196157290cc5db242f14a435a5215a1521b3a909c6550ba548460f8820aa41f0efc1fe520da2360cc23e9c3cf09c211343de87d2a41747fc4155209848217e2903c4cb09e902f613280bd053948161ef84f4a4070904111520185d604ca731c4df1cc547fe861855aa3fb0ddc367479f87a21e7c02d51fb8c7a1a8436d51f98f9220a28fbc263054147d68658762a38f18f48e351f3811a032a8f8c719105547be1228326a3db12ac2cd51eba082008c1ff51e982da15628f3c68f23cb177435b51e3849a17da88ec52b105a44728f0c6b923bf1f443f34261853a0a7c1308226a3bb14443eb87e6a3b7059409951d984c60d1a069c08d01a5475e2d383db09f6475602a8132a3a71774817c633205d474642690c3106d473e84f86cea39b18e436751cb879e3f9a416d0c30e3220b28e4c7450e2d471e35085b8a38b0f6c26585410d4e13d28e1c4a5238310f4878c63f21e146fe04680cca37b129421e848aa377090414c51b9886a205a8dbc65921fd46d632c86fea0b7416c2c351b38b6646c627087d5100946be31b86cca35b18fc35383db0b7146ae31e90a0a35318dc895909f0d99034607880d0a34f190436e515d8cae43fa898c6410db544ae2629115886a156a84ec4370ab541c634885350d69410628f851d09a60512817c3cf0b6540a629886b4a04f092c2fb4be58cae1be2425c2510c21123630f848c907f0efc20048398a5a1ad241bc435205102a601580a889ff1b0c27f482f8d7a2002048c045012106263618188905b1af489848278d7e) (ReplayFast.packedGroup 6 0x4cbaa62c49307dd530e00d80aa824f049c0eb54c188461002a5fc0f3015552f61df841d07b915462138550a97701fc05254b98d5e5252a5bc40b07d5450e0a891430279079607681e4a96b185c24a54b380fa035c8af54b182220522a57c24720e952b632b86fea6c7010c9b154ab801e005403c54a9801a004c03c42fb80aa04d2174c2fb05d21a22a53c40b08de126aa52c06d00e2155c26585589017207440585c88f3f010c1de879ea72705549c954a38232062aa50c2f520f1527e044808b0c59505e11d9416a93b11c48af549b877a170c1f65499837247ca9aac10b26a9525e35186de8f67132c2934485806603cc03c40a788220374225807d014e127223fc47f090a18b23d6c409077a0fac1e8c3d10f5a1ecaa4ac6570e01208e1a983891045524e1d08222a9230e3c3f590b4a25b01b4896534f80e601d49a747dd83ae1f7429f548f804a083a96ec02f02a600fc20d92dca91b100c20280712917007c0675489803a032a848c06d00e21552094c1d7212204a2a43c2fd0651521604180b4a907142c65f548187360612a3fc08d217951f61c38a00a71f10ac9c74cf38b5217745dd83cf183133a62d38b48845f33a41178cf2a8f703ac04280caa6df4dbc38b547980ea4dfaa3bc0e901b632520adc15b021204d2a3ac16303cd51ce1d08700a8e3058c07981e6a6430c84990832699d308dc1198ce8a8df4c2486a4c7f81be039c63f498d931a17744c5546d89be2fdaa35c01300ba02b2a34d44f199d4e6e17c939a9a1f09241934d01810a033a67accf51a1e08c46804cf5847208cc67a54678e9604f2a32cc430ae22fa2a30c07528c1518e2d48c32995305440aa8cb9284632a2a30c07706512e760ae81b103b90cc60b1813883470cc40d187570f352e6e5ce85dd1735517e0a9850922b304f48ac853ea8bb042c09b40a38322028aa11c15b2845028e06f807f01461cbe39781d6a737169c2d6939aa8b73154a2cc5dd18a1515e82e877ea8ab006c0564cdb8b62336aa29c15102792fe6021803f19692fde2d385a917f217745fb54518cee1a0c290544f8b4e16a4a26c9cd0bba271aa25c0c1092151260e98952a88f169c2d485eea88b10bc2fa9443849a348aa20cd450b063532a1fc3350c1e15828d9c633079e46caa1ec56510cb13142ae486390c6219403c543b884a0f7aa17c035285d50e60b28138a86f21348218330a86b320c0cd8caaa867338c641819b032232ac78c8ccca8631d9c38b539b848a083a6a7c15504664e6a5ecc6e5179a2f6265ecd3f1a9e142c65e542f8216021c85e45f38b4e16a403a80730be550b603781e6a8571fb48918330a85310dc2af5427885a509607e84b6a2c71a843714df5a2c60ed26e7c03f1bea373a394c7290a7d0b4e0fa82d2a6a705849a95423821204caa10c3bf07c1507e0a4941d8a32146c3444df580823784a0e93151be9507611f8df4824f1d6c39f8126a83708fc11354198212056c0a4541783da082aa0ac6a322614cce2629332a8270b3c1338346a823176490185d2a81f16fc12385b89e33059c83d4dad9b5a3c641378f5ca81b03b48f9540b808e01140e3540981f2463aa03c4c50ac550161c7904724fe213aa01c34706a21b42416c4bf0aea20b2a00c24504254ffe2d486b125854ac61bd92b0a587132c96151cf90521ae2895d1cf2255485690a86e8a7fb07fc9eb53fb898a4fda873c4c521cd4fe684f8560a7ef1b3484f909ca7eb195c15a53f3a3e21ad2847c3fb25824fac29385d9211e09040108222a7e347c435c53ef8f9220ea9f6c06d02894fae1fd86b10a394fa61c790d4a10316a48404e639fd2398c80553e7a246215485a504b8d4e412a2e2c6b523f217129f2c65709154f8e3c0882aa7c342d4303832ea7bf1e0c3e8881f05be136c35c53dd8d62174a196c60b065a20729edd30921694f661908f54a3db076c8f653d7a6760af493753d58f7e20129e9c2bd0e554f4684e93cfa196211436953cda13e15729e5c38722d64f268b183b0a78f095419753c58ab64f0e865885327830e3c82353bf8e0642829dec5310d714eee1268326a217129488553b987b618fc2df82ff09f94ede17f84f6a76b0b24829830502ca04d29d9c4cb0aad1fee3fd882a8b6716cc41853b18d320d7c36753af8d2e1b329d6d01918a94eae25884b901e2125209fc021003604fc98953a980aa4e72977c40107fa421497753a78292045608a81130d114e9604280eb01554e8e3dc873ca74303b40d581dc88d70404095446388d6185c231476181ce1d8424d539f859e099c1a6539d82c604d29cdc0df005600fc08087230e7e4e529ccc6190c56119a9cbc021003a062a9cac19b02514e4e081818f02511d3e35485be89271ee43a7448d891a124a9c8c6510e011c96392877d8efa0aba9c4d3890bed4e3e07e84b8a71b03dc25b538b80ee4e260398556a5b301cc96c5387849217c4193538582d2079a8c5c65723154e0e336867909f14e060b5937926ff01c40f3537d8cb20e8437f537b8c26187c233537982d6155a9bbd3770aca15ac56b537795da159c56a5375a0ba4dce3d083b2a6e305b4193536f8e8a20829b6c07700de12da9b5c2b31ef902de04180b6a6d30444847536781f20adc03981e6a6cb03cc8c75363881e1c9a22ec077056d115622a845d0c5913b627384ed0d11))) (q (q (ReplayFast.packedGroup 6 0x346c3d487032ad91ea61c28d1b2826545426b941f18ca2ad458a82632a9a0d2c5a9821103fe0d9c4e9945d0f512c561c68b14a83f0e14abe91d90ce653c426b9551201f2d4455989d118c6419c5df4d1baa2a346c8079590a3c303dc8d1500f87060e148f08a51186b098c164834f02de4e4495385ef0cda19dc357941f17de30d46258c61186e17742b8900eab27421c14c82a10486556aac8cd1b0e0d560e14c82970cb646fa98cc5f11f5303e40ee4f9d854a2c4a68dc37b0e06346c19084d726025602692cd251a421caa68dc70314a65454381837b0642135c5988d1a9ceb3ea473a850f1f39346eabe8263070a135c68d9583069d200e2ee88029a37135c15d82d11a3604dc61c9319211555e603b8226812b02540438466a633508468fcfa71c8e137c7cb4d1b89ae4c6429686b91a3e346c9955515aa2a55e48b1558f897e1582ac6c047008a0712ac5c4232ae15616270957f8faa20cc35c5579aaf21c0c1bd957f09ae0c84ac295572b070604ac1558981fa0ae2ac3c5ed048616eaac2c32109ae0b44ac1c1372b032d444e881251c8d55fe381957d871a2c4aabdc7cf09c14af695e8b50aaf31c0c5295577859e4f1c1a75575809244daab9c5f70b7555c6a0785f70b7155beaac80770852082c2dd5515aa2a55b638390eb23c155ae7ac83ab1da95456a8a8a50aad3118c23380392181559e36084bf1039559686795618b7640e42df55158e0e0e0c16495152aae4782a8ac38502de06041a085c723c30e3458845c785921aa49c885a709ae1964a0f92a70d5e2fbcaaf9515186a191c2e38c4a986b312461a8691097e10dc29691e10ac1171e26b84bf086e171aa8ac299054217c407781350572092418445c78d520854ab08227004a171c81c951500ea04d4ab1c3270611171e35485bd0bb6171c8ab8560aac301cc11f81350611557e104906d05325576150955b81de0ae2405c5a107d2202c3b183150fb21452a97c0c903854136103904ca83f555c0c082630d9242b4064952f0be208f415c80fd01f20714a0f848caab316fca07820aa1e7196c879555784c60e6c1a751ffa2e613142b991ff109955569e3933caaa7021c057533d85924cf2aa8c6a528260b241a4933daaa2042c829933d060d554616493b5041a01cc1228135060d553e12c82c304321e3e18b82850eea1e3aaa6c2632119552e060848caa93408482e90b50c0e4462aa3c635054a09dc0c883b4aa8b1a343d187a10e32408499686ceaa8700dc034803500ce0c9c1815457a6420c121e3c025078e5042256c4af09594e7e9e3939ea2df0d4c0ff835b28ae45ba13ac367054a094413a5541871a3e02a9fc35904b24614a9ed11b223154ee2ee9186aa730d64367883b20ba0e2c88c86070f25540e21183fca78f00740108184a76309d43b88846a56f4ec488d92b686b70afc1ad93c690171684405529b8d924a6a966c6c92599475e35391d6a4d3132c934412982aa04a23cfc4090f3d51f61c7947ca7a3159c9e8533982b24ce2922c56d2489466e364919aa33f012c8cf5427882e540a946c41f284d450e0829142827f019c09f460d82124a32196c60d06594ee635493b8a71310bc9c4533f8c064cfa88ec565223954b6161952ca8231944a08513f808e44fa041c0dd0105526e20a949aa90f0594a434ca982b232a2051c15101454e560aa9394a693035c9a441eb8b4a07aaa70c37b29c14cbe097932ea6ab059c9aa55378d5e4a9a05cc0d7017154d6121820c9da703747694dd781d2375a410c14f1041202601a8808aa1b03aca86553382c64d426e7c03d1b9d508620e94209a0303ac68053918d5a4e42a98c641203d483e20e920e88fb107c23e509783da425a84ac41d2129421e01b9086aa5f196c06482a0a7cf0e549f390a2aa5b09541ca832ea8231ab4a085239a47242d2a79c2cd29e554ae8658560a2df1a4c8b7552982ee157aa93c5750abd54962ff855eaa47157ca90c4b50ddd547e2fd86012089547621785588de30924378551b84860ae2a8cc81d0f160c5aa8bc16502720bf417d551587ba53441f05513882e03a438b551181ee02c2a87c6a70b7953c632086e289e70d4ca7844eb89d613cc344550d810a4d0432d80caaa1700fc0a98726a52b082c94a820caa1301dc03882b8aa0f11cc05d55058c2e124296cc24925b20c9aa81c57d08e6126aa80c0f5234553fe310862b0929509ea1383fb204d53f607d81e6a9f703ec8c754f981e2033aa7bc095012618b2a7ac0fb0971532e07b94caa9e70b2c013535983da4d62a78c2bf1046515c16f5269a70613e427b92690a4553be31b94ed886a113289fc15d227d49063649240a9d70dac8c291f123cd4f2e1aa93caa9d30b2c16690daa9cf10cc22654e5a3fa0af493e54e3883e0ffa50dca37143615c451e534382c6077214fc07126850a5e14f8621052d458e31e9162a9c3423435294df8c321b8aa6ec5ab0b4e0f82a6dc0f3234553660558462a9af408485d535b829e4d6aa6ac48d107e52f4842865309210f061ee94bd0782122a9aec11926b9534e03e94d2a09718fc825542d80e650b2a69c0d70149534631f85baa96f11bca5b54cf80e601bc0ee549d884201e2041c08329391cbe39780a4a99b1d6c0eb54cb88b602b293dd27b26495326883875f03ad531e0b58558a65f006c00a800f0042) (ReplayFast.packedGroup 6 0xa1e3658287070657fc1908f88850f581c41d90e910821f44b0284d705921cbc14382632a6e555c0b78c35215a38dcadd95e7184538deaf38bd2850f58149c8960710861dd43b795ff09ae0acc9158a9915fa57ec4dd8c470c72094413b8649071a094487282870392066c05993a91c6d48aeb02960724560e34b04522ba7222c3445b88b3059220ec87488410fa2579c8f38af3160e1abca5c86a915ba466c9155609ac0a4e4434b96071082211c38f87d1229a210c40795ff2bce0ec41528a8f155a192410c85c90d720c6c1f385290276147a397d60509ae1cbc131957705924b5c1318659272230d495382990cda41b41138073047e4d44184472f8af6581c423871f107643a442087d110861dbcaff95e712a628ec4ee8a3313ce18e4a5c82a504a2285c1dc8ea504ee56ec0e5872eac0b0e141ce839f2bfe5814b03d5ff25655816423871f2c070ec4b00c9dd054a279aaffc36f06e2259aafecab9054a29a2afdca99054a2bf2915d22b2b7557e621a844eabef0af49ef543183da089210dc31906360b1402094310435451e8a381d68e5f01fc06f81910e5d049e0818155024d57d6016803109c957ce1cf9390aba30e149c855bd82ee45b61ab832c928f0c84ae88e4702de0cc409c81372b2a01b4a2a405580aa04da4a1c191089d1db6011802522d90c0636182c30eda45aa004d5bd06022e444a3894313a2002412e476782ee57c2004d5bd13a20c045c88f9d156609ec15682ab06ae250c4a386c30d220b0c1c3916b0f2e41748a687d10f420c5c18c95e70d720ecc0a885370e2e31343a28767097e04f49438009043557c61c48259066557be26f8efc898345ac92386b6865b0e1c939425d86ae1a44161838707621e943d1914d0fa2410c18c86b92bce4464939853904ba097c0b8832d027a130438a874aa7ab4f5496a55ed814236aaaf0c1772bc244a419955eb804a0f54aac48398d2220e2af4c5610c1e0ccaaf3c6912aa1572634895c8a87f50fc3bf55e5857e4b8aaf1c087031557860bb959ca87f43a482e943eabbf06b40ee55dd81ce450aaedd35d0315576603a80730bf1575e3b782768eab56743aa81a6abab43a42b055c1a4e657043cb85612ba7182440f55d19d5e5174723533186a64cc2ae7c177147957360ca84e4ab7b0c0438195bd171e2ac434893cb22d646843cb865907421f4438086b90d5e14b461b55cba392514aae4c5a12acd571e32886ad0ba9571629684e2ab87195cad455c18d861f9c3f6881f2246182c19b53df8d224f7aadfc42707b956f63818a50ab7712fc21b8560a7934f2488c55a9887a56a2adcd37524e525a61ab835512d1063600f818c8e9f52f43a755b7894a56d621e8466831b008c0c655b3875e0ea47774d259a4a1dfaad8d31b20ed56be9d281c29d4b028431d82769b2b38dc75281951b2956b67258dab03363baa3d4c63b0c211c6e12482b086031ea4180871aab57068477555a782ca4d424aac4370ac50c06381830112aa43ac8d0495586021c0cad3839d073e2552ad4c4a50921569e18090eb2b4b0acc7b049df86da277a4aac95505665692826c6a9209956964ef95a386da3d6aaafc3671e85318633d8700986b4e4416482b30be2196495393510cda557a2e3cc610bba319a180c30106820cec38183830592568c32c95a505460a7414c808d27224a9c336906d0b8e4f1c0c28227021608fc18445c782de06042e38c34ab4b568c32c830106820cec38183830592135c9c892a70cda3d842f893512abf343c184955f2b25568e180833b0e060acc8d08f60a753056c0e243018e060e0c16492d723420acc180445f9c723a9c0ca8d9686031c0c1c186c909ae4ea46858ea71ec20ce437a86f7073e568c2c88f7512aa0c0468584df032a3da46cb845788ae117c31653a987061b246858ea71ec21bd41cf95a312aa4bcc6cb8195060338e418093a8ab472554ad0d41f05ea3d3a96bc39d25ad567e2d082192a31567625f9590ab2b3abc77181911b49564621a85609f03527c0564edd9f023d141d78edc8e371c6c3835555887a43caa6fc0f501612cc6309861f08c12ad6aaa834c8e372ad43d4871a8f0b1904885471b8f0a2cc438d4e418e3e20d238dc4d71c821a9499e94f100424ed40fc8ab313a2318c5df836d0e35390626b945d156639045a889d10642049471f4e419c82564287cc4290bf11e16598878505921a94807d4df06991e163c295951c830db41b48a6c8f0b1e14320900e96631b641bd8b309c530e6c7c84b3186a2135c3c2833b28ba2acc5a889d118c604940ff8e29280239023c2ca5309ae2cc4364900f15662d444e88c631292251409281ff05ca1e143c3876f106a09d48f38b1318d2098caab85a90caa43e2acdc3211e9d2ad655a91630e0d413631f85b9209a16eaaccc20703ed3a8e7518ecea17f007c85f559787365532749ce93033235fa751cd9303223a8aacac97b06ce25aaac8c36712f52ad655a837b0e0d560602d87cb093555f62dd85bd083a0efc31f83dcaadb01c403a81dcaaa314b435c55158bb607e42dd541f9dae38e40c78ea6a0733abc771818f1c8d3e767ce8ab2956b2ad41c14d1b87360c847c84ab58c7a1a84364832115692c567238eaf032a369255ac5a709ae560409b93010272008402a8fa700e65564296820b0b7630e435890388f53)) (q (ReplayFast.packedGroup 6 0x1b42533d2cd1c4125d64ba8a67156e416c413567386ce209a9efc4b52139182e1c586bf057e0d4c30593df267f1e5c99f56718c1619ac40f9123267f213c9f0460b8c164cfab37c36d104d59b60e281c1011a033ab35c64b15b14bde326839106e24bdc85a4a13948628e42ba8a1296c315d45b056698c720dbc3c95667884e1562b32c5210a3e13441ff5663847a0ac2b2ec35906aa2a8a87dc6c70cb243eaa1fc82b2bcd1176038845c86275974a1f83129f33137c7cc565f824a3b2e7d894391cc10c4e372831318762e0c25f8aa1137e2d1409284d71d9614b461486af21a22bfc15982a51eaa50e471e543facba2d1461d943f137d5976b2e86e50626591cb2f56619e0a39840cd8dbeacbf315c5c1864125615976b2e86e506262e0c4df83712566210442387d10e3e2a84af3926518522bfc35790d0acbb1a44b2a8c3aacb70e7c37e565986423ec2af2c4bd0a5a3b2a60fc691136a307c1b8852d2bc9595e51c965316f554f612c953c8ccf199c40e5655897e2002b29c6af0569594693289e294eb489c366863714e92b3653a8acd2c9f0dbc93255858d225612b22c43d08c958b621283e4a2130ecc88483b0abcb4fc43684d21897e430c38c959d0ac2493c5d7431380120c4c69095e09d971a440928ecaa0ff195c83f55e1801230ec18980092bc150fe1ab8177097e1a4415f943f2bc9568e34884bf2c894b361d68e38a0b70db41b48a668627002434884d72b4614d418989bb03a6416c5bf83570e5d416e4dd892b124e1c3c352837b059205ecafd82b315320db47ac8ecf0a9e4b340f0472f870e594435c431382f214d4387964f03a61cbc34883132c5e27f4b1b86b916ea20cc2b2871d24491cbe2b3905b2c510c4e0e985350d4a1a4418983510e5d0c4e0e985350d220c4c397d6530d7220cc41a871d0e3e161c932872f0aca2b1c56e962d15e5594e52e86b9071a594641a871f07650c4e1b6831314e1593e29a870f0d22135c4c2837b059205ec4b7896705660a941c686b91056430cb14899b12a60e7c7af94b90a9d59368e4813cac971c7c1db564987425252b17c37b2c5d568e00495a32c8f30ec34884bf137e59161ab81772b831b0c1c382c32b81491e923832cabb753dcaed55a380121c3c5c1837b059205ec55082b3059205ec57f82a52b4626fa966c6af073e4b32abfd30f27093b2eabf84e286270b2425f86c10d221ae441590c30f9e138c08e8197061649642b0824526b20c9c930860902da057c40e8ecb062639aab20c2b31d9d55ee004957b2c823486690853509ae2d044dd812503a65912690c4bf0d8214d434884d72c8e34844bb564783a6591ab22d645287247a472d5647864259167d38ee32c87463c0b580710ab134861908d210b45590661d95e1937e1b0425f8b4506d21a441908d21057a49be93792e4aaf7002426b870f156a1c3c34895e10a6a55ec0bc9640a48f491c35c557baaf62d5aaf0cbad18762a845c189bf070e09541aa95e0956b0dec8b186a506f6538416486e3073e186455a564195321ae4923916aac7f2aa42ee8aacac7b1a4461d8b4518a21b0425f859f057a168c9e9852d105230a435b91e70d5e176c62a86510baa0854ae895188b47168c35c563ba3be58a22d1d3d3105105ee1ce91d882f314d425f8691070e0b0c99596270c1618243cb87e7066e205c0bc817b0b454cae36182c326561ae2b1cc6510ba544f699588388e23125c24645a3897e1a441c382c30d7220ac41487cf2ace1e24afa84e30b46169418b831900821c440a7913cac6f1abca3956358c7a16fab19c4990ace58caabdc53516fe27f425f86912af61ae4350863d2c4e20c441587e7101e1f3c41b91b909c2159c5ba83cb16ca1abca5c85bf0b72195c1d093590bb62b1c8c38b8d07f61762b19c7e3106d58c601c80370b7d58be1ce954caa830d9caa0562d873e52e2b15c6af0a3958a62b39180a8e71964a39557b8d222e1c1e786b916fe20ac25f957aac4f1a4493f56258b1649fc3fb51e9a8c247a2ae2c4bd2b89049e0c78126928f04944a3562390821f44af355d78c72489c15282512bae210ab10c5a10c8e10dc308561f8f0e211a932c38d24c958761b5837112f5586e12882a51d49573641d90e92b3a12fc42087af10861ef4ae692d4a2130394af386b70d72450c20d82390a720c6c0eb80412211586607282392991585e84f923690030d6435e838705862002b0ad05d0ccd584616186972c21584e0bb85608ccf182c333832eac2312f4417434b869e0d2c1648382ac1f0e344b7560d8c7e1192b05c1951b05582632d8490aaab1294aaa428784c60e6c1a541718592555a004c0090d961c1c0048287070e05c2b03d11b244d05c6b0383590d2e582436888470e3e20ec82e88410fa245341ac86970586439435b916b065a0c6418b95e70d720ecc1d8817102a604f411981cf055e1dec3a5560984b20d6434b953daa7a1b42b03c69706b212fc99456058c9e1842af4d05d21d212fc0bb95e8ac07012402585d8a75307e40fb50e59076417442087d1229a0b0c19691192bce1ae418c825f0a721d42143c009050e29c434b9227108e1c7c42087d106de579c5ba86af21ca0ec41528ac72457196438083a113f943961c2838d0e0219645634e3790821b4261acb7525822e32143c28700111cbeb01838d13cd) (q (ReplayFast.packedGroup 6 0x4562b48d3ff07f60324a74905ead1f1ae42bf83b2ad1b2a640bb8966ad171bb42b48a98ad1305dcac856878d220d441ca82c32a9254e499f87a11052130c25f84bd229a0ecc1d886b906320c5cb42c23101ca572e29b803f02a22494ae55683872a0b0c99f914d062e0854822825527ce19143258bed17a6597456e56818a6a0c3a81dc56f207559fe1fd8526acfb43549d6567ba16a192c5f756798c962c8a947c3fb251d59de32585750ddd59c61ca92732a5a428c0bb8a5984b22962ae9c64d2ba559ae161951f872a547a711ce4d1c46064c0cf8e19269a35d2b2ec6b10caa1752ae9c64b15bd169610a95d2858b1694162872a87ab18fc86083d5004d59460ad8520ac9f1ac429043d587aa11828e8c4bf23a14f7632a93dca47342a491b51d1a3a217f43019238ac8f1e0c16e55c58d225712b1ec6250c421b24b2986af26ba4d2a9dac2c90616042c9da527d8b3e49f491b560587ee0f22afbc64b17c557861b0952cabaf08643cb95d3a29a0c5aae6c06f017e0982405c647101555ce0a0951c8f3b1e7419b556fa0861c64957832eaa570d94b08532d82be0522945d06d0531493e1bd908d0c324ac290ec6c304aa1ea621987a8a3a71a448e95219848208a28e8c6bd103a207c4268841160544f632684b5903212d48b9510fa9ee062a871c691097a44f26b0c5a90bde3582822c3970c9a09648224d218192196c630d0f30c560a72629c0b3054130f6ae98562983f10dcb024baf81920712581d32d0d992c06810905d27c12b36960921927d50d8e1b18639221d28be2b98a2e954b430c38c924f2b1d2a8e42588428a2314443f3483986ca1b42288c52d097a1f5c3e88511243a20e254fc20b2ade55ca54ad2ab0d992a36357868894eb192cb344a5b807200d468f42ed85da1a22520c70f0df9278e12882a525152766810876892eb438cb2745b9863204ec290430f8b721b94187870d2cb1253e8e89046861f0c3c2dc86e52c8e21261bd86a52cad0c3e520838312ea16e43728709061e212455189d913812126b238a4105920d444ba89e30b721b9438486910c6e46bc41d90e92b3a05bc4a7955714ea296c1c7884894eb46bc423871f06a21b94384838f2c9e3f647d883b32cee25ba4a7c1e1129e0e3c7828fd92cee3ec2520c5b90dca1c247e58a07acd659e24f1c975061e16e43728709136a2a544ecc0a11b7e02c4037806d064e3ec24bac5b9061e591c3488a07175e1b943848a75108e1c7c5668947871e0e6c7ec45b9ac8e0c3c26b89750b7227641bd89c3128e2d1a4ecd65d0b7230fc360897506a2591c348870918b635648d78843108220ec3b790e92b3a2764afb8b4693b305bc1a882c9154a270cb0d8b032aae290a2dcc9752c8e16e41bd96708b7325d4b2e85b92ce12586630834e8eab57dc42045b986a2591c3488b010eaa2a8c4b08637235e573442083cb079e1f4454f86b72bce1aa42ed8a8d0b721abc4ec861305691d561a8830f16021a4431d89e302de567469087e9219620ac3de884514ea270405086b925aa137c3aa49e3ac8e0c3c26b82c925ae29041c2838d069625bc4f1862104d20284b2980af0a9e2bbc2968db894831a44b2382c925ae2904348835105924b5c187930f05ea02c438d9385183e0a94932941f0f46270438c91ae983f25bc8c9839f13c529061a88f91073e07847718a41235e438cb284b01ac8e0cac3488c3d152a26d405095d715f2196460f4975aa5657845808b47061e25d462955e1aa562c04af090652c7954ae58086a52a56595a409c5a10c92086440956578e1a1b7aa95d52b16032c04b2b9671864257847d856578e12316c5a3836b1f952c06b2e96712cf6591c1648385069205bc84686212a9a0c3c34896572b3a432c4228a75071a2c02b2bd647065630f460fd657183d59c6b38967b8e12316c7e5836f154959c6b2382c9061e05ecb38957b1fb23ec41cf930f25b241bc7be83af1e0959e6551837112c159c6af08fcaacbb0c3c5d6552babc2518635286dea2131e6c302952a9f730b0c1c386910cce1e2c3d1882b2211314e5d884d722c63e246299461079e0f947dc52e58d4a1b6a41bd0cb106d416e5508d2b854a2bfa692c24924c12e161b88357170929be730900909be3f9a509d65d14dd0c4e0799384861f0c4c1878369137d0c3e1878b4493db12d48c0497586d2270a189d6710c821b1418783210626591c69286bf071e4b944ba89ed1a5634a47ca95f70672213c82390b50c8618b421e8a130736416a4f6c3130e1925d64f68e2912e94b961878321062659e2692c313187e12fc189830f168e0af419086911386349497256798e1a3e32b38c30f06420c4c3848fb0acd70dbc1b689c0861f591c1899671061d569e1f382190b9146062ba9180861f0c3c1c796470626135c38489bf2cd63ec498793851e0a59dc7e5819d03263984ad38ec6acef0cec17a8ec7031e3982b38c6411e810c3e189830f0c82591c7a0c70d25610c3e1898c3f138612fc36096470d221c2462d8ab706e23ec46ac8841108e1f4440f871f2bce2a946159265160659c4187831114863d04746823f02820c9ab38d66b0736290ab23d647170554e635f9670aa3f547ca9c543f897a50fab2ac6912ca950fea1f86678d86410c33356758ae648c2b35c7091fb14b3632690b4a0b71934b354ab786e2) (ReplayFast.packedGroup 6 0x107cb32466786ae0d544af44c181463134027d5a3009e05e61aa8966809f05e425f95a3070e1a44161804e897b0d544b5425d8d22135c16186c304ba1304187870f0a6a40cc0bc825f10560d64333915d0a9e354c40e84bd1849199e260830f04be097405184c28b4b0d6490686d089870d5c1ac89d28983130412e83870d220b0c2d28359100255bcb0886d109861e2c3d1882b21ca0c6418b83b307621ae40e782312b95169605180090d22135c627915d245a309462493350a5a168499544c1acaa028c004825d058613048ae922d0b4a20ac82195c922d62aba2d2d5e7186d1306ad196550146274c12ec25d061e40cc415904322d605e412f835712bd097e0bc82c3070e40cc4148789063220ac82185350d22113c3979247065e05440e9825f0ea1113e348943e84bb0974051800905861b0c8fd8c4d18864574916859f1846311c2ee90e2809f199cae0878b0f4620ac7dc83190766579c027914284bb12fc0518009070e1a44161825d06a2199c3d1882b07661ae40e4879484bb1b7c35296588147028c5cf8691072a5a5485a860321aa1bb4161825d2b4612fcab385732a7220ac1aa86b70bb626c49608aac84bb028c34883950586249449489bb06ae097499f95492a7245343e887a1098612f418c83170d725a141d943378d6259fa051c3952d2a42d432186eb21aa1bb45cf83370146301460c8a2712222bac486857301922fec35883fb258217642468495085a090411084ab088a01e42a4902281470cdc5cf90a32d2a1bb41ca90b50c861bac05182c322c6407c30c844f0ae61304b498af3151e28cc8b593cb01921e5c15185a505351306b4a86ed173e428c19b80a322c60e5486a901f089e15cc30b86a32a6242d430285fb0dd630cc5568bbb161a2934265854122d643cc27a8799092e0f2c3de844c889f0e54b4a90d50dda0b0c6238c4315321a3c8b5835509821e5ca9c85db229a4b0418c850d18450cdeb4a86ed066e30142b48c0e866f428c37280a32a621c34832844f175a30ec4df8c51066e2a82227d6950dda15a4b458bab1376113c6214b9fa146028c8b183952d2a42d432586ed17ba2fa42b9868f173e0d5426085db2d054a3e5e085691785428eb4690a30d220e54b4a90b50c96190c30190d50dda2fbc1ca82c30d86312c63384bf0ae654649478c36a1475a34b4a96971836428c6255697ad1a5a543768c11989615a462b4c07982215a46035695872a2134821916b12ce228c54c569186a60b72b46c35904c9228e1ab88a2ad0f1c1c7c6497986ae0d4c4bc567b877e0f7ab3bcc1520671a44819501b8ade406a581c82b10521c648108b02abc315a494e515982a6456218ec041007e0c72a7fc6ab09ea13e41ec94fea7cf0674709521d89f213f42a583dea1470e5437690d5214659ea4ebc61f08d11e56294859888a31a4c35b43378c661a3c1618395066e05dc12a95e106c2487422893e713ae54e45f185290c8a30a425d93eb18a9113e31982552bc20d84050845127ce1e6489186050f7a2154227857d0dd90cde0bb85690f2a0cdab38c2152cba2a3ab09c7d1267d114634782552bc20d8405093e70f321e5c30287bd0ede1f4422882790b621ad2a91c42709f94a3e10a928ea43b192cb3b93df243a21429efd6770aea4f7a19bc3370c0e183ca91521d8cca4872a7fc13100f14f861e584fca2130c3c60750a38ae630dc265854127d6319a051c0a306560e0240dc3e71035275e89188550f36432c26285730dde217630285628ef714843a7c6b12129140e26585410a3e148433686b1212a13ea132c68d2cd5028e1a8839504ca028caa487a10766074c4b341278ad24452051c2650a0619841a880a3072a55243d083b105460b0c99f914d062e08544b383950586049c426904324e6428cb388177049e196c42e89d6824f4f8485a968d22122a62051c39506a255243d083b107660394161933f229a0c640a881c9062e04ec3a782650a061a4c8228b9f109a410c939816f0146049c3bd81d702ee275ca7f952da74a06faa7fcd7329470bd4aca4b9fa16a192c53f477b84621d7c3bd82ae8e9f0cac1be42658a061a4c1a882c3208a1b14b4386e504aa54b49f391230c8a192c42a86ed04ca40642b6856917ba30145a08c2315fa24ac4939691147509961a8952d22462154376905d0f421e6c86587990ede09549f386450c86181428186930d1e1984345839505864cfc8a690452d0e0cacb4a96970e9e4f2c1d98319062e0a8c0e4813b042a09942b99613137e2734b4989b084cb310c61d8afd147618f406490a1053606fc31582652946062c879812f0b1a13e23a7c25505862bac6098c0f134e4f2c31e83170546289c10a955501922e7c14d827929fe07e43a75697965e2d2c5a28b410ae62ce4b49c4cb2d255a561a8952d22462154376825527ce192c322839505864cfc8a69687178e57dc5f6831902762f742b98bd309961504b2748a382ee49ca42ec0c90535140e1a88395058654e499f87d1229a5a1c28195490d721adc18c83170f42106c119803f020e14140a983b10766039445181d3027a21748e448a391461ca2b49c54127d5140e1a8952d2246417442a87a10a055a3e29493ea8a071bb41a8839505864cfc3e8968f0dda0d441ca82c32a724cfc3e8914d2d0e1ae435b83b30632106c2818151020e))))) (q (q (q (ReplayFast.packedGroup 6 0x213438c8839136d276e86a8c40938b013c4e486a90d16271452290d90c72276a4e2c9c9246215d4354868b0ce6271486a90d9109a18dc552816f2aae2d54aaa8b62938b1aa43398be7171a55548ec955717662a9caa982f7138a02846cf4beb809e2d8a4fdc04f13f52ede3548b0682f705ec34589c90d522e24819882b0e32272e55b89ca971327243459033071e2c0a0bdc17b169b2d34420417b8d1627240bd8ab712dd05ee35489c90d161b441ac83510ce605ec55b89829493013c5c349c98d521a944e48a489613492c1aa82a51be9272635486a5161231943558c15139219b4520839f2b952c2635486a50d5630544e4830f17122c24375884f0fa259da5c4c6a90d4a292435486a50d5630544e486e5009e2e241cd95970e120bdc555c38f1f29272635486a50d563054ae586a90d4a575c63289c90d5630543398a492a422c24aab959702de060c17b8c45155657ac8658853104a2fac8569555234a2edc0508da4abd756ecace8beb2aaa2edaa90c6a90d4a575c63289c92cde2aaa40cc5732a422062aebc6a50d521aac60a866d0dca0024aeb8b892cb62922aebc6a50d521aac0278c14ab97013c5c454d7a9ae20a2ae4c04f16a92e2e0278b8aab57304c2ee8c18ab0b1b940045515809e2602a83c54f200942a68548ab6a47b1084200522f81f20ae2914c43523fd1c462c283e70e21461e1c683b2a25715c48d44da18e3248da68ac4c5245116e6420883b229a1f4487486b9213a14a433485b88b771a9c2dd4c6186e21e4a5a6c7d120652c7e064865b01f603e46304abd89a6062a4e9c7032261250e1a8953091a315a4467d23d0abd01f603e80b48e5b109c01c804501de1bc22d9d1e70bba16ca2c5c6930f061f4499d951508a1072e20d86370d9a211c38f883b21d2210c3de83b30762072c0e782390e52131489585612672250a271c16320f50aa61d68f9482472d44271812306a21a4419082bd0b16176c39682a9267625ac0fc81ff2162272a396c787106a40cc18780091f61162e34886b710561e0415e82a90e5a34a42c5472d80121c32271c4e32cb1048e09184e306423e34396836b06d2274a396c1232c3a2d4a271c0090e11048e091897b06423e241b68a6c82471a4415e8123061e40cc41587810552458c4e5859f0b150aa61b492e282470af409184490d22135c190800920ca0aa41b481251a2a344c9718e3f0efe4c041988139026e51749e98f871db601d4036801b1d5a13640c883e5015a3682154c2bd001226f483286911396167c25f86c10e5a1cd43a181ff12d5048e19081230552138c18795ab13211f3e1b393fc89c740cc41582bd09c5162eab389bc89c715ec34889bd2ace1c3469442a992f6048e34883212a322c7c46788d12b560c3c0e98535206620c44158833106a203c86187cf0e3a1c7c2c58497168612fcb1495072b0a138c5928b3d13e21044091843d21e648bc55e8b4d071a461c2f183b7055244e2ad5c009217154661b48f88aa0f1594296882b1066430c3e7871d255257140c78586a9db02bcaa98269069950a600d806d02654ede38a875302f94dd6824837503fe591c420524984c64922998c4c50ae24272923c177153b159ca1444bda0960f6c9db427984f2570405184bd070e491c0e983b30f46410c8b588a31539491e0518c58987b074c9ba427981460cac13c8321266230f41bf9686987b028c13c933106561b2c1be95c12a0e1a3cae44279a0e2028c13c8c3d248e028c261857b2b5653b46274c3d8af630f43469518987b028c2618c3d2b5725acab789d2a9db0e1c161804f29ca4abc3c587a310560c7418c831707660ec435b81510462073c20d95ab0001491e3468c4e84f3028c25e95c1248e1b2cae4868f2a0e19841c380a30586228c0bb87990f2e1e6c82e876f229a1f4486587a106320ecc0e494ed1566095463182790bb61aec284855c84f342c48d681f904f22efaa76c38711461e643de86ab01462acc61c8c63099615049dc84f50b2e2efc1e584970c7653b2ae4c57b187a491e0518c4c987b0e1c161804f0d86228c0bb87970f364174923914d0fa2432c3d0831d06320c5c35b83b302a2106c11981cf000213142848c3c800345640008728ab83028c4e844bd86ae12f2ad5c505100144ae2b8912aab4713dc26683dea55f0d6495755778a0a0c62ab7d60722d5552621a8610aa7313144005519814631aaa83c0a318c6458c63554e58d1a1ae441592afa0861c6495791189ac3169c6b048398d2e20e2a1fc36d2c35509e0cd95aaa81318fcaf553ef84ce55da4b4c35912d14d1606e9426a66b0374a8350e78ad2439a09fc05f027d1d0e34d8742a6571abc37e52518d2e46ba817c69b205d16d631a85b4a41b1644a045075a0ea01e4022848ca1cb1a64a7250e380de12e2851c06f0bf141c602780a318393f4e2ee8c629f733f4c7804d538586575c8bd4c498d5a58e25cfc4270aa92abe29a90088e5f01d43974a5983e608aa494c6a52261244631e96308ff717748e987fb20e1207603892508ea3032482f472f80da12ca260d23727de54ea227d0e92c51097e080934484bb0964197404f809e0974187866704bd09761618387009e028c00484c10cce113c12e8691184646dc397904322d62964197472fa45a1e2c3d1882b06320ecc35c813b039214a42cd86af0a3e) (ReplayFast.packedGroup 6 0x1a944b682f7161d206e40682c70f920bf42b986a515ea0bde17b95968ffb05ec322838f261642d23e4c1cb05fa15a418785730aea12fc0bd86a50d1619c43368ac916ce2ddcaaa8b5912da2e342ee91d323661ff429487c9103614724b6c68b0ce24b049f585db0a5246ca1f9caed0aee2b5a163c80d039605ec339896d246e20ec874902107e62b1450e817b1346179c2f285db03961a2c25f923710821ebcafa88470e3e1f448a686bf24fa0bf42b986710cda0e3c35c82c716da14a429c86430baa085418d813b007e04f4290874b14ae441c1b782ad076128760bd89a3141b177458649a382f6174e91b88410fa2174a1f9c17b246e21043e882fd0ae615d434583f3157e2b0456691e517190fce0bd923710821f442e985dd07e62e322e9c68b0d6d0fce33686552c0605ec0e5923710821a2c25f87af2bea20ec87487d1229a1afc93e82fd0ad20c3c2b985750ce2176c2f285e70ba617541c786b9058e0fcc10a821f16da14a429c831b0c0a04ec01f813d2b1e14843a5816f16ba235488380c901aa06fc0ec807892db072c345896d1346210441d87d120420e3c35b90b521aa579c2ed864b171a2dc49608b5e93472adc4c049a1a66e21024b6c80d12da565c57e496d95fa0bde17b86a507361b941c787071f2923d61c78a74901b05ec40688f305fa15cc2ba868b0dd6213c3e886b70d521a945f78c37159a171a479c6a51895072e0e582fd0d4a1aac60388f502f623cc8c248f590821f440e582fd02f61aac345867111ea15a42ba857314422f0c5fa8a4923ca303247ac1cb05fa05ec355868b0ce22ffc2b7856d143e4a3c5f98a4923ca300a479c1cb05fa1aac1a8835906e223cc47a8b6b2b2e287a47ac569134523ce1b8817b0d5623d20e5c17b0d562d540e588f306e223d6406896c91e723cc0e5817b16aa0bf4355868b230a210441d87d120421bac571857315c22b348f28ae891e7072c0bd8b550c620bf4355868b13422b4c406d2390dd5072e4068b5503960e3c0bd86310d561a2c506864b18c22532406c1cb071e0bf40bd86ab0d1619c433688f30a8e28942ee880d21aa0f9c427851d0fa2485a2a3c65b0d5219c433693eb07f64b042a392090bb123ce50f85731439072e1c780a3039605ec5aa863105fa1aac34588f316d615cc5b48b0321b22b345c648f3ab2e0e6c17b8f90839705ec5aa863115b615ec17e86ab0d160e3c0518afb172a23cc47a8b5b1782565c21a8b0306a2264c35b81cb0d712bee32585750f262dac1a8959695b71a943558c1b15b61aac51349a18c9615d457183910f260dc44d04adb8d562bec56d8b7307222baa5b9c17b16db48e485a4afb8d5655541c78bc702f618c417e868b0c9615d43c9966906e2257a17ec2fd02f618c43458afa96c72d8c2c480e501be09da5b1c0e901c609da17ec68b16aa501429486e50d521a9435586710cda2d8c28e94210e0e3ecc17e8e6296c71a2c5aa94050a5a1a9461b4b558d4a1aac60d4b0ba1d2488257dc38f25392bc60518b8e95cf2b7c57a9299161d2b6e3268aea952b05dc2b49056950f0e4495a4a238c624eba50ac259183d139625f83cf09c9276e338866d0a4d272e1e793d50e85272641c8be48df705bc2b1417b8d5205ec355868b13921bec5738a8712eb25d49134951a13e2ada37dc6ab0d5205ec60086a902f61aac511817b13921aa4355866d0df651cc60b46fb81462db4acb8351071e551454383b10c720a8c86390ad178905ee37d817b17120c3a0bdc9cb1076408442087d112a21bec4e4817b0d52276c918882d0ae6285456686eb15e1276e4e5883b2042254437d86a913b528563758ada93b71bac57d49cb8d5227243458a9492a3272435489cb04c6276c50a839b0d162adc4a84a1593921a2c339940293b71aa44e4817b0df6272c42087d1107643a481089db142a2b34345955118412b3634586711599292e29486b8942b48c42b98a4b0d1619cc33895570d725a3c51849db8d52272437d89cb10764084874867313b620b450a8ac5aaae292e0b7838f2b1e181485a49db8df620ec81089db13f7192c85749db8d522f6a4e5c6fb13921aa44e58beb105a292a4e5c9c90d52272c4ed8ac510824944ae4955513f52b16296868b24fd272e4e4817b0d521a2c338929927d64b04ae485290bb64fcc92846fb82f61bec4e5830f001248b2553c423048e17e2525c04f16f9292696093eb2ae60cda4f2c6a50e1d276e0278b7293971bec0bd86a50af626de387922c92c7194c84746fb8d52318a0bdc17b13921aa434586fb0c9a26dc1c8966912c526de0bd86fb13921a2c97b46fb8df61aa40bd8c5f13921a2c4e58843101e26dc294852d18621924338866d2b4e14724dbc68b0d52272437d93f11395260e31087008df71b9435286fb1073002438746fb8d52291c33686a92cb629220bdc6a902f60c3c41c86fb16160024354866d009e2b14b2d89e48df7260c41c86a918c620e40bd830f0cda196400486fa93071aa441c898317160e8435489fa93070e741cd8a4a90732edc4db838513921aa43458b5513062a9c5c6883906ca20ec81095e913b5260e027898296ab0e144e486a90736271c3458a45154f42a486a49c5aa8a0eca4dbcbb7139205ec18786a90d1619cc1c789c5136e2df48ec83510da220ec81089da936f272435489c513b6)) (q (ReplayFast.packedGroup 6 0x8f41135137a42e012430d8625073644dc90bc685242d49fe0769342a4fb00d42d685ab011a042c0134d6186760dfa4abd5cf12ad31a66b0944718d2349a657ccaf197e170c65a43938c920e4caa7526f84f22622918d23119b93f4e236909498d3169c2d48fd318d14946928841b0832350a928d3231aa148e6207840d1aa148c666985c319cd48862d485ad2835485e8e99556a4130924ac451f985ea0c828f2c2f5287135862d38c630b5231a42ee86150cde0c846b08279249a2e428e9c181030642f2681cd031a1140ce631903316a141be0d9906e993f327c0cd8191193936861268da0a39f092c55351b38b4e16a412684290be933066618cc504de31ca64fccc1193d45c62178aa6856301a403282b0a2cf06a40ee51579a1633c41378c82a26b116c1ef51218b5216ac28b8400a23f13bc85350d982ba077266dd1712309334666d8cd09a07328426f8d028ba716a42d585d2a15308f415c50a7884e53725fecbfd179215c4604508f8b4e16b4a9a503383fe2aca7f8c591231d3fbe67885b11a6d398e31186830b4e18542d5866f084a109c23384f907c5000e00193949ac31c1c6b04e07822251fa702c42b096d37d695e8c1c9b4310b45534c658996150486e471b81f21c6a630c42b22691dae3b58772814f40047be8f1b1fce36fc704901108e609bc0534c5f9e0a40042c09010988b3df46228fd898a70e0c1a44c45875a3c12620c6132a09241e187890698630dd41bc886298430a9445943c188520f0260bc5690d225a0458591ce982b5a0435c4c078cda19c45b64c038c2652d24f6c9ed10492ffe7fe8e0708e23fc25fac4a509192fae70284751fdd2f9e8018ff508e2382a5f0c657087a12525efd10d17192f1602f80630aad2f0e32886ad2c052ede21b91fe976743cc5648750972b00dca574b8b971615b42b98c3a971730a42b48c229713094488f4b7d871e45a25b9c36f0c720e4497d92cc96e3048c60e4b6d808e012c2934b6b91fe23f40134b69842a4ea25b3c60d0a412ade34c92e32c3e2ada5afd3a509192d6e283850b1d1d2d66025949c96ab0b0c1c38219169b448450e4b0f8ce60d1a57dd0e920ad2bb610a8c5295d34c6c9c24ae7a2ae28721adc38b06b50a16324828495c70decaa64ae18d8212fc34f926e95b705bc25a4ad78c720de43674ad3898a42724aac4c512a92b4621e9608959b1e0c99f4ac9883e1002169c5a90d620fec32983370d12176408a82d2958b11140638494942b1b0c36788431076585450a4ac1902220ec82e916a957f20ec36946d58daa0cd2553c5a90b4e17d253ac6372bf10cb60bb832c8ddb432c42986ec878b17642ea83c52a050a161c9917b0432459c1424a5790a24b32527c2cf04ce0d3a524d49f234928d60bd830b060e09149304a1f8cae287a512c251054a204a511c70d2829217681090e9098a15cc42e9172943f1c3c37f4a1d8c8e429a50cc4c5103d27a621b952693cb04dca2e92f893930e7c38649a38e1a1b82406c087004d0cbe12a8355065d1ff6334866106b2547a355c1c1011a0712261c4c313120dc45c946a582f600dc01a83088a23129ca254399979a2f8217ec17b00d200dc01a80672ac50bde0bd83052a2e0c2a0e5d0870bb22a9c2ea417b8d1605ec17e86ab0a5a072c9f892368397072c3528a50839705ec35582fd03961a2c4069550839719b435281cb07321aac288830f13920bf40bd868b0012596c916804f0a5a2e3417b8b668b8f15942b58bde8a2315ec17e86ab0a5a0e640bd86a50d1619b43878be517de171c62587fd0ace194428847fd97de58a462545c798ce0bdc5f742fd8d5605ec17e830f0ffa171a354c39f14811306b1d903285fb2794355817b0d520bf42e3804f09822e3217ec3990d56072c33682fc8d53171c0bd839913ca1aac0e586a50cda20e4916965b098229322e3c39913ca05ec35486a50d16268c9168c670b8e1adc8fc953a93cb268c35583990cda279457990d1009e2dd24f2c3990d5619b48db804f158e596c4f349a38d56072c00489e491e7013c5c742fd8ca20bf240dc35929c91aae40d86ab16de2d541cc817b0d5619b44799473144d23cea9f8aea909719a42b142f787d2191c17b481b90961aac40d8aea90972d541cc817b0d5619b431886bd0b3e269c6028371230a210c51393f5178e10dc4258a8890370e6433692a68ba7108c1ff4547871a40721ccc17b0732151c2e9480d9b4220aa2a3c1cb0d5630742a3817b0d56072c60e8399189a19cc4068bf1103656ec0b78a53246e210c21b86310d7a167caab8ab310962c4a40dc17b2c2e0e62406c17b0396177463485db258230e43558c1d0732588c91b47fd969a288a2e2c6710cda15240a085208a8f013c5c8439983961a9463540ef81de0a2cb3142fd80121be2163c0a316bd072e1638a3b058e05ec35281cb0c9a0e645b68a508397072c17e8569061e15cc2ba82c702f61a9434585c5143228d44f48547149e17743e445c5871e0bf42ba82c7142e05ec3458b030c62436417e8573058e28cc1638acd14990b1e05182c685ef17742e242c785ee0b1c47947c9871e51bc35b42f7858e20340e582fd0d4a15a42ba8573061e1f243fe881b05ee2b9c568496d871e3e4240dc80d058e1f2417e85750d4a206c17b8ade9037206c0e587fd101a0b1c3e484bf02f6) (ReplayFast.packedGroup 6 0x330a42bc41b10ae326a42cc02b0b4e1c9c054873104de534c8438c8e90af169c2d58d37084a0f7c22485a919f2425423693488fbf1f7c69b91b31a391f7e341866f1a6e101c21294dd09f2169c2d583df089204b4640809501be24d48a087df0056354442b8cf9263e33f442c92b4926b0294a69807f192e49f46654859990216a46548ced05ea4e6c6968cef04e6259242bc407025a32043ef8cf91aa234ec021809501be00ac2d385ab1a6e10941ef84490d0619bca6e84f90072012442c8c9701e249f41458ccb1a1201fc11c80a51a2e1cc4a11885729fd216606f802b0b5216b4a698731044e215e116823f19da4d8a3efc5a70b5634dc21283df089216a484a919708da4d2464b44079a9a02546a28d370b4e16ac30a812d0c46119c1ef841d080e0f8c26b8d3f2882056442b853f0fbe21640738c83005634f40219107046e348c9cd8cf090b334dc2d385ab0c2a188c23383df0852355a42bcd370b4e16ac30a812d0c46119c1ef841d1a7a141c6aa412d812a34dc5ae812d0fc3039c6a2412d954e04b46ab44a1933e26941f48992825b513c69b86830cde04b427c94dd00e202548d1848f999a063c655412d825a2a9c69b8b5d012a186c3118c0d24fa4d44406942f09ae012c99f946b091e11242508c9b196644d447c44a18096203465c92512882215c3e587e10942350c69c8cb70a1614fa42bc03b0b4e21642ee85e310ae016a42cc03b0b4e16a449a88590bce016a606cd230642348c04a82f5181a33340c98d30981b2a9ca348d23273634dc5ae8aa7012a5104a278c0c997f011c97d4c0d9a6e2d749288095007216b42d58d51197e05640238109181a009c0428c9a997f025469b85a9197e333c8a18501107d04b669b80390d06169c2d5866f00ea01cc02f806d29ba0f7ca7f84f9025a476c6914aa79a6e10a4a218aa6a19b01845534d3581ca037c63c4d1799721c8c8a080a5190533e691c8d3b0836350265cc15902a232e267bc043008233e22d9c68f0b6533b60ac8d1c99d700bc0158c74981b00f404a8d370b5230340eb827b0eb21d7c8a2932508da425467b9107005e33b40418cea99ef08b4866822e981b451ca42476188e21d82605cc0d0bba302a595c30f1655333e6678d49197e5774659cd51290635022f9ccf71966345a04acd371ab6338c2f980951a6a03b433b86830b5207740f381af035615ec2c985910a4220fc65e937ea807028c4bf537fa4a2188c2d386150b564e9423383e309ae4dfc9ead4630bba30ba9bfcd51199e4cd465f4ce98b5233a42ee8b4a812b025464c5335820a45622f9cd37012a17cc8d98c928be734dc2f99334a68b1a0c33784f8a66b10a42d385ab07be188c30a93a508cd17ce67180ed1ab6164c2f981e6a33b0e2c5c651978906425289acd4908e235021cac39518d1097e0a7825e97b311b42b78bd8a06b186c31184909a7f1a0c2d385ab0cde0f8c1ef842709f12f3e0799342812b025467147c381ba16a484a846d016f126c05b87c2812b025469b8bcf1a7d398e02f81e69a7f02cc01c86230b4e18542d485ab1a7e425469a903500c6101c21284271cc6465c23380ff02120f8c26b937f0af632f46a69159197540d631185a70c2a16ac1ef846701f640d42c7918ea06b1a0ca6e866f09f2185431185a70b560f7c9ea84669a6b00e434185a70b5601d4039805f00da05aca6e8d3507bd34fe311861b016612543128623012e00e433b86830d0a19f42d386150b5216b42d5866f0096107441f919707be119c25284a71a7e077c0a19023223e467269fc16b027d2f3e0598d370c36188c2d48b5d179e124484a4bcf812a2f3a69ad4ff0d0619bc1ec84f902c652ac0994bcf8c4634dc5ae861b0166123c69a86770d06355489a911f0a3a333469f84491a7a34dc2d385ab07be10a46a685a70b52141c5e78bd10bba355a69fd3351a7234ec69f903526894cd66a280830e7a1f2c9a28d4ca26b34dc6aa8b5d01e6169c2d59135084e0f7c2248ccd1a7a351406e80830e7a1f2ca53857b231d44d633786830b4e16ac27c83e3089235346668d3d1a8a4d1481a80829a7f03749924d3596ba16a423690951a7d2d762d385ab084a44d204ac0b31a6e186c31185a9012a338ca0180872996124484a8d3f0cee500c40686830b5234dc30d86230166021ca658491212a149c01c8b5d1aaa34f42878cba96bb186c31180b3092219dc47c8cab1aaa351465d8821141e1d2c0d691d30e761c0469a8b5d266a0e5e1cb8c68a80734dc31186830b4e18542d5866f1cc653741ef84f908ce4ea62c794faa2a345445ec4d3fa752351c2388d3e997b32f4a0185070a1232d2a01cd3b0a1e32e2406c0470222203204acd551a6e338c04a93d5a5f24ebe2c98d5a812b188c059861b0b52124484a93a9223e1a0c33b85a9212a147408580390b4e18542d685ab1a9a34f42838bd111f242f404a83df00ee10a46ab85c3044e33fa9d4c47308ea34e29cac42122414cfe33b8683008e012c2915293808a4a4a991c1670856155a985c5a70b52516a97dc109217926362d385a913194be60b194fca4fb011493e4ac98b5216ac56441e5835e0792406c5ad0b5600cc406428b847a0a2c86652e384724d8a95ed50b0e714ad602082330e4544960d99124a53b02148d24cb3862a32ca94cc1b303b94a3e2d485ad242f))) (q (q (ReplayFast.packedGroup 6 0x341a03dc0d500a6463c64180e101ae002c6468cd50252002c054828b2462339c66e8cad00b20f2c33b86830b4e16a467285270a1e30b48478cd080a7320c005805300f6163c671407b81c6002c66f85911a95014e33b86830a42320c03f807b018a35340298cba818b01641e580578c46185423440538af6038406b800b00a6015c02c85a70b524ebc6468cd519ba02a414583bd0a1648c41f78ba5185a1ec41e787db0a7d01ee03f857b1906038406b80e3001601641e5861b0c4618542328cdf196e32546838d43051603146a3848b00f5031667d81b3025901ee02b80d500f646fc664407f8af6320c07080d701c6015c02c83cb0cee188c34186850cfa18542d485ab0cde2b24a608405233e119465b8c951a0e350c6a48d470a1201fc03d8cc924fa13eca368ca680ff188c2d485ab1766117203dc50900b2169c082915914620f3c501404d8e022f64634400b80ae016406f80d900fe042463f8c6d01520a2c6438c77025231f41de85c3001631c40268c73020a01ec1f7849328a501ee0948c7d0a1e3212026c059025231f41de927d18de321428794c51041002e06f810900fe31fc0548c8701b231b41458c77025231f42e1804d008a381c005404d80b2169c2d48037126616c463a400b801600d465f810901be01fc06c8c6d051631dc63f80a9190e04a463e85c300b2169c2d4908f18ea16c402681bb1489013633b861b0c4a1a142d385a918f60d3c5c68a45018a1c041cb8b048017037c0848c7300fe0364636828b18ee31fc0548c87025231f42e180d50cee186c31286850b52423c00580fd18f60d3c5c687010729002e08480df00fe0364636828b18ee31d40f4805918fe02a46438c6f0206063c0948c7d0b860ef40268057006201ec00587150f721d4ca4d83ef02fe15c4642412d862a34ca04ac05300ae0252084c0d902123262094c4830b5216aca714109a53a01fa07ec1bb051a032a054c42d239d025604a813c814b0ef41f540958e961ed41f5407f81ca342a02ccd37012a016403f8d3516ba03f203fc0a50af602540968155005a34dc03f911f084e0424a1a80a90e8e511c6ab8d2302da48842ab8cff0a024ad4410840f1976448469e41099a6e2d740528095045e3512054cd3700fe429c26b812d012a1cfc9c9911f1a7e1124001935b190633344068cba814b02540968155005a016469b807f223e34fc22490a709ae02a45ae8d35286a029408481290eb61d740018c7925c631f2094c0951a6e01fc88f80a916ba50d402c8d35025a05540eb4109814a02a469b807f223e34fc2d49095094a4c2a052c5a70b5217bc69380a91b42355a001d1410e7e000c05240a99a46511c07e8d3700fe447c69f8095025a05540168449214e16a46a281091aae10649858541107e02a489d410980b216a42d6822d044e33d207ec059012a039c0728d0680b3016469b807f223e34fc22490a709ae02540968c8301be042469e812901fa3332084cd3700fe01646418615223e34fc3118467021211242d49095232e11b49a48c988253025469b807f00b2320c06f8427223e34fc8e78d57025a055401681090892103c0948c9929a6450495a8cff2442348a094cd3700fe109c02c91cf1aae320c09690a709ae025401c80450516381c67f8d4f197503f69c9873301f9016602c820f0129016669b8b5d012a1f84a808d3716ba042403f911f1a7e112404a8129194e32742038c890bbe1cf48a287cb0eb2075c02c849b0f8611c465245df9a6e01fc88f85a901064c947e98ca4880f34dc03f911f02521cb465141299a6e042403f90a709ae025401c8407008a021485e80ff0251101e69b8b5d021201fc85384d7012a101c2478d3700fe03d401c84270de25404663448f820604a2203c09502aa34dc03f90a709ae011c0258d45080e040409444079a6e01fc88f8d3f0892025465a8c8b08161d82107c20f045f16046aa420f9a6e2d746a2412d9a6e01fc88f8caa821334dc03f911f012a50d4a808d3700fe447c247809481fb0644a5d40a9a44233da03fc07f0d0619bc69b8407084a537427c8095015206440cf8ccd1a62528469140a9825a320a03fd447080e04b42d485ad015201bc07e822700fd02a604a87df02b2169c2d58d37080e10941ef84490d0619bca6e84f9025a16a42d6820f1a6a02a4113822d1906342c0849451107e33e45fc873124fa2162084c095025a101c2d385ab1a6e10941ef87df0cde02a464185a920da33ac2d68227045a01cc115820f1a6a0564224868329ba13e401c8109197e051403d80c5014a21dc11740a9841e04b403fcc8319ea02540968d350fbe05642d385ab1a6e101c21283df08921a0c33794dd09f200e42d485ad0056215ca28883f19f233dc39180a922820294a69807b00fe177c85e812f0216084466045df808a3262107c7df025a169c2d4928f041e011c025933f10e221bc4348caf1966142c2ef893518f9083e9478d37080e1094a6e85a70b560f7c0968039041e320c49ad28f012a1f7c0ac85a70b5634dc203842507be1124341866f29ba13e42d4802b01be215ca28883f19f233dc3919141014a534c03f8c9924fa333242bc09501be00ac0ac8d37007232fc03d80a52282355c67f841b256908be42b9152841f1a0c2d385ad045a08bca7f820e8e6300ac2d380a90e4e09bc39890872976) (ReplayFast.packedGroup 6 0x3c4a093c1272a862322093c12711920dec46f41278146051207ec0d500a2242407e88c32a860dec0ef40fd81aa0144484806700d20b5419480d500ca00d4019803700d221b40928d711c4a09bc15c8e3280a3229409680510e7e1a9c094893903fe05ec093887b0142019c019803700d20c946c3405184a60514096817b0d16049c452863b00a24c14367883b20ba0cbc07e82fc865f235c1ad88c084a704b40bd867302520e0c131800f001a4764a40834c825b049c09682530d1a101a17ec1451a2a1cc2129c05102fe04a40938145125a24842b984c504a6238c376968910f5094e0a2812900a224b40bf89210ae604b4040838f119a411c9848450825b04a4093812d028905fe01a80390996150427d412d807200dc2ed950f124e25048648d15126e177449e891d258223f2094c0350072014427b852901aa31944938937028a1a3c48e85732809049e0288145006e00e4034806b024e04a447680d52a1e1a9c47885f70a7e23ac68a90c711d25a4c4734129806e412c49b412780a2051401a8033006e00e4034806b0b5e23bc27b846301fa163425285f9024e3c7480a41278dca04a4096405180a205fc477405180a2249a040c2c905f9014649784350e2a18cc2cf81450d7e09ec01485690be60cbc2da85290a6214ec29e86b50c9612647138851109a214c3de87c10c22430c38e905929ce11dc23c8081024e157c80d819101be0f34021948509921ce439b87130e4e450412980508d6b00d401c890111ee1a8c8ca45b5865e05142b488fd2076413c713432f8be605142b487150d1e019c01a803900d622942da8385208e0cbc428884f109a0e6c39a87830fa2430c09384bb0d6a176c2ee872d09f6155c960888c8e5b1f1439f45b5914a17cc21a87150d1e1cb419787330bb61adc0a285690e2a1b9401a8039106220ac41488330e6a430c585871d0b6a157c25d816f0e7e13ec2948587039254bca3e4733865e22940a287150ad217cc3478747024e2c2c865882910a644343ac93bd0e651d1e0a287150976131439987470eb644343ac475b90a2213c39a87d10d691d668ce81448e8f1c540a285dd23390cbe45281450e2a15a42f9904710a2213c42687350fa2430c8218127237212ec33486b50bb61774399832e8d6b1a3c01a80390b6a1ad429484fb0e7f05ec35188cc8e670514960873181462352197c32f17191cb60a285690e621cb4823473184c605142b484350e2a1a3c01a8039109e21343e890c3024e157c25d816f069e19cc52584fa8e5b0e3c0a245f3828a15a438a868f0b5e1b94034806b219246a485b910d11fa17e42f94715925e051438a817f126e035435388ef12821c8e01a80390d1a49dc420883b0fa243a435a90290a5213ec25d84cb024e245a38ac0370072176ca8789368e130e3c1d844e98ade389a0bfc1450dca05fc384817f006e412c033803900d213a438a8939064e459238ac92f006e412c493868d028a24dc318838f2bc118962ed85dd0be7247496093ac89d300dc034806b209617e401a8e650066370c0bf8145125e250449b868d0c621b344938875107615a40ca8afa872f019c01a803900d60e5a0bfc067006a00cc01c806b0d46505427b84fd08c6132c2c68556828b05fc0a28944880f26848d7439789ee4ecc27e428b857a4dd2138c59f229108be1388f0c828b08bc0a2828b2c922242145c067006a00e4035866d09d105161178067001e1894203814510fe0e5c4458be521de1c0c44488970d1a54e2117c5f30c4a220c20380fd1112222c21b8571098a216c11785630fda448c1454625872e51ca2f9c6250cf217ca312c62500ce00d401c806b09f6155cb1b88908de30e04aa146258cda17cea3988908bbf176c35d453f8c5e18c4b18893689d319e4357855709f5124e1ac8978880f4a9c1cbc03500720e56336867909f90a36a15855c851745b443f422f82ee21fa0f4c035007207a2107ce212c163a520f4cef32bde38820bfc17f121a013c46f41df809e236c06a88e282ff05fc32c839d04c6019c032806900d64e44835829900ca01a415c417f922a048c17e827905922392096c9170aee23ea094c1290ae615c44814129924615d447b4109879e40fa07ec0350072150427b40d58d422442062c049008a18ac30f82a081531074b3d409d83020b44aab409581e2107c241948b07fd01fe980817b05f501ee36286c906fd014e27484f10d110136691807b009a4ebc06a9384809b013406a94c300b20f2c311861500a601fc23094de80ff51dc64880dd1a0d01ee0058ce280a700cc2d685ab2525013664180e100a601ec03f9451159202a46828cb101c234242858059077a035c648800b19aa035433b861b013a49f40b18cc503be04140d98095009a343204ec0e101ae32440058cd501aa01641e586830cde13ec6508d03133e065404e8cc50f5a06ac23691be815301fc03d94511592320c06b800b01aa01641e585a70b5202a4062928f1a4a32b46468ce119ce334c9188cdd062a142c66c8c2d051a3344a4c939b193e26ba062c07f00f6014c64180d70016335c062928f192644942f940c58152058ca288ac90d0601641e5866f09f63474b408d27197a2fda03fc0531906038406b80e30016035466f8c951a0e34641458cfb196e41bc096407b9906038c03d8d4b01c6002c66f80e1241a)) (q (ReplayFast.packedGroup 6 0x5522418c1330042082a416c63f0d9218b41349409004d1fc631b87f0903f109425942e3805e00b41714819871e4f7a406c1d903b601e23f8c02b00624b523f0c66906691f7e1bd94f08fb71b4c84f933085c71ebc3c195f50cd20b8a3e2c229045601dc01283fe801b003465f47c3801a31823dcc00d226d1ed600691d28f3f00345ac4793801a53fa3b0c00d20e90f5600683d48ebb003482644ad801a12b23adc00d227d1d6600694e88eab0034a794747801a48d239fc00d20451cde006929a8e6700349894731801a4662396c00d23351c8e00690da8e4300348604525801a149238ec00d20f9009e006802680f3003403c47158c9a2062378c68327c2016223bc45108ee20a2365c6c715191ad62bd8c168d5315949fd46a58d5e1aa2312c38f11a117e6372957a8007037c00143998af60e622fac6c924910f1630f83c48a2310f428844e58d3613922f9c633139517a634b8aa4819b03c406640a588120292008c42100211346268960480fb035c03e45b582f649622d1c17b24810c160bd8304861705ec185430782f60c1a29fc1ab281914f634985a28a7705ec99e44e98d7a439226ec6b112c5136e15f969089b305ec9da44798d82307a23bc69327a5119634992ba880f00c43cf43eb99e60162003c14f0202143c003946686530dc419443cd8d3e4bd21cbc37b22c50dd60ac86b886c73a242388e8a86c3012c0228efb1bb611c477b435d894a46f4246950d26f50d6e08893ed23e50cbe1c08383067e0c260bd830880ff11a4233842501e212da029c16700a601fa194c36b06de2562003c73b0f6a457c00383ea82cb059490040cd89060332192c4ef02ce599a17ec6c905924ffa158c3e926650aa6038806f0bed0886064865b073647da0a1c00d0cb61ac41fd85d90ea22b1411090db2332050c29342858aee28b20f4c28104fe3ce20bfcde51bba09f46fc4145857a0a2a094ce4d033636ba07ec01f0046062a040c2a91dcd01ae0a98fa680d3054c09e40678f36448c86588470ac201962ff86d280a3228c89495908023145c9a98023080100360288011001a1bc2028c081002100d612883611d4a1c848bd40339bd23d941418f28805318ac2324011802201444a24011912200344a088c900d2019c1948033005222cc008839f11be54fc02792b7126e2434353853e802301a40148011044622cc7969391043224f2019c029071a22ca007c4c50ac10036452800d00d200a403282b72a86308403383292abe2322006c0fd00ce0194035803302f6079c00683970ab2241c01482b1006a003c43a81e9115e22741c482a5161205bca0f400f83a621d2006c0fd00ce019401981e700520ac41bd800f001a22b446c889910ce074c152818b05f903561c38d528073184c36d403784b20a12019c37d00d2019c19480fd00d600cc36b83970ab2296c486403381fa019c03281e700520ac4034832901aa1b2c0198037007201ac0a285f51f6a05fc7668ec91b023b7c13785b1025105fe0348067065200a415880fd00d603540a285f51f6a00cc01b8325075a05fc6d3826f1e2d0c9601a8033006e00e47198d911e8e3c240cd85b110d9051603480290022088c0a280d500d6194435685f90ba90bf601a803322fd0a2e34e92ac828b014407e893110fa074c033806503ce00a445c88a905620a9476b40fd81fa035449b40fd828a00a40328069056e03f415288a481fb03f406a805100d201ac2fc89451ef61774916893c81fb0144381894480a3014406a814501fa214442688550ede410c38f8391126e0bf414588df2a86096445283512496551c43a42fd80a20514452967311920decaa1428b828a237c46481df06ba21d2028c051128109c60ca8eaa84a705ec82941df857e41120bfc85f00ce019401a8033113e079c0e991771d31051601488b280a301444648699028a46bc41d902101fb00a437588b280a300a4459864d01fa24340a2817b03be05fc02841df8d1a05ec01488b30c9a03f448681450dca00dc01c892f235e1c8c41d85db2042543c37484e9126e15b431288fc80a3014448e4145914a03f40148035006e05140bd890d116623bc82589370d2a0d8c46f905306a20a941c88cda828b03f40148037121a22cc47788c904a2412c1b59049054a4ec449b40fd81fa0514460836b057a2adc4354145871e1a5c014806700ca01a403591d1057a22ac97b886281fb1a5c01480fd010222b497b886681fb1a5c07e412d857a09c2094c8a701aa228207ec3592cd5016e15190ac80a348a44934029828a014407e868d114a00a402d80a311a6020414588bc80b7229407e806700ca01a4035805b1862016c04080fd114a0de40a280a310cd016e01480fd028a461442087d10d7e22942cf805b0d1a1adc8f386b92bce176c094881f057604b435288c5117e4b04460882d117504b60338069064d04a60338035007201a426d84d9064e390a02dd04906ea1d52014c14501fa22943469227108e1c7c42087d1229a0dbc31c827b00520e3c35b86b90e12435c1d9841b02b208e415685e904361fc401f805a824f0e3c3c940fd914a051407e80511226049c471860b0de22332093c0fd024e0204466412781fa0144489806700d20b541b3832907061a440a286bf006a00e46898f831c7e137c26e85a281fb03f40348067024e0b5419481ff006e) (q (ReplayFast.packedGroup 6 0xa264dd0a7125d025e2208096878b412c1e290f0992f0b24a764c6998d231b66368dab03223ad2636c19318d9325672f819b1b7929ce1ab837106da29ca355c6ab03160702647cc8f1dad0f16a0b83c4992700fc7434003800653320fac5d9282207d48394c9184d2033a647cd97033638e2497c6150c461182181c303060d24563908915079122a6a098349125d0c0e4548302991b3be47e0819f1b6d322e0cf8d9699130a0c7924c87832e3a52642c755060d3206a0c81c098ff3d0c16d8f0898fb059c9a84c7980ee31e263dc2cb061131e60398554929b00244a64c77875a3e4263ad18d1c2e06446b94c7386d6261a638c05305de2fe2637ce33075e38fa636c19f1af531a67758d8303323a52630cd770336384a0f4c1e902fd2bee57d8ee09893066c6da4c31a6ba0cec8874c2d810e042c0c54a37946e3c0a610d4d90159307e7818fc9033a397a60bcc172b5a067c0ce8d72982f3884a138d82982b0e7c0e24a379f92067c6de4a01940228da606c42108052fe60b391d497ef4e4432c928a97b352c40e24bcd8cb20a723b6c38d1e89139e273876d07bd0f26013852507912e960b094b096bb3c4472282db1f09090e121955d05652d662179104968f471c2178ab694b718f4aac41f1841607c452d4a37946e38725a1d36d2b112cfe0a88e76966b00b4017802b1ad92c262468421154d2c16046849092c7258c71d46f18cde1bc24acc3151e5d1db62d5876c81d703ac04289592681290e01f8a4295f73e141d78f4a956f17dc2f782472c692a9e32b8491091a110c2004aa588ea3e6a4d2c0e5134909869c8865904c125e64bc89a4951b52e43579391151928060aa8a00951b4254293497981d225e252dc5ad0d11291605483bf25dd290e020803d1b9528f678982371f5d28e6024823d00f128de0aa814f1cd128c60b68a2f847e0c9a516c0d701c6378a50ac72320bd046e29284fd02362452500c1511c1d272e1d081c4935f3de42c08f70934b3b4c6eb8de29343090c1248308932b10bc2ab49939f1a0ebc773494b82aa252a4bcc0db1bb125c6025841d00f12596082945e92c7039470a8e2d1ca6395c0a88235080d2566a3980ce92af057ca58494b82ae053c735494582a20564708494181b603846b3493d84fa0a046e2493981ee12e2466c56d0aca26f2139c8cd04e524de41092f126b524d6210851702c2155a163c0ed03cd02962b4856f058d020e238808327460292499c17b05e21a22498c931047208c479849319e3e08cc7a9492fa506009a496c6a10c7a562c8e346b5897e1ad2493c31902a61ae2491d30712e20d544ac491d8322063c6ba400788ea001a48bd0011b7e112c7f347e397ce11cc2378e0084e309c46cd46bb8ace14c43f193308cd7013c4c942b18562269c027891685630ac448b896722d6448c48e89170d860aeca4b91ab05de271c632859f136226ec262868f0cd50ac648b867b12ce26fc05189d122d64f2c3cb82a512a61f5c3e8896f2c6e59244d889bb133614c499982b10d760f9c4e685db189124862b489aa923b1c0c13c49178592261248ac3d3004d184631c82510d7a10dc32789150c221fa4421909d0cc2489a48ac6650cbe4fda486d60f05920e1c486867b071e51cc4c449138bde108c84a95708b7b0f5c2de4911829206f2486c3870592252a484c4c523ba4cc2483c7b90be90bb60bd82ec9207132c2a184fa9203042c97647c3808a1f0a0f7c1ef041523f6339868709e923ee046809305391f760ac87dc91ef074c88e48f182f6493240ac371161620ec40a48ef94e2013c5444513876605440ac851284d7008400d826a851b05dc14648ed8c2a1b6a475c17713f923a64ab8a0091cf126453f48e580ea04cc1e148d5935a15cc4da4761aa961d8245fd35d11a909b645f826d1485238e6dd8ec3032a397246fd40b038e0704076807891b70124120807891b3193452e48d7a6ba1a2446ad21f0315234e25584a900f1234630b8613008a012c24a48cd919a15a42b68b32919b2cfc2b98b3484e72d1c5a18565167909b65178a38845f36b4117826d04e63662117c22f1b1523262b985751329231624c899a918719ec1a345b184e616c455448c1a58e2e0a45fc8bf147a159451b48bf8ada15a451648bd8c32184caba48bb806200bc0158d8887332f341cc487f82ee21fa45cd4a92956062a1ccd151073230fa3f0d043218605dca94855d0c1e1f82459c17b05920dec80748af86d25242456c5ff0cc2156a455d2ab24b922a6165820c914f0e348be48a5886a158a451d0952c55228634484f50796016244fc19d1b090d26168818106912276085818491331a4460a48978d1e4cda3a1c3cf23621d0a3bcc7af25a1189621a86248eef01d492d47658c6e4f3c8dc43c3aa4613e2100c645252102d61e183e0800b036c3bc87770eca451410080050169224622d83dc911b00ac070910691170e3c81293c0911315a43744883854a2b3a43fc8710ad2486a41bc8710ad220da40ac6d30bf6205243ec569208d15460b384ef0aa121ee1cf926a90eb090c18248718ad248ea437c78528420d72436c703277e21ae30986f890cf0e244334869886a4fe48d7485982ee2162433c3591429218e0bb885f83a63a5242dc23b286121661ac95f12246019c42386610da1215e82894b290a71a8c27d48338d82) (ReplayFast.packedGroup 6 0x24d456245518d1a13144344399937e0e642a7829f270215443869415016232da2a8c39927020a7c2a7870d282a4d3463a90111b3224821ccc399138626b44e08d1513690e665039381053e1c149c58c2b1b220e6465b81e9264615440b3879f18921232615c16f1ad230ac62b868d206e415c61d4c2b9856316c61f92a5098a4f32624cc4925d1227e0d0889e805320fc0144dad857a0e34acf4b058d922c126d0c37f190d1bbe1c594370ddd276654389d9287d366e2b88be29b3359849aa89169b2f35bc7724d918e1640420cec19d1f952f665ec81c29b031a1c6c04d8d86ae2e0a6c5c28105063c9a05ed0990179189e30e8627092136266ce8e3f032a3ab2186c30d1e2a08d47a9493d927a36526b7cd6f1f15361e0aa894b1c3d36169598a269b07108c9a788da861b08e418645258a4a43726c0c747069d35fead190dc9afb19bc342868311412c9e29a8531164d35d6ad98f6107563b5a0c6c5b5031a32126b9c4f7084a499a214c42911b535c620d84171ffd35be1d78f509adb3d746fb827f1e6d352e6a58eda9ad7420ca6a4d699716316242ec85d1051359e3828fcc914b131445243e387ca0f8c03b948e933f14c44cf445581ee544491984549acb4024746850b1fe5358e7bc8f750afe3b5a6a9c67909e90676782819d1cc10d7e9388977139e0d7c4c24a7380e2428a4b4ca7312d1160e7e18eeb0b063f026a7cd511a9e15fc2c08ff69aa33bf4780857d1df1353e7fe85832009352e76e83a91d9935262c18fa69a8f3c14804857f2021350e2c08fd69a833ae472881951b65022e9d280af2a22022c2484d3f84f22e42630cc611cd934eeae089849a73393c75b81951b6134de462898e9a6b0e4481286ea96f731640518b8296c32d845bd4ccb977e12645f8493d927a332c13e82811ac5332e6658d68927b24f40ca8d3504fa0a046e84d359ba609fc74e493d927a38bc13f8dc69a6731dc7714d2d9352349e02789889a4b499472086b89a3b0e2c15f96132055346662b881b1705345e5c1838b18b131de63b8f4e84bf39dc12f8e46935f26bc76b40df81be3b5c0708d8281bf039406f8d969a27016420a84091a812e4e13c8b929a1b0114025848c9a1728ec2b38a169a132dfc8bd8afc90fb1b4c45686d08ffb071419d81be80cb1ff41c5856910fa1bb4426855b0e32019212ec38904b9341e86286d1107640844124d0596161fca3f0c7e1071633ea681c7e5278133f63758afc99f7213443e4cf9a5e636fa67bc569147533d6a69934700f933ce1fb802690af17c440e91110ab10a3e7048ff3200211c442b428985120a3c3164cf18d461562677cdfd04fa0a046f0427184e238f2676c81d23452e661878b98933b2674051897c8f631ec41f74931a74a468c0e3430d846e24c41868f0899d70414a294ce7887a4f92661d3271f612fae2b38ffc80a7014c340c6730d011a7e9368cc288d71b04b1042e38d3e0b8a0b2c10d02c90a162ba8284829f053c235494581e62faa2dec6a70b7905560aa894491231094448435b836a0d6a672c58d271d134622184d08003054c0004ce1a26212ca512c38d1449337e0c88c8299bb527c0554cdb838a5634088802698e3186c3798c709927010c64948ed8cde23b266cc61d0c4e12524adc0a312b5335e357949503761eca66ace551d7a06546da4ca3994611cc65c4cd381f612da42bcdbf1cc238247468857104102060408f5499a31abc3864ccf8d923bc24ccc6c9067e1ed4344440f881e26644ce8569132d26662b3856f1379103e4e189990aea26d2003ce771be2391c7d78f9f1f5a103c0034ccb84fe3632624c43d1662122a340c6810d0a31c25d8cffd1b76112c7f14ba9989239525d1c0ab00de08324d9cf511f260eb477248c9936623244cb8577135526ce4d989bd0ae22672490cbb1175215cc5d148d5a83206fa466c8d5138623344d948d591aa23344904cc981462602643ccc9190e38840c98e16990f33240ce8c869993392c775818f1d69331e7618e5d031e3c02662cdbb1d8606447804cc3a6b208ac16583049983540460b4cbf9df239640cd8db686070c0c1094cb99b9235ac0ca8dd4996f3c146df81911d8d32be6878fb097d751549ce486b8dbe1b84336886a917f22fc7f54be788b6207a26acf7b09aa365a3f1c7e317d62f9a64acc951e0531d62158c74945b32bc37e49d781c228b2094c1291dd90c1e4eb816d060d32d619082b31325275e18391ef061524768ba891d13ae3862659c39f06f932c61cf965b195f1bfc33d92c4995b163c9bd417d865605f245fc4751c0516c67638e61032a36fa1a1c3430d8e22fa26acf5b1e1616c47b443c7878e1352074c0e301d203746b244078896101a354c6990d512e7e2778b9e92d325a44ad836f130d07ce0f9822298ff31fc71949d7833635f24d2c61313ad25e64d2897894bf4c1c1b68a5e995303ec079937a932b059c4ca499393263d52653cc6d1e0932267828fcb03263b1a278c4f118e131d63bb8556841f31d410741e99cc23c140c78ec682ff07a40bf8c891ec132961a58380994739646db81951d7d2c162d18bf8867b06143918b0482370cf413482670235322e7ad8c8b1dad32766518c9d1ade067c71a4ca39d9e35fc0d08e1a99434e9432b8491231611140574c9f887a19042334c9d833606746c940298c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c9be86570df219b44e98bab15fa00d454c46c386fa42e2303c641087a12943c295b7274a35ac5fa44ffacc23c6465b446b8b2631021ecc6c50c82470c3c295b707960f6402c93a517ea56a43108a4488670a9c196843308d61c0c9be922d171a2dfc5b28b75120e2b1a235c43316ca2e445ba864b0aee1ba442690c315a62dfa219c2a7065a09e4381937d086611ac027922d114e2fea235c04f178d10ce381922d26fa1b0c9df9415292e184c31783510dfe0e14303843302ee1bb419987990f3611ac86584ff18651bb612a825914b910ce57e8a99175610cc62346078dde2f743828b968bbf192c0bb84370aea1bb20c4c357071606221e9c00918390a9e15383d3171d16960bb85a487a70a9c1e9804f18350f4e15386070bbe0cb41e9838710b1227e1c08fca90b330dc62587051779212e46a820e8253388c44f81288bbf0a9c2ef4011891a00440df45df81462e4a2d2c38700a113b60e2941923250a9e19686070bbe13b415383d30d1a0dc495288410fa22dbcaa88b74854f13b437285a5054e4df43d4c00916dd169627682a7074251cc064868d16ea2d5c5bf91af098a210443487d102de1ae40e3852928324e0a153c4ed08da0dc43468ac711c223745ab8b7f071a40c421a8843108220ec42387bd0fa243a438f86b907620ecc153933914ea2dd40c8800e89db13b41b286e510964df440092a5001220ec3d48bf289db0d941e988010d1a13b4818883b20ba56f461144ed97420b0c1c381770b490f4e32b86c7094a570c28891bd1a1a031ca6c83cb07a620fc02c86ad272206cc0dc859709da13bc3aa8da09097200442c470582ee1c122efc607065a212c61c8b9106ca0b0c1c385df183a31340bb84c5105e014434a8bbf2386318a425d68d16ea0e3c5bf83710ae6248240ac573098a2052377cad501aa2f42376c3570dda212c3774a0786e2340a4e1ca1d05064a7a4d6c3711a0d24863f290fc84bb1e6412e460792422e3c5f78c370c0e312a3b3c3570ecd24864908b75184625460bb868d070e0b0c2d2485998462164579492190022dfc5b28853a6620dc44294907a662086457348018d1a4abc40d880105860e1c3c59576914f2bac5aa8c1890a7432c42292a490173ef47dd85091cf91ea682e95bc8c0f281c27f44e98d1a13a22efc3872a5513fe2b885de8733192c2bb9214865b26fc02dc05b0c0e0cb41cf839909fe4fd49c886790f5242b411090f70be208f4a58922f175d1ea6187905b05661ea41bd8c0f2a62241a3d4c30f06423d447a2880b0f520e34572480b871a2bba3d4cf4d0a12141c7388f49283220fc42944ff80b6181c196839f09fe449c9be830f0f52505460747a9985230ec57f8be318aa2a845d686c10c924cc42d082510f521fa227fc05b065a181c45384ff2c5e43ac61d87b90db243ec1cf90170d820c846148be318aa2d14262857107d21a4c15e880b1f1d13fe02d8607065a0e7c27f490795fe31545d68aa1071a22be324876a914f016caf9832c89ff538482d82b32b350cb66148b830c0e0c3c19683990d8631542d08c0f18760b0c1c395bd098a05dc3cb805108ca4a1c5d68b450d1e54c425e8c50865b30a402d86ad09fe4e44b24838517060d5c196905d0f42416c1d844ff80b6229c1d084ff1b3630ea453d39100b513fe6c68c3b098a13fc4578ac289ff0cb427f879b2196229a27fc1770712096427f843717c522be45787ed22461d9c5c148afa6622f8a274c951115d0cb619684e8915f05dca9286088c0f016c4e1860686e718fc1b946d584320e345a646078c0e315a304c6cf107643a40bb855f0aba183c33486d48c0f016c5c28b830d1a30a44d68c3b098a0e1499444e9a2f62be202dc05b137d0dde34c83770d9e13a441d86092ba9016e02d8c5886f3133492f437387b61a9caac405b96f60de402d837b02f60dcc38691a6816f037405b437396f6016c1bc837b2b2e416c1598c9715420db46c980a112423d7202dcc2916f62e2c1bc8b4515420dcc02d86410c0e57dc9698769887a241a303caa106e630ec5c586e9109e453456d838f115e4b244458d2b027607241cd81c080b730ec2628bad161610d43b491ff0c0e57dc969805b1d4927061c18fca86f330a462b8b8b154218e41bc8c3b098a2c2c55f4955847a56223b5d43f0ed6278a01ac2a5006910ce2198a24914f2be45778ad90bbf05dc4aa44278cee35f21ccc9bf0732109c9c085df073e07040e19419274a083a2efc427073230ec614839f053e4e2c9c0939105722e949b889b30bbe15c45d78be28bbf315457f8229114d109e1cc8b830bbe30ec0bb829f2716109c1d082b926e2416c75044278732153c4e08c3b18521a8c14f938b270207040e19391057205849d287c3271231542ab8cc5084e15c45a38be328b2348482d8ea88e0b131402845df82de0e642948b830e0a0e141d08aff1b1a49cc161879701aa45343e885df18a91c161cc8b8318524e046c6939701fa2b145f1865727221c1462a80d515fd2b1661d84c5170605bc21b85710ac6281e3f691232b7927061cc89c113870e7c6148c5718762a843468ad7107643a49988a1f17c527062948d18936b2ea477a45df862e08542ef95c6935b2e046148c57170630ec3468365058613149c88c55250e38da49ac09d02651e7e34693f325491c160648cdb175e) (ReplayFast.packedGroup 6 0x16a436c862d0862095c23f8afd15e615cc26293c488ff0d442d486c90c9a0e4437588510eea096c69a81c9063602cc23f8b890b2e0a9c78c8cc50ae62a3a18dc7fd09da06dc42542a7841e0cec8c9425b904e2a6212bc2b306423e747a741a3a5e64e94a8895530022166a090c641094a1e14ada883f274a2fd2020c6530c821294ad49081274a4e62014c03503460ddc1cf9391076a0acc01491a11622319c1c682191e8a49b47914029806a068c1968377073e52b41da93910dca11b41b8800900520104586868d254a210c42088470f7a1f4438f8af314ba22d44588aeb0d6e1ae48f385e30bc214cc58391c3159e028453a933922b60ab41dc404186e2010434692a5108621043ba880f229a1f44324838d04321ae432d831b0b92142c547404186e24a94423871f24ca2ab2014cafd06e200a40208843254901063ba865b153100a61538a96801f0ddc0d180350642003c0148383076a46841598abb06d23d0a014c39f064209ec8d082b30ed9003e1968377034600d49fa867b073e314c0b794ad27221b94236800907060ed41a380292512010457e925d107643a45678435001e2bca020c3710ac201045dd92a5108245342fe8b1c80830dc431b84352062210c420883b108a211c3de880f0f061f4487487570e3e1fc4ac8855f001e198433284c7099215e43f781210c9220cc12d82570e26010c02085c88243003c090456186e24b84420914d188e17f45a04029894a339c6508028896b0e44966909b22c10dde01a81a306ee1c1c1da91a105663dfc6358b110dd6215438f85610ae612d45484561953612d61b6870886ef0ddc01a81a3076a12d457e881515e512d62b084b486ef068c01a83b516260dc41bb88470e3e49945594561902a15821dac39b019242b41da82208ac32dcc54744b596e62a621dac5f1047a48bc5ec434b876a00d41a583210e0e12d459d869306d20af41c78f8d1f2a0cec1cd8eb115ea1bac69a884f031e4b9a25ac3211f6615cc625434b876a2d4c1b483210e0e0d2a23dcdf52b890ed6383837113810d2e1c18f8c846f094441941a78c722a620d1c035065a08dc1cf81a703460d2c9be8c3723420acc6258bef162215c41c68f62869730dc1cf939102f61b9462584c517de319c21b857107d2191c0048c1b08f6196413190f7076a0d2a23dc2b323423db415dcc0d225e10120d1c237006a1b9c0d38237006a312c61b839f272213145f78b4f1622319c21b85710346158c0b78c5305761b520d1c3e90c9e15c421b87e90fda1f04407871f08f6158450e827f0345069e11b832d006a0e7c9c884b528e64df43dc8263013a43ac87b867b06a205bc0c186f90df61c1434692a51086210441d88450f7a1f44874875717a6247c6198a8f2b7618e435b8bfb23ce176c0d38c2f0eba2e9a382c4c50d1a4a94434884110761f448749331001e157421890fb172e2fb431f91e728c91bee61183510cb24e443728bdd1256311c54c800907d2204460293171086176c2ee880f1886287410a8299048607dc2de80268df300d411b84b50dcf0e0c8754121966e24ec48c8120896b08dc01a84b50d7a0e7c9c886e715e62f4c6198a8f086e0dc495285a10c722a8a373c39f27220dc4952884310761dd4874933115ba17fe5f6865b14fd12d657e8a99054f1a344ba4277974a4244b364237846e31ac01a82770e0e251a13bc237054e09dc635434b8fd21bea13bd133186e574c5db8277150108de1538707006a17fc1a5823718722fc499890cb108a565c1a88377a6062aca11bc035102a26b4164955702de565c1a8839b14f24c0c41d90e920ae08dc3738fd8869700d42ff839b04c60a9c37c834b07060ca40b78c3923b20aec36084c506ee4cc48658845096a1c121bbc4c5164a2a0c31c83768e0b4c0c53646f9854e26b440a8bd28bff0a9c38385ff17e21be457b8a93054a094431c8811108611e41598d108df3214c5f8465b871a19244f145ff902a26b456a8b7314f117f61c691788ac30fa44e144b5908a1a648fe85fd0ec50a9e62582a718990ed61f487c1101e11ec5768a1c85bb4b2c34b88410fa25542153cbdd13f6213438c82a710222a2a153c371054d09de1b684c52ba62b7c8b9839104a20a94428884d10aa1dbc861871f076a156c2ff8277032212d20d3c0a125aa069c1e5811d072908de1b88d07102a29e4408883b204242ba0e7c6390fb5069621b82bd2782222c427884d0f06430c2ad866105be063c4f441218ac219a4228902b05ba0b7c20d823702421ca40e781a501c20ee2303c0af01624e9400d806d12210e6632a829c854f2a646258c4d17ba1a3431c8398806b0cb41538433006a0f64381937d0cae1be433689d3245a2e3437f838516ae29c44578ac687b300d45ba803517220a9c1968433006a0f64303865b065a0a9c219803507b2181c38243d9854e0cb401a843307b21c1432dc65b01162dfc2b98b57214a29c2382cb7f0ae62b1c5ab89d914e11bbe071958083470da41d84051a61240aa01ac32d086611b415382790dca195c38186ff0df20e1433689d3006a308c0bb83570586013cade8bfb0f2e1e6ca4b914d21960df418c82d5174e10d4028855f099215e43f787410e92053ca2981a2806b1c0c32b86f90cda274c37f8385245a4df401a8177098a0d5c0288a77159e2eec4418036806b)) (q (ReplayFast.packedGroup 6 0x4f02008c011000e0d2c2bd82731676281c59941218022048440a8b408243001c1a580110af609cc0e98a6b111501061ab837116350046003834b002215a42b68c228023001c2f0834a800f062400380412172525c83292fd0312001c02094972172419400881250241199602e8e628c9f065472d428d898a0a32324c54f1dd117261ab87e0879b0afc1c58b0126e506262e48b510b92062461c8c4d0aca0f345df91b90fda43a438f87f306d2074c2c48ccb0c92461c589464986d242b415183b8879b17246268c390aca074c1e68c1d0af6288a323c7d1205917262e48b390af617241398b41098a2c2c3d0864715720e4480e8a688c8f17245a0857b04e6191c58e93c32371191e2e48b41098a0624320876910322c8a2fec6410ed117260e9857b06d22e2c445418983a606242fe8b3d16f2309c1b485c88bfb06242bd8b3916ea308c5c583690fc1178e3bb94fc831306245a88189172206241b481d30bf906262f181888c0f0df4a4b45fd989a17260bb85c88bc715b42f0c1d306d2222a2e4c3872b7106265a0818916310f361e6852b0ef115de96f8bd28337396c77e819b1b7115860b78a9c8ab715ec2ad84991779156e2588ffc89db45ec88d92a480530cb401a8029073e1c0ca5644c781462dfa23dc531200910a697983b503d10c6e19885b085cb141c2878e7e808300d4014800700820d448fd82e5282a42843098619085211ec18d83f3098e389c427884d0f06430c2768ba7167230bc88a8669051513b63259229034a2c72263cbe9164607fc7d894011e350c6e53f8575063511ee54c8c43168259cc0ff8afd0736564c1908f168853313461c86c1098a318c2cf8b5120661a4c9eb431b94fe0c6c0d28a628637192c91481a514c10b96014800706a2010418d82e5024b10a44f68bd3097e15cc58587cd2b8a04945914429978e10dc2ba8825109a430c93a855a85cb47ec214847b098e11ec5ed8b21179607fc34781252bce4f8c172447b96522fcc5e08c010aee389c4278783028910a65328a7b150a10a4545431b80820c6c2768c39183a4cc43f387af08f513b65928bd72bca2f22263cb41184610a629694d72055048654c8c0518862d048338baa800f0104263832d006a00a402080070242060c8b1842903b216442c994db035a41ec276941307a635fc0318524885300a40038041006a048419082570736476433994f12aa610a460b44eda9e24e645874121850e15840e4825709da34d40908fc68ac30a1c159832104ae0fcc6cb40078082001c263c32107e63eb2235d025216910a60948d3287e70fcc2ba857317a50fce5ee857718450ed6057942901610876190959482530acc2f88934800f0cb401a804100520c84094833b0682095c10e81db03b2164ca6d81ab035241ec003937b21560a8411e922e800f16441e984f7241e001c917951b2a12092c8588d7e800f0a5c214800681d3275c0748da2800f3d3c4a08006843b0cb401a8029008204a419d8321043a0ce6a808d32843b0c8410e82719c8e3b8c0cd8da4843b41ec101c5f11a6504a636c8257013a0e6c52781290406076c0ec85930292502c498956884070e6c0d1d5af04b504a612b9557073602741908009025207642c892f30266238c8768bfc8253181caca412187e615cc2ba8ad4808300a401a832d002205ec1bd82c929e2565ca7682b30082493c36e92b1292e06e40d68c4109b212ac4c988090251010619680350052004402082c906f605eca7894ed116606040c181a3024253844788c1703720d144688c41180604c4254858d225e234c0138401043a080c0fb4121806a00a40d1816f06f6565c15982c902f653c4a7684d904e2322c09080b284e3365c4048fb8834706b4a7041939d26064c0cf8d7880830decacb8f9d05660b240bd94f129da010492786dd2562525c83281b909b206b429d88d11882080c64e84ab095242244c9404186f6565c7ce82b3059205eca7894ed29c223c464588b3037211aa008c32d005200d4008827100820ed465a84ed0b91048615284c71531010636480410022525c1da81a31f3a0acc19c8121035a4152090d4970346048419cc99328723272138c351065a00d40148011076a09c419c81c90ac117260e483b50ac334d4059901088ff220c53b4339865a00d401483b505660ce423f44c7a27a14ca23fc6c9008232dc0d1c08b0ca6068a138c32d006a11fc0144121866209c2020c041024111fe00883b51f3a0acc9ec433986760c84040431b8246302212dc1c12846083a008c33902421b24359801104b64e94a889553016253b49799035037e01b433993a684b700441da83390242095c10084c715fa2bcc059922914aa0db47e340b395fa15cc5794011876a0ce409080b3274a5444aa992f30022165a059c257040202cc57e8af324522b3a059c20106a20acc190839104b634d437581c910a20c6c3ba80b317122a3c2b989b30676331219cc6530d92010404583b508fe186419c82570ac2407c2768d35039231b42bcd45d182d0ce623f83b506a20ce412b857915fa2bcc2b990e08af30acc1908c771a6911fe1da86530d920104045847f04ae131c2b0cafd15e615cc2768fc6898f0acc19084c709da34d40e48d6f191615cc299c2a5151d13b61b484c986da29a2263c25b2cde0da4532447f876a194c36480410116) (ReplayFast.packedGroup 6 0x1b9401c82c6801f001c357800f27ea09da060c703000e1abc00793f52972004436384cb0d462db406081b711ae1484378942f28650306351800709961abc363834b28461ecc29081bf17f20c9406080c709063084a194039800e003c35793f506fe52e40088039284606dc643413f91e6306a075cac7009e2baa06ac1d31dc5003e06a800f01d6004438185c7165503ae00780d50dca0b1a007c0d5000e1abc36384cb001e1a8c07594230f6614845fc8ce90ba6355a075c00f0d461c0c00384cb01aa58dc35786c701d60e141cf84f9078613f41af835115722d1458c8c3d22f503ae00786a3000e1abc26580110e02096c30d845c801f001c26580110d5e00e4a11870f0a8258ac007859709ee4e441fc8d73036e116c10740d58022001c357813f0e0603ac03f834306720e7c0db837d182e021c67680d486730d0c00386af01d601fc00883388687001c35780eb00fe0c84008903881d704fc00880070d5e1b1c26586a30686508c2908f1917f206fc0759432868704fc35180070996004435786f10d960d2c1a1845d8d5e2db436387010c26235c4cc86e286970c8481c425b800e1abc12d4339864207c619c8270827f0e0c190951881ab1abc55e852080ff04e409b9301027d004600396370d5e0044a5c93f5036606c403f81f10e06117406a96430a4219c426440d588ba132c19b901f06a22ae45a580d5163107c603f8007002252e40d8834a80ff001c00894b9035a06c40d986af27ea01fc38181f12c861484338845d09930df4371445d8c82178c62041f18e060c8435786c709961a8c29093a926ca40d40f84041883e12da008c011064201041cf845d06fa3e2222ec35716310d7e351953122c6139a1a5c6af0dca00e4163428d86ae297a020c28d000e4e44381942d2c6e08a49b38011008206bc0bf8ab880831abc380870328f2190cb32918f19520102146c00727220044372828d058f20e4597428d8d5e00e4a11870f0b22003a008c011073e09de190837d2a3107c62cd8b1480ff0c841bf9518807343bc3874011800e1abc190801100721c0c03f81a9284609da03fc007272250b4a3c963726ce1abc380861b0d8e59940b593a9231e4d942ac94a519e2237c3d98ca9151a2c14667892d03e231fc5ae847f06d236742258f828073004419080070d5e1c0431093912c6e1b9452085930b22076c01c81a9284606bc527834f001e08ac8459095001201fc03b83ff003e308458a407f856e05fc57540398d5e29042c893912c6e1b9487796650a3e148422e87c50d0e314c0d5817f00122baa008c321000e1abc380861b0d8e0044381942d28f201fc36b859b007206a413bc6f9162900e69c886af2cca00e4a63407fa8f2001ca1683210d5e01fc0d494230df24c1c6c4407f8d5e4e44b32816b0ab233c401cc6af0e02186c36384cb0f66148446b816b0842237a008c32106be0dfc7c4400f8996228c27b400780fe001c00780110072016c01a80290df64df41cf965b03061bfc33686132262428413b4039802201fc0e9903c8023003c03f8007002200e401a404194d22ae45a586d50ed62c72008c07f002215ec57487411f65003e007807f0022001c020837f073e4df436a87411fb50106007801100fe001c9be887b00821b5459c874116822c64161828c80ff004426487050ab6001c323857b0aee0d2c9c086d90dae0044324852519660b1c03f46498af64e045748b271f4d0d2e32381d3069619242adc6470af62ba40e9855a8c9315dc32381d30af60044324953115d24e045938f868ec73f142858e828e832d042b28b388df303cc07581e702ba071a324c57b2a622c9c32446d5871a2ae20d1c1951c95004600380110df20c840d194150daa00d4898866d2cb51b562bd86d48347001c37c83210346003c0e98ee70af64df491681ad035650b4a56822926ce3ecc7aa8cef26ed1be637c87058b8e191a37cc6470af6068c00880070d8e2ba40d681ab0cca50b49c886f90aee19043a083410f6a48bc130822920fe1c147d6474186fa1be2382c17f26ed149627181ad272250b433290ed270613dca39870104520f6c310837d0306084c0fb85248df3191c2bd8ae9270200441b485772a624b3c7c34577a22e191a0d1c011000e0c840d186fb0af615dc658837f282a1b562a786f88aef001c0d186fb0aee1b5237dccb100691be69678faa83470c841b480070c8e074c2bb8edb1966068a12dc1c301d6096a323c00700b61c0c0074577800e15dc1cf837d0c8d15de2bd8321058e2c5407981e702ba24c203fc6c7268a4e0c2bb94950e02071c30f80eb00fd191e2bd8646858f508c0b182c7038d1b560e992fe8c8f2ba4a8c459b82c647522bbc15d274d004600380110aee016c01a870300730e7cb2d86ff0cda00e213bc2770b3653e43978bd88bc32eac24c8bdc8b8f074c139457783a60c842adc57b1dc64e042f18fad1f4e15f47d1434b86423b6a139c3211dc5062620f94f48023003c00881890af612c41398c250aee2fac5ea42738b8e156c5f74189801e15ec00884b1031215dc3879000831309cc0074011801e15ec0038a1f073e0dfc0e9857b06d23bac5748f88800f00445a880111872001c1a58011031215946278273a502191c4204189800e0d2c0c48007070506261b4857b1acd04861c692a0802304840084125a042))) (q (q (ReplayFast.packedGroup 6 0x19f421386770d06193c323421183ae01641e5892f0b52169c33785ef0c2a1b8c34185ab1a8a35546ab83990896320c9748c99206a11cc1e88fef07d6084490e43d18b4e2fa20ebc5c703ae16346ad43998b52169c5da85dd1775075e02c83cb125e171c2bd85a90b56338c6a2800b0d020e6491e8421272a0ffc2a08cbb08da40d40a8861b03ae4ba422e8c7d07a1186e02c841100161d7c3db849e87333554311861b1a7a122c6a2846f1aae15ec02c83bd0b4e0e642ee8be88d03169c2d494448cbb169c2d48b9a8c9f1924b288ac88c9335542d485a70bde355c6a686770d06147469e850727a9171e6ad85a90b4e17bc6ab867d084e171cac287068c8f16a42d385ef0cfa109c02c8d4d1aae32ac26f85c68c8701dc87145ed861e0cb451045d39342556a2e8c1af0c19171e2d385a92b5517162d39157155108462d385ad05fe08422bbc9a7138e0f3c4c7455b9aaa35142c08ce28a4b2e8c18445238ada15bc47c450380020772275c06300ba12e2273c3030dc513261878c0a8907005402f81348903173c359447d8b86246a235c063219911766718cdf1999116e9ac8c7b0445115e9cb956888830e0465282c92aae324220ec435119d053e978814e84ef09dc73d441389d60bea1fccdb90c9e3b021f7c16d27160c9a1f6c67b0d01064e0c98ea287ab0ae404043d1a86a338a1e1d45d2cc10e6620583ed2446127a1a5d41506950d7e967910886971a8c8fd9204867f01d44184213a1060ffa0f7c1ef2166084a192ca53014627f2186c72d069d0b1e4548183004d07469ed86b880030c8400041cd83a20734b2642958c8256da141c37d0dbd00060008fb084ef0c5479941919dce3ac40c88da684e715a480841979cc23b1c0cb8fca84b72dfc2ba8b6484af33bc7b38f2b050637aa09bc3b5282a04da125c4cb114213d43a7851e826f04e409b806d298508064ac8e7682ab0ef420483d107dd04a603d926280ff3e2475781991b4900e61c7838d04f22b2a007c4cb0a45001e0aa82c68003003c00380390002508c198807f0e1a132c2c8807b0786147a03fc00f0e1a00e41258385001e0004a1180070662164428f807f0d62132c03d84f5212a0d440e4837d025242b412b820108d5092e0009423000e00e42c8851f00fe1ac419884cb00f613d484a84e3038e03242c9857b09ae003c12b838f1fae3f4475b8e851faa081620b896483473434679848c81d3147c02587328003003c000870c816f118c59893a52b5101ee33686710a4101ae06e8473264900f66d581a31d69000601c832100023e24723819703423abca6d8da48023397c80384df1fc9000601c8591000e004428f804b0002164c190806b07e220341168b1508da4e9401e406b8072164c2c88001001e1c1c36b86d90022001c280857b03b2076c632851f064239dc7d18eaf1c8e3e9c01f806b10420414016841722b21d1468f9095284225c4ac3822d2a263d3a008c0470072164c0d78011091a001c1f8880d045a11b419080010b2200f67d18eaf1c8e3e9c6f8802d02ae105c01e80dd24f500461908001162a00e400381b1035e003c38386d9000201ec0ed85910b2615ec1be80ab246602c4220834f08921184342908b08ae425432a801106423eb47d18eaf1f5e37c420c80b6800300e400787070b22001c0d4851f00020fc41fb85930356310413995b724d20f741fd86d7156e012c40681db03b215ec1be818106820cfc0c1802701d2546c51c81f681d308b4190825b000e140407440018072003c38386d70352001c28182730b22147c0d581ad03b607642c9857b0a020df40c083410306081414a8277245e092c11e822d04b6290c1908da51a3e39dc7d38df101ae000213bc0390b26001c190800f0e0e164428f857b0a020a5c1cc8277064a24b4186825b064203a668f8e7701d23e9c1a1c03f00010a5614a8256840b012ca5e841d077e25c484a83e107aa17b41024295864225b2139d4db007300e41a1827318d2321ca11952c84e709cc2c680070686003c1a5942300fe51440e081bf0a3e19d435880f1083e120c383919708fa025425986d908d20a5466e434b86960d0e007870d04e6003c003858d06860d7ca11945d20f6147c26585c507871c1c27a916329e202a21afc2730686478460b434384e61634003800f00f60d0ca11945d20f6042c03f94510a3e132c03a85c50d6244bc38384f5232e0ffc36c87fd0902443a1a1c343064209c21a1d1e104e5081610294d086071904aa942738072001c2cb854104e60c84980827084e7001c2cb85412602003c1399501190e537c8d28707056601ec64d8641274a110414481c284e7001c2cb854126020d2c1908d33037225e40db827306be0f0c00385970a824c041a1916314021404aa991a3060653c453989db183e28f4a108e2b007e2bec637841926dd0f0e1e18d3286730ce445f43c386760df21afc00f0e0d0d0e9f38e80867311bc2398dfe808303c4020430386060844037801d01550ca62be8ed4858f252c6c381531c19096e163825b1ff610547ee43259b06174415442c7882e0b1a03fd0ef00fd01062418040858f104420c8fe084ef4d6484b90aa84b7104c20d8fde81ab0e3c8a790ae816f11cc05b40c18652452a01cc00f0e1900462e6865c801f004400780390e060c8406080d5165503060608039801e) (ReplayFast.packedGroup 6 0x1bec25245c38b264be223cc5c303090dd61ba83b2829f053c410428b808e3cf213ac4cb0d46171a12ec36704ea460c145425986b20964433865f0cc611e412e456386f60002276c3650fc9139e381937c894b1d041bb44758f6e1d4a1b5c36b0d3252441d885fb25461e8a230c5690b9110a61ac84ec8607416c23f849914fe0a9456e43018e0a294a028c3010d46014436f846106f6000436d94150a9a0c0c27f81dd26363ec2181c3030851118618085410af600d40288187147623ac76343f382ee3b1a180c6a300a21b7c8d58541137626c44b389c70d1e0a162cf84c50d820d44142898506f64ff44bb4285898a0c02028c05113760a1402887030a8214a41f989b10ae609e44c288b312ee1a4ca02428580a21c0c2a089bb050a27440b789b1098a15cc2308563086a263c32088f11a7511862b993c2850b14a42a0805102de26ec14283f380a20f6638189d0850b25dc4d8885d2055014638185910d4615042bd8051050a00041ec874106f6139cacb82b32bf6322a1dac693067b0e3c0e842859476014638185410af60cf43a08a530a82164438183f3067a15ec3a083b5050a01421daca530ae6331466383b5050b22cc2b988eb1d8501462a085910e060fcc19e857b0e8213142c685290c8212941428cc709de1184218805113e2482c81540518a5211d402889ee867b0fcc38185910b1a1a8c2a0857b0e66061c19e95010606139caa991a311e2495c252931b050a26ca19ec57b0a8216342c8870307e61ccc0b784c50a961534294833d0c3a19dc2b984a5141627c4ac891df20550cf68c490bf030e0e5c478837b0c26190460b83df02160cf41428bb114111cce00083d911e20dec3208303182e565c27782b319163e742b98bb108fd0fce38186a30a8215ec1f9873309ce28cc000837b07b11cce38185410af61d0a1f9c7030b2216342a0857b0e660fcc3a1ca330e83000445983d88e673ee4277846317622e9a1f9c7030b2216342a0857b0e6600041ec88f106f653841cd86130c2e06e4159849119160fcc7ce47338a8228ca30eccc520f63ee2252c541094a327c9d2861c8c9300a41bb412982c60574094461da386129421e835d09223104841861d0c4219245984459941a2c1a229c45908a6137a285c50b0a123e8214dc08d05351cb611f95828e0b1c14519471793a226c44d3967513751c162b98a3a8e030e1c4c4403187d200c233bca1b0cee0a1650d82850ae6283a37cc17b28ad1bc64008bfa8dbb0dd4a6446d58c76259a365c37b10f51ace3f691230ecd1a261bd939f0a77419429d86dc8d0b26c440089848d070234a7c466b8cd625f2172c80b05ca1d8a340c9ff009e28a233ec97513b919de1428a1083df1a3486b400b801607ba209c00b0825166e005859a8cdf002c8ea465d801624ca22ac00b08a9014e00580528513002c14444f1801613c2327c00b1f0119260058a448c8f002c9d3462d801630c2311c00b2bb5186e0058bf885db002c17646158016443a304c00b105917d600585f48b8f002c36545c58016292217bc00b05ed015600580548b87002ca7b45ad801643ea2d1c00b0b4516ae005949e8b53002c9ae42fb80160bea174c00b05d1169e005941c8ab7002c9614115801604522acc00b25dd0246005809089bf002c31644c980161a22263c16f02e112d611090a9215911f61e594ee88eb389c50b430d82f60b24186446b86ca182222ec64518cd109e31b898e882b195c9c88961107e18ac9f243d787ae08321f5c41b25790b1ea0982c687a30dc44ef433da78e0cf21e6c0a316ad0f162638c4c877b2e448638b6487334c748f1428d9072306a119d07116dd084e41c89f4842341b41218bf6815f02c4a6f806f015d02f6a6f891c815f4ba405780b1052e007405e41d78c96266a0b6c353079902de25280b68237193425a404d8b1a0132032c35900c903de1a98d1c810b0a344914059a3820f1202bc341023501362158ce08077330464340318ae22422006c69b0e85002e018800d288e355c6ad800b241a002c2d385ad285a4d9410683ea806300340058059079600c449792f90c8d00c633e8427001a002c02c94471aae191c4a28c83009a112c97c8d44801b01641e586230c2a16a42d594471aae00c4006910b04261922018c00b0b22356a006c05900160034641803b0062013633e8427001654cc666898d033234c48f28d228077353433e84270016016465584df0cba00c622593af1a89003633e842700162514323400b99c6002c0eb867d001a120c2138bc50a0211ac0258d13008e0134024803b00b200c465d8cff1a7a355c0a88233077a170c3d88716801b002c02f806303ae1bc42ac821080170e640eb805900620f2c671800b02da135c37881670d02355c20a83d1089224bc02b842b264603dca17850100f23334116800d197600fc0a891c919d500362808059272a00346aa8d3d010a1eb423a8c9887a30e641e8847d2a22117223ecce51ab511761cc816d0de21a046ab83eb2736348a1f5c05907963fbc2e243d187321a040eb855b2616355a0b6c39903ae207493c816d00f210ac0eb85a90b4e49e48b88d570ab613220b6c16d1a450e660eb85a90cfa109c2d383990992338c6a6857f1aa90e66a238d5684234cfc235804b0092011c2d48d5719fe34f465e847c83af075c47682110b1a)) (q (ReplayFast.packedGroup 6 0x14c4347962484d71a8c32b86c729721abc13a862d05ce0bbc58a425d83122dfc62393cb27220e84afd425183a60e1c3cc937283270df44b389bb130a0ac44e386c1058645ac13a859f0d1e1e5c50c89b0831305e40988657018e10f436386850c82137c3b4837b04ce00044bb837312de259c15e825d138d05e609880c70d0a195c0c481792ca60dec1af854f06423e9a0c4c657237a1c0c334878482f304c41a88179297258dc1c280eb03120ec43d287a30fa2410c44c917b16dd05e634280c70cae14440bc964901922b4435684a282f3153c1af9109056606247a693851ac504c60638685026254c432b843d0d8e190426f851102f258dcb2982b304d60624919861503ea064c96d93851e8507d61dc896682f3031c34281312a62195c21e86c70c82137c1af854f02f24e4435683a1073e0acc1358189078e3d647a692db06420ba415882f682f31a1406395310262153c1af910902f23f140fa80c909462b420fac2b31eb257ec2b283f082f3031c34286570c821b8c336817b056a000449141318e0642e2063c685026209441a880c70e0621aa063c13104a20acc0fa80c706524e441cf92db02f22dd45c185310f1e3d441f78f76865304c412880c706520e7c96d839307734f2c4c2439394ba29c41c98aac865304c412882b303ea031c19683e706da0ee452e8a8f09a20ca21f3c3e712de13461f7876c87cf26c44b789bf0a620e347af43b98262094415981f5018e00a40e9836d0bc629741c68ed0826307d4342964909ce1ab409891130eb509460fa8685018e094415983e7000200a40e9857b07721e9c3b784d106f63d0cabf964089a32b1c538943f16ad0f9e12883e727220e7c4c243e79376263c36084350f6509461c380c70dda4f220fac0c70cae1b1c8ae94b92c6e1abcb2983850bf2094437681f527910946342915d0bf252e41c286572ca658dc06386c7158e2dfc5388b5716de094436084350c761a8c13a84cb10261d7c5c641f5a7960d4c52e8a8914d20e4c556817b0ab6132c3af40c78cae031c91686ff22ba4df41cf83f108fe57ec360843503ea00a43d941f5898a159421a86c101161ecc88085a514e1031e34282a30cae1c0c098905b018e0624b2983f1259e57ec2b29506831303ac15288ee82630e8406482610c863482063c1890d0a1c0c32b847f20b657ec21a86c107e246e42b285310e221f9c87480c725d21f5c3f993330b0e16141f381c9092e122c30b862b088604c433c81f5097325bc152896683eb195c15a86c70d46188c66241318d0a1a8c32b81f50f6604c4000837b0bf907d635681f482631a14381879d0d8e1ecc0008fb90f5a1bd409843f18a662bca098d419026204bc35594790bc6079c0768aa683131a1435187030f3a195c36396372ca6132c13a847f2bf61d7c21a86c10312335c278849483131a14b1b847f0e06416cafd86c1086a1b1c13a86572ca61a8c265875f0d5e0fc42688189127212e415487b30002197410786230db2305a32ec2ef0cba42c451b8459054a58fa268c6c70d0a09d4b1b86572ca61a8c265875f29721c0c3ce84d103661244278c75900021eca268c6c70d0a09d432b96530d461abc381879d0116134431184f08f6727344b789670daa2892278cd4f203e13c41be820f05611346351863d1882353c05480c70a8a1342194c5311eee3dbc7a6957f06511ec62be8f788eb703241d08d212a122a9a2fed3f5073e230a251c4a3087a0e8406485fd176603f40e181c7285a1d6a388c5310aca46e43f390e90fae1fcc388933286531604194479f8a521e7a01bc35918322bac01b82a515111a161b787b126fa58dc387857b00521a144e747b186de1ec45c78ab123424f2a3d8c36f0f622b1c346897514e11ec6214896f12a22bf23d6c17b0eaa13223cec045009634345f084ea8f3341740bb87fe8f1f15945bf477b8c7e55c220ac10b0c290dbe32b96530ef61e3c196836f00024fd433c866d0cae0e7ca5693912ca61b942c884151072269a3c7c36f0f1e0e7c19082b31a651e3e1b786e68ef70e7c3bd44ab84f605fc29f8d3286df4fd433c866d0cae0e7ca5693912ca61b94387857b00520dbc25584150c9300244d34415a95a164c27a84f9082a20fc32f848c86df195cb29839f295a1c3c2bd80290c924e44294858d12ce2c241b7868d019234944b744ab873e52b438793910b2e12ac25a82b30f1e49b4699478f873e52b43878597095612d415986572ca615ec014896f27ea19e433686e5107234cc6ba89a709f20bd479a8f5b04fa3eda324c9cf073e195cb2986490ef715ec50f4779897e10d43e946ef88961bba3b5c51f00f6132c3bd920689fb1abc43644d1899613f426887550cdd1d9e86992c114e6236a3b1c38713f91d7e16990d325820b2c901409d81920e6c04e9413058e0fdc50a475386f648fa3a7d25302961abc08a47438e1e440a3a0c66d1aa51cce8d08f7c8e0b0bbc26446fb85aa00020f2c15d03c9044608881a924a51b7e00f8c208cd347eca10465f821606ac975447192b625aa237c46f1be63e942388fa088df197c6f6846f1bdd197e2398aa48a17142c73a436386c63732254c0510e062f942cc85950cf24e0c0b184a90266008c1a541f38ca6434c26f90cf03e518160bb887f10e219a486595290c1e18143ce461d84320a94128878e8b93) (q (ReplayFast.packedGroup 6 0xe2e34886930d1e2cb21b1ca8f153248a453b4361800226ea194c32919ee30ea194c569147d064e05490f9242505b60b6826c83130ca41b081890f1e2dd20c4c32906c211240c98363118212c40c4836f8d5a48aa0c4cb75171a14c40c483e916c90d8e06389fc86c358dc4fe432983260ca41afc32d147d0ca6b1b8a3e83270ca4224835f06c2064c3818b7706be1c0c19489870af6140401a89fe86530d7c38183290d0a27f2194c57b06c211240c983630d1a0ca44be912b13010ca62bd83630d1a00d419489f886c725fc01a89f686c30d7c37287a886bf4df44fe4353a01a3a442849014867317745c34329a25627ca0c9d637099615043578b6703250c3634693f1244d0ba6028930085cb17b4b40899e81ef242c4878b2f182603dc5b741fd8af62e2c62685651871077e31086f7211905b600088cc81ef1a3c1c58353057e05b407b916f03be2c0417281590f4220a40fe83b108a203942f2872485cf57ec9b542e5857e0e2c1a98acd09b50b1e2a089a681870fec06140918c4218640788090856f05ec3ef401380261eb204ec01301390ad600982c6851f004c186428b8026115a128c0131019093e0098d80831b004c0c641f3802655a20dfc0131909015e0098056837b004c45441a380260f220cec0131229050e00988d2826b004c30440c58026050a056c0130f2501e6009875c80c7004c256406180261d6202fc0130ea901760098484809b004c3a3404b80261cfa024c0130e6d011e0098730808b004c39040278026009a00cc01300f1005e7e88d431ddd005626984788027018c02f8879009a02b402e804700261c0c2ab866505ce074c6a84013808a012c026848d002a004c00b801916d602b443c804905ce067444a4049808e01842b58048808f011c030c0ad123d011e02e80450096013424680ad10f2011c09a8885120a0004030857b086603141bd82e506da226a030c0450096013424680ad0652068c43c80ad05ce0114025804d091a01820d1c0ad1789067643c800100ba0114025804d091a02b400b857b08660deca4b853a826b252485d884d21864cc449540c580ba02b402f806300a21552030c66503a60ce202ec0450096013424680ad123e23fc3f1805d0af615ac3858049808a012c026848d11fe011c1b18895015a01245e1824f127e3cfc18a82191f9e0e8445b405d808a012c026848d10f22254056805f00ba0124030843306ee0bdc062832728160adc25588b6815b02b4026804b008a34340bc8884815b02b414581350b2207cc241804700960134022850100ba004c055828e826b01140568047037e07cc241805f00ba01840318327117221e40008045008e1ff42da40ad8cca00540098045008e02b40c5835e815b02b43328045008e305444a40ad8e1a013402580150026005c02281a30fc623fa026c05f00ba01340f380ad2b1a2252026c19d026a0ad4026819d0b1e0a2a0cec895026a02b443c805f00ba09440ce81e700be0174022804700c2018c45c81bc833b21e4056813504a200040ce825d8e1a493a128c0010af6538401a419d826a21e41288001033a15ec38186cb0069094609a80ad002a004c0c28251033a1c0c9df8a2d110e013c440419d80ba018c3ce84b6826b225409a80ad0096011cac6858f0b26147c12e891e826b017c02e806100c604d444a88b9015a502a09ac05d00c612dc09a836f112904d602e80ad00920114030870b05720a5c7be8cef116d02b602e804b00c2018c1c2836102de02b425b84eb087a04d43a8879d056e06743858f7d0262468482d87f92bf5067602e8061015a018c25b8361026a017c43c88b911a21e747a08000826b46241b040ad86c246242bd839306c221e402f805d00c2018c000817b11720ba419d80ad096653c41bb81f3056a120c0ce40ad802621e402e804b008a2fd405688d1000205ec2bd805f002a1b8c60b837703e604d21c9c36100be0174aef436190f2017c02e804b008e0d841c9857b0b1e164c28f85c903b90e4e3328361808a011c1afc1bf1129093e48f824f11fd0ce602580471dee39bc77f836122a90ca643c852305cd0bde1cf843285d3017c02e801500260114023806100c6061460a88b885cf016c51f42d39a0a161215ac58d05150a468058b5b1fe9094602e806311a21904259404d8b32017402882510db6234402640c5873a0312128c05f00c60942135c6330ef1097602580471ac9031606288bd0b5909466038554849f0fa449f41f38a820a2a0f6c5672139064e9c1926309ee147435380a883133fb46068ff882f30ce45ff41158e0648b2061c179258210bc86982410d62194cb018189066e058403c8115091a552c06184dc822b062419b81612582547435886532c0610bc869824100f2129c3e192bf275633643538443088a132408a87ad004e0b3c1694189a582132ca8e84cb09a619c496090d30d62194cb01818909164a5c1e086170e4607b42df95d8831319fc33892c121a6194caec8777087a18fc24a84df052207ca0bcd2c1085e434c12086b10ca6580cb4991bd0a924afc469876100f2122c24683c10c2e030c26e93590ce216fa098c2b31f3a3df2063c685026205e40c480c7087a190432b85110d8e137c919846907b6064c1be826b00520f2c64f849706a2093c1288a991886097431a85b284a3074c1288b75170e) (ReplayFast.packedGroup 6 0x736349933a834b1c0c51f41298d3604a2014c02905ed05961c7836a82a715a430241518d8e1d3a09ec433065902463148090826b1b24143411da582434c12083fb0186194c24a829304461ac4820806d291103fe320828a81df15d40d240cd808a04d2056c2771f2901de1ed90f10c7e503c0314041877e1b7a01ec0770a8602b2002d3a5000a00f4020800101de033463440ef8082001401e80ed0ba206cc0778eb681f315043b540ef9cce058c18a8eaf04de3a7a020c00524fe00f40028c690082033617a8eae808300f4002804100360332020c03d000a0104066d1db1d5d0106002803d0c1a3b0c0668ec7007a001498084ef1d7603fc3068e671d2a054401f8d7b005603bc07c857b0b023afc02093231d7a140420481cc81f33aec6bd802b147e15042c68ebf08c6104422586ef140a15c450140ef800a00f498081671d2a08b43e18ebf0b0228fc2a5801926365652066cec31cce3a54760857f0a1228fc2cb80cd0a3e28ca01ec005007a31a48fc803d2b29035e0b38b9e807b00f400280ed02c64a6203fc8eb147500f601e80d7000a01fc01e942305ea03e40778d32807b01fc07c8005007a08fc993403d81f201fc18f9595000a03b40b18ff103ba079c000857b02f60bbc01e811d0cea19fc290411d82c603b40ee8ff10a3e065426486b1023a0324244848714b2137c36c8ca4823b058c0ca84c90d62147c125939d00460084abc83fe80ff01fc0028c6901da03e411f816520ee521c00082f9264103e618f8005043a05ec15780ed02c611e494285d101f200fc082848305d60be49c290770b8615ec2c88035023a140428f8153027a4eec3a587451ae24cd426b939d2afa4c84687931d00460f8411684d51176544c4468db6890701fc23cc005055e087417a80d7040308047c842af800a0874a518c68843b08741578004863f001465b8dbf03323f2c15782f51f610abe0b180ed0a05065633c84cb05f504766dc81991f8503e66bb81991d010016002820f01da035c07c8485036634e418a8b1502d209bc6c781951c6100f6000803d250a00d207cce13032a35da01ec001006a1294a7080290881001670b8d7b023a02641078195000a03b401e8d3901f2399c18a8b151d3e05a4137d31d0e3903e608e8099000a083c06bc0ed035e436201ec20f03661212002c11d0132083c0ca8cb9000a09bc23c8e67055e52cc01e83f9275203e201ec195023a0264107826f000a11e47338483032a047404c820f04de001423c8e6702d2068401e831f1d3632e406b88210e964b749dd8ec488f306c423c4483832a120a157c195023a026413787390e92208428082af09060fe2157c11d0132083c9879077270a3fc411a426f823a026458a42358af6172207ccca31d85001608e809919722c5404c811d1a72068401e820f032a05a407c81dd00020b541798e9b000a343c753400581ae0a0400240f98132083c06b80f92636117c16a82f305023a6c002c23504de00141574485841e03b483b8b1489071424761417d800205f41be4481a636077223cd31500de41da22bc0452c19111e22b8075088d115e1ed863f235a1a9ca078457085a129c00c445787b618fcb2293a5235a111c211848c888f0f6c353877a87af1abc8774025804a0f5a222d361112105360da814c8573268415c444389961484293854307fd10ceb1b8aff08662e0cb1b8aa120b64f2a219d63720b60e34b1b839f2b490fa6a248a3e87bf0dec83d8284879705bc14243798aca265a1b9c39b12a50d260ae9166856b0d2415a435d8002294a14ac2950d3a0d744d4899112d607fc08488070f0e0d9c99d435d80020a545058a2b0002419c4f0433781864faa14ac97b000227c2094c4bf079e13940ab84e080af014445984d7050a1a8c36295b1025255b419b95310c820de44e9814b052a015c2ac835d02520f2a14ac4d7050a22ccad88129066e1a8c4e98bcf052a0f2a19bc4d7050a55b445986a300a21b141f4859b02c604cc33d86790e8207740118021201e01bc1a583df04160d4436c87032162558419b85cb088e137c131837314a50fa697984d7050a22ccad88b1512a50cde45984a909ae0a1409480510d461b142cd816302661d040ee8023004201c403780fb01da082c1ef848d090242c2094c6a300a2132c63292070252508c5e781330ed6077428f833700420a5403780fb01da02a46208a9e879719dc7d64373839234d44f342d1838e070407680ce850f133c16884c8850b06e41f3828511660002142c285073e2742142c285050e4a144b7832112ee55044b3428586f600044dd89d1073e293c1bd800112ce25dc34983730c2618f4b2989c7050a26c21b9c37b000225dc35180c7133610dc4b38351277e26fcaf989cd1006271c52d83730b160f2c4c787bb0daa126422643e7916600044b38977071e59cc68d896e83730e4c45983e707260dec513959715d60e44602816f03721c545fd41b9934e0dec26c959715d60e449ac82b315120a941b68f211eae08640dc8c191ada434c2ba8bc687cf0f9c87487f3144e0e4c1bd817b180a30741e0839f018e303c942908d178e269cb1e8567259e41821f3ca2707260dec6028c1d07820e7c0638c0f250a15845e343938726269a1e4c9a9000228aa1e3cc9706da57b21e0c703249e0e7c34443b9887a17d21c9c001144d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c63e8c7926e20cba003d3a5174a135c2a5854d003208b4003832f0ba628c414c4007a942035c7d18ee31b4a3e5c7cf80e7167e101a001c025254e54dc32c826304d2060c38184092722060434282c90d8e16348f08003061250644e580bf000e1d04229881e800f09a4204820326a1000e2c690eb2a6e196413184090d8e15ec987931d24120bd41cc84b3265a100c0038b35089201e422980df006651340088f0312c6000c6de403381be324c003819b191e26d464a8fb923263184284840d04724dbc533402584d2060c3818409059205ec1598025038a00ccb2981010b8e58f40a081df02b6011c029832f145e07da029c2f31a6500ce2048025038a09a40c18703272206043428ba50b2e4784029885b05660524a0c807500e6057c39785f704e201e44b784b9289a00ca029c409004a0714134818105921c0c0a4941902be0cbc185402584d2060c381840927221a14164817b0d06033c2cb807100de01b41548053211a504c15a86f90c3258f4012855480a71c0c34282690d06165c0da8183019e10249d2939105aa1b1c98783f30a021abc029827104bd0fce159948d1e9e0fc47d68e770a1e3e7a134c2c908121c0c96b834f250a0acc3108269083e1a1492a82d1038650649d28441041e4c3c1f9441f88124a1416492d70566254cb0095a0883b0b2451a4411856658047a74409873e0e7438183fb93ce2944346867c87e712e47a742e9ab2a254a137c2e90b2a16640b1826f06610fae20f935687cb05ec38243d5939205bc1cf83850002565c0bd91a7056604c47be95fb20b611fc2b4841c87a307840008383a9c206b44594379a3ea50f2178ceb32aa636a2070cd37137d01f60bb88c0805708e401580e107d601f2106d06504190a5e2b48cc884ff15ac1bc41999d6e36c40cc8fb6849b0c1412686f884fb0ea477442498b2609220cfc19f1e0d092697c8a34847f083437c423b9b16377c13e8de6804b009494a41a38c5609a413381a2846f08fc11d8304840b092443a4169a9c20dec478862f02f653c44c78953070a565c4b78a5712de19344e389671376167c11b414f84fe0c820a3c1690642498468782c9299e08fc0a3413982d2072419092611a1e0b24a67823f02720d4469a896f028f555c1cd93a1052d04e693094cf06421b9408781c92b2e25bc375896710aa0a94b25410f871e2742017c38f0e0100b60168e61005600bc0a38da6805f043c0a38139005e3c6c0bd80f52a020bfc178923329be3f2c1a691a71425051e017810f05f23c6a09cc10f005e3c6c09c82ff28e2264a09cc02b1b4d043e4df8001147d03be08780ef000204e41be91632a6221ba09cc001021e03bc32083b913ce59bc4ee40ef800227bc1b480ef0002285a087c0010dca1c1c1c183d4821b0f444a941018996171a02bc05703c1030600089768173053c37d893680430fcc1f28fad07ca04e47c880011f520f94ab681e1299e01740ee80ed01f603042c881390042138c08081110a0239dc7238fa31b4a3d3c410874b0e7637c423982810171040600081471c8e3e8c6f88da51f4e39dc23994b302021424828806880430004010810f091a2c54099810d0046100432984910c560d3ca3e8f90821f000433b4021962a508c099810f0042593c0d0c227040104e600080c12ada533c02e83e503422c5400080c1027207841d280570e0d068600084e32486391c6d281a11f11030600081dd01da0f947d483f3040a00040f094cf0af606940008df11e9e03046b082611f220a044f340c181823e22102c00103c20fcc2bd859103ba03ecab694cf00ba0f9458a813909ae508c7d68eaf1cee3e8c1028fa687e73ec41f2c00109010f76037872c87ab254c0608fca878713dc266943a877f0efc5ee856517a50efe2b5856718450e4e0278b16852b0a545dc436bab7e0f7421285948697158c01a431f8386254a18dd1ad07b618fc8788469085a4e3218ad0d104ed0a4ea0b829285ef031c4a942eb87f6030c28f42af9d1e2e9480542a785661cca149c5d92a061752143c293196e0a4c045828685130a2415942938c821b84045833b052654048d1931b01010a4e04583c2826f022c1c940998892022c04c81c9052602640e496610132072409b8cb684df1a8c04586c50cde09bc2128740826f022c83d806d00e641e42248099039204dc000925707a904de0459497026e15e463441378116554c09b8c868527554c143c13703d1026614380991e0a0a4c045800103c20c6c045949700ae0df2149cf05050e022c00080a108920a4c8fd956d07ca2aa48e583928527022c271800123f60a2e0f0956d00a235fa143c44919f23c12137c08b026604e401184cf0695022ea30837b050e27f40bd86db28c20dec1438a7104fe24a45ab80a104de15ec309803521fe2e448088dbf0116096a143c0a3050e09fca30837b0516061c1f9428b84fe09bc2bd817b0db6184ca30837b006a43fc69f428784fe09bc2bd817b0db6184ca30837b050e28ec01a90ff18990a1e372946106f60f1213fc27704de51841bd8d3b09ce254a139c13d147d09bea30837b04de2dec69f8273078909be0bd86db0c2624a487f835f04de50b49308fb084ef0acc25c8f7c84df351c63a8c5e800b00140d581e084973cec7b1827f1bf5063e0c7848e844704ec285421d854e305a0cac6710329) (ReplayFast.packedGroup 6 0x42c2068c38f105240849e090d504b62e344fe80c5006902ee348838f11c2237435c85370a721c9c5bf8739097e20647c88b65074602ec6f840cb8d220e3c384808f0f4a1e8412d87d120421adcaf390d50bb630d205fc96f0002279a04ac02102d6135c19880012ada47ec53783e1003e42fca5f85b08127135c884809103a600040f085351dfa47a47714091956a2122047c7eb208d02364fe804f144d01e675381af1ef237947be85930b223dc47ba80dd08e601ac39e87cb0af6105c24f40738e0e000c387407195e231aa033c969113d018608893690b31015636886d30cc2198c3008067066900de24683f702f614640a085a70a3606a4009805d00c21244310919080470fc47be401b80060f4a008c27900071b94381800300120044011801a80570d64346882e804715ec0118025139e0b0c1c38357006a58dc1eb8b1102761e348bd40258af60d6434682c3070e200440d92af0f161e8c415831907660ec435b80e50472106c1a140238ec60b0c528868d10024abc3c58319146604ec1eb401b8022000c3818b8f14e21a344ba8811158e21040c487d116ae1adc2ed91ad06720dbc5c640118dca000c381801104260044372800900061c0c2bd8681070e0b0c34683591002206c957878b0f4620ac493831d07620ecc35b823901ca106c485872880231b94004800316de0044b1b87030dca0024378828c80230044372800900061c0c5b7803705190046372800900062dbc381800327220e8409f842901d5001e11d824a8007000c0088007299e498401540078022000c012817b02a210242c885930e06533c98c801b24c20984aa680070cbe0cba00dc53f272242fcab694cf0046498400d40258022000c204802524a6052c08881130d5e014e4c1834e804b000c190801108120092015d0f7082100969c894cf27de0682011d39129722a9a00dc3ff0a3e01e42378a0e8023000c00d8023035206ac01280010b22164c19080710e061a141eb84f7241e0042012c4090006008c0d5801b03b60b2415c802b030606a420e8341004900ae32c90aa804b076c49882b90e061a149c885910b260094015851f002249b40bf402b8f8a05fa012c1db0572076438186850b22164c012802b263a2b7402984030d5e03a2029c59302f100ae342830900562e5428f801080573ebc73b8df11f4e36940158f4e804b009418482070bde11647d7402585e649b40fb40238036000c0ed81d90e061a1420493910b22293c87b822b004a071c02982c9250a0ae46528621246649540a4817f004625bc20288e319aa0fe422f850707e1014e001801b08121644381800118a643b40384025800643dc0ed87030d0a10249c88591035e033c00f808f12c20d3c3798687059214841908001080a01e44d8401b8006076438186850812009487b8053038e0b4400f801b011e06f409982ef069d014ea0c94230d5e0a3a012c0030e061a1420493910b22164c0b781a90356138ca9994db02f60b241eb82bb0022528417c8025211a0ad434f824d0e364e642de80331ef605fc22c4033a3420fc4afd855108fd004603c846f17a5000e204800300660154008942303890046001801100a60154204939128463c64a2e907b217e0f5c03a840100f228ca02ac0030e061b9c02984090022000c02a800112de0e347c840718dca192202ac1f112a5014e01980110812014c81c831e80a7102400187030d8e014c62986730cf6186c3378055292a165c0368be711f9014e019840903860044174403380a6004400184090dca00cc038947b2b2a01cc2cb808d0a822532046d39113ce28ec52689ef14661a4c36084c51b5901ce04880d10cae2582038c4090066000c38186c70dca00040e080712832314c339867b0d0e191c0b084f90c9101c60298003000200cc20493910d5e594c310834f0d0e01c42cb80950a3901c637280708067102402980030dca023401994b929f2034c2cb800100e30024163403380221c0c029835b08124e4400180330d0a0fca019c08d019651ec036803280a754dc87b814d0812098c32c939100a64a9c87b808d2a6e004400187032b0a01c42cb83eb01e201cc5fd8079844639d473c85071ce501ce36393830e82042c229881f0d0a0612038d0eb06a24a9c20493912a6e1c0c2948f1900e20e5403c8693205620ac38c8073186e4734547407380e6293400089cc80f32d3c34686b910561c648189185163a0f6c5a440738b4240ac41587190f0207340fc80730d82131429e407398961a4ca7586cf0c5e16ec62140718a521c0c3728c19165e2fec14685a10d7a14f42628c0480a7014c81391bb0bed014e217842d0b2d00ce4a9907b04e100666a58edd07560eb47a140118642000e204826900064e4400880190066009200cd6010566254c00c8c8b05ea323a00cd30f2345004600184092722004413482c9060a0c241a0810b25d624049e3801900a6196490b82a080a73d3c5e6960080674e1c98791f304c6196414c93c707ba089a012c2630cb24e1c14e40198566254cb008c8f29423d3a008c40904d2000c00380110682024c9a5810b031a4c3c8d18c1712a5004684682f30821001e20482630cb2564c1038209272219645fb82270485000e2049391004a098c32c8211004a43aca9b865904c61c0c204939104d21a1416480030b2e2e9460689cb017e)) (q (ReplayFast.packedGroup 6 0xb6cab38f1710560f8c7cc86b881370034059801100023f2c1b6836913a9026602880ae801b02cc1be8351003602cc028838b00ae1b040dc84bf001a02644bb895d131607fc2cf93d68133003405980011411003600880990036271c059805112ee015c0dc843506a202a42bd8633079e00343f487e70e6a1ef43d782e3207e40bc22692d50252218420c85e701c627b48ad400d816601444bb8057037202a42bd896712a64604ace83cf0c6610d425f81ff021217cc0068805013e026c3df87d5089a139420b811f093e11d40be40a981662dc4028c0a9002201442ca40a9816602a43518b71016602a435180bb018225dc02b81b9097e1a2c360801b002235647658fb10272500478d82d90e5620a43ca902a818302a435180bb037202cc008965f00ae004404c80b3000203bc4f540bb8166004400d80a90d461b0cb1680c101763f9a060c0c1052a2d5c3058b1c817703041e78b711692182c5c340a9802202cc137801b016602a41c580112262125c02b80bb0a52163c06581b92a2213fc4c7826b138d032e05980110505030607b83c88177006c0089131015258b40088a6f015f004409b40a9802244c400d8051012a0f0c27c4095802202cc13740578022022c05780bb0036015c04a8c0480af0044028941500ae167204ac9bb015200447e5837d09ae025406040a9815229941b4895e81530db41b3897680af0044a4b837d0152015a060c0110182254a057c9bb003602ec05780bf8022022c1378051282a0a2c2cc40af802202bc045826f180a02fc04ac095050d02fe0459511012a5982057c011011602ec30380bf015e030604c8a04815f02bc4de40bf80221b0a05dc0b306c102be05789728167004404540af980a182c4c0401ba3f6004600180111a7e00441ec801b06f600040018a528153138c145401b80220f64001835d00220f64001801b156654c41e38bbe802302bc8b180a91552004453880b311b22974375884f017629a40bd88f1116653c430988972c7e03441b140bb815202bc00880b314ba1bac42787d1072223648b18aa90d1e0744228963f0a5245341c886bf025a4b2425d813b0a0a593c54740b3a2c62aa42cf86bf071e4c3455680b314d20af405d85db08a211dc41490210f124f0485a831916fa192c286821514fe434c54740bb871e4c3455680bb109e4f0485a864b153229fc2b992c1151d02ee15e838f261a2ab434786bf229a1f44096831916fa1ae42829670816729c4acb89dc815f02bc05486d911e2004453840af815e00040548966815f2774054c003015e02a41a886d70db20dec05980bb12a627bc1c782bd0b16213c9e090b521aa293418086030c9628ec50b8ae12d26289a05dc0bb13de291c1c786bf0b3e1f3c401814509761dfc3c390210f1220d49e092c920560c0409d8a4d0a52593a059c001018259cc4b780b30f06162c0a289c681670e3c3d2884f0e1242d415190ad03ad02a6057800322c602a40bd88f1116653c430980bf0196034406983832b2e0acc64b80df02d2322c15280b281bf325c34794e1070a23c431782c922c6411c6cb822f10a24c740fc82f90e6a0c1c2db821d1afe15da069d4e111660e140b78301208e21348618a091466229451d40d185fa1ac40e584d88197458c52391630706565c1598b07192e03444e340bf815e02a4a70838522c6034c62e80cb0c8a198c30e80bf160d034e05780a929c20e140bd94f1261a29341c1959705662c344e68c9701a30a9464540cb815e02a4a70838522c631743e490d510a21dd432d8459017f565c52340a9a2c60c841c780bb0152032c5a4930d169502ee3478693169102a62bd80a9017659cc05f40bb9572232cafe88c70dd6193408d966f10a2213c42a833d042e1dd43e8871f17121adc1db80d908361b72054d16301760c8405782630caa02a4336867303960d1c1cd89ef06ce3c3c0ff8a468177167c6978367169102a605794f10642000c05d8e29037202a4294833d280a192c18080c3142d02a605480cb163902a68b180a90d620c04823940510a214b439a8b39021230ba054c6e30c32184c8b180a913ca347a05dc0af29e2000c02886e30c32184c8b186bf017602a447e84f5240e0d1c80784bb073605bc1809047109e213423290c3163a56445a040a98152064c10f85d8817719ec3588741068e02a41cd8301208e213c8a687d10d6e176c2eb821516fa27ba057c011017602bc1908b1901970d9c7c440af817600441c780af261a2e3431a868f0b5e167c001817b29e20f344fe80cb04b62dfc2b9843516ea0c8c0628ac681970f340bd838f208e501442785290fa21adc2ed8b7f086a253c1918233158e032c358965d240e087c0c940cb8af600d469d40bb80220e3c057930d171a1a3c001857b0d8a0d4436b86d9104e2b1c69d80d10d6e1ae42ed8529064a19542bd803525821ac4b2e93dd04b6188c10f83f504a2165c22a8cc4815f00441c78b870c7a1a848b18351104e2b1c0578b190b16213c9e090d504b62e345bf857316ea03144fe40af80222e1c8b18351104e2b1c1c780030af61b1469d80bb0466014425e83cd0142032c17782ff05ea42c405783a5006a4ffc15480b11b4902be0578d9e8197000c2bd8c65006a0c9205dc57b00222e1c8b18351104e2b1c0018d3b01a21a4406582ad05561adc05d85db05e6) (q (ReplayFast.packedGroup 6 0x14600a8357001a05dc027805b20b6014412a8c591a2e0ccc2ef912317c62154062967c80a30034550404f90be0052025c00d07d2005403f8e94809300540008050807f1b1405880ab0c8216aa013c6c50829006e00680a30095005e00a939700020034aa991e1010e468c08b95e3185a353c037811926e220749dc8524802b00544d3803f002e006c4e84017802e26c41588274803700fc372800d00331c340454015802e26c44a9801b004e25dc348800d2d0226fc4dd80190c82135c00a92b10cd6031c69685692809005600d802712ee006426b80af018e0054335401b9376003426089be802b1abc0bd86410d8a0dec164831503be168c02496530029006600d802700325452017c70d0261008e15980228037026400d803f014a00bc048809f017e013c5c640bf801a5a042fc96330ff64b948ae863d17d1027e00b89b0805f026400d803f005e135c04f8d2c814b026400d803f005e027c69385f9245900be3728837005e027e16a801881330244013800d09ae2e641c9808b0bf21ad44c84091804e0062021c00d0149006626b800d012225da00bc099002e0e14021801912a602fc006827704f626fc7d98313270a370407d8b1f01da400c70588c519e9006600c8099801a26fc28088cd05ee09fa00cc0990032574400b4019804e25dc00b801906f60e1c4c24019801a010c00b83850a02027c9c083ef0031027e006802712ee14044df8017008614c404c890d013e07240f094790492489406387f708061f4406083a911323eec7df84a12a620382060c00d013e51e42018f6b1ede0384b1395310941027eab583ad04f9026604c80168087005c0218099870a583c017802715c625da021c501001a17c4a848557270e0bdc00685f1212626fc5a18098807f009c4bb4017937600fc00689bf0a02010c04f9381053e005c21582f7096d027e006803f137e14c47ea4043815e00fc00689bf0aca3f6a01fc967013e26ec262800d137e21c486591b90ada411c439895310aa1c7c42690430fb200fc372898f0c82268c1a88513008614ac954924520c6154c8c0881705a60754082860f087210ec060840b06560e6c4789139276e25bc4bb81fb042e0b040f54043801a027c37289bf137621c486591b9131e19044d183510ada411c4a9884d2086010c060833b07cd030630791191309010e04f86e5001a26fc4dd8871219646e44c7864113460d444a9856d208e2134821940702de0a144c28255223100fe021803f0a29027e04f89bd12be032c4b782a512a60e7c9e58980813f00344df8565013e03044b5896f054a43d2060c0c1013e05bc013897701a21d4c47440d1873649ba04fc09f019612e40fa40cb8742254a04fc00d137e15941cf839d03c20fa4159809e8183131400689bf0aca15743f69123019603044b5924b1311030600689bf0aca03441d080c081a300340f0818707d23a5a065c37312de00344df856504f6030625c90f4817f3f6c78383ad1ef902ee00683d081671ec47ba40a991820d5455088e714ed02963868f7c8143003405081d314f902761c3838d158d023e0a083852656015c0888fb106420bd4a308fcb250a130a02bc385195e3112013c057004e031c16a80011336009c0068057027a023c1cf82d500020c8405480a5205a15ac41590c3013a015c16a83608153003409e96370152159c4dd40a992de0e347c940a580ae0b5400089b0813b10dcb1483cb280d023e04782d500ae00044c2408f85aa015c000800d011e26fa04ad04b28120a4a047c04f057e009c16a805700020254816882b1052410c3c4882312de0e841908387011e45a409d82150401025615f802705aa015c0008693136258dc4b7838909e6208c05c878c811f0e1c18c404b814a2d82013c2d500ae000400689bf01521a4c013845110524084375896f0096025420788cd0f92023a04ac0a9004e11440928828809700bc14b9046804f09e42ed82d500ae000400689bf0152009c322864d0c9625bc025809503ae023e062809d215a26e41a882a3071e15a40474095971a4b044ce404b85aa015c000800d137e02a4349816d136214c4a02402785aa015c000800d137e02a434983b52d02009c29882e502da500c4d586e9050a0af4427816f01aa1e0c31280b9174e250c16f4027801a0b5402b800101520ed4b40898500ae02a41da85290d8a0a140dc81830d46132c04a802709920b3c0254027812a015c14281810306140416a80a9076a14a4349867b01660fdc0138267057a42bc06a884f01721e0c8a682e116d22df2059c3210a3e06dc4b640958372132c3518057050a060416a8001001a0c844df80a9081e1ba442787d1205614a4b2b88e521ba0f7c271809500da12dc7d140af801a1c32054c2d500ae00044e8409f89723b6204dc53107e102667d180959a923b8a02bc2d500a30c8400683e903c23b8a00dc00d137d00463868fca801b0034008808b003647ec08a85ef289a0c847d7401b8022022c008801b06fa02147e5401b8022003488182b300a2006c006801107820004881960080a300447be401b801a00442bd9497235613f41a580be801b02cc02b80a9001a0264077897700221904305898504ee0ee44f6899a801b0264059809b001a025402880570036004405d8fcb12ee0e2c04f80ae817702cc19040af829e392204fcd2905ae) (ReplayFast.packedGroup 6 0x1fe00286a480fb0014608407b800a290203cc005234101ce002870e80df0014385406b800a315a033c005139d017e0028c3680bb00145f74051800a2c42027c00518d5012e0028b8e809300146254047800a319a021c005156100fe0028c1a807700141bf400d9fb20034010c38f011d003680881af1c1214042bd800d007e165406e847300d6150428b87390e7a3fcc3d587cb081652dc041849b07763f9c224836a801b3f64087800d0b1e164c0d781db173a05bc0ec857b0042172416a817b24c640247048e610b62040c0ab803b088a01e453780db050204ac9af9484801b164c0b7819703b62e740878cb10dfa19ec51a800c807f005c800403b800a46940448ca4807300144b44037807200dc001922d22ba1abcab6803b2cca01b48f59252807755b45ce96648073001401b80030d5e1b1c0d8839f03b20f5c03d931105f600341c08a34806f15040b580311f52006a018c003073e004a013c00514a1007e17580c321a64b040a085970482050a00dca2700063df400d8a33000646dcb00401b80063df451d8003245a29342968031142e52b4046839d2c0100662a08597092e11f49034017800a01ca00ac6a70129004e0028066801b0014000897706fe3f2c2498c72800f001438582a6800b012400288b3000a00540068007012606e2003c01f00360124002801506f600341ea83a7000a01241bd8015001a007c1ea801b002609b400d8049000a00541bd8017192e001c006870d1f96067c6e04013800a01241bd8015001a007c1ea939f068a006c16486c50ab6004c1cb89a3003208fc309889d040a08dc14d401f80360124002800d04b9006e024800500361864478401b800a01241bd801521d60acc00b8c97000e42341cf960119150066024800506f616d412982450419005e02482b70009004e0068cd0800f001405d8014800b012400686c5002e0784a3c8027003200140d681b3013e1abc04886f70076006c00386412732118c2338097087e004c02f84cb016a56640234007802e027c00681e12afe031c1398027000e17847d1401b802e003404f800503c255fc00c96370d5e50b402486c52926116c9ac82cb02c606541f286f8800f005c04f800d002a00140f0957f018e06b40138fa300fa3aba002c005006e0064006801703c2031cb1b932b009e007c07e82d0800b00140068017285a48bc0214005806e00640138015001a005ca16922f03c200140638d2105d6416c7ce95fb0ad2006c0e39397044a001c563803902a5006e00b8039007d001600d8017002a0034002401b8032012c028932b00350146006801703c200dc0e380fd009d012e006801703c200dc0e380fd0096013e01b8019001a005ca3c870d0d5e4e44b3284432c85012e00680172afe3eca01bc049006e022a00dc01b1a7d00de0068019002e07843869637013a003400a801703c200643869637285a4e4411486af04e651e40ae805d004e1b140f28049006e06a4025819507ca0662025c015001a50b49178d411b2a24f402895fa807f003400a81e1274a03b40d594751a8100ee079803e803300640068015002e51e49bc942d245e078401d870d0096013c32c83a104c24e44ae693a50356079c0b188e2809f003400b81e1065a50b4917804f016611ec1f8404f801a005c0f0832d004e50b49178ff901363dca025c00d002e07841df832c80770064006801703c20cb4abf83bf1f650066006801703c200640244027801a005ca3c81e10092334c00cc0c70031005e024800d00320034139803b00964e5c0c3804902f61b1404580170db201bc027807f18e2009a03fc0c7009205ec00a800d0d8a32fc7dc83bf0d5e58dc2d482b303e60c0c4d7404f80de012c00a8187001a09cc01d8017018e3814027930f04e101be01d804b002a061c0068273002e031c6a7936d225a013c193827080a3159c56e404f830e031c006912d0962012404586d902f61b141778027134a1bcc209403b802a012c0c3800d00a201bc13980c7009e0acc2f89509168658dc2ab803b191a160c08580ff001a02a2027c01500960144645804902f653c400a804b030e01bc063800d04e601440b7804f01320efc050865900fe062c0858fb8814300342588015060657ec23f83f105e23be435d80a08133003406384b1002a58dc1818c8c8123022c024407f874223ea037c00d0e1a013c7e5405181fa0124616808723464c3c0df404b80960acc028806f0cb201fc07a803e80ff0144634801480df01240bd8015001a1c348d394df194d0146025805100920054006827322121c34a0a94df013202f2028c04b00a200341598049002a1b14045820f0db21c3432c85c480a3012c04f800d0566012417a82ef2a1217c4037860d01161b64028885704ea155a028d509001a1b146a791132b12509421e823d05120802027d2db0029012e0258f7d00a2013c0524051802a012c0e98ed6809f003409e80428097005402593a5001a01445388b83054a013c03f8ac680a30124045801500964e940288091009e57ec03fc0a300fd01460068c3b014a04f402840a5801a069438640a3813e0e840e1409f801a0064024404b802a0124025891d194e026617a819080970264538800d009602641528ac70e1a0054037820e81330054107804b001a02bc09e809100de57ea048c863002901beb1b83a11901)))) (q (q (ReplayFast.packedGroup 6 0xe5400a400ba38610f4009904b235a091c22386530015007600e91ad2096091c01185f70ca6470c21e80130017001c00586c90d8e4c14010401d801e004c82591ad048e0f6c353844909ae5024a81801d00b6008c2fb85c1004e01bc7fa8fe902aa50644ca8290804f1ab432880148047412c8d6824700260cfa00ed04b235a091c009800f067e412c8d6824707b617dc00e874102ce20c200ed04b235a091c105801d07b6005402c89a5095e02aa00fd5ff000d004e04486c9001e46b431f80130bd6007c2e790850b9a168c02684de803f0f6c353801f026a04bc1ca401f800e18fc82583db235a176c00782070026007c1648045034606741a6808708d1007e3648351002e007c02281a309be194432a813105ce3454011401f8f3e4cba009d04b040e46b412383db0d4e17dc5ac844700ea4cbc02280770635003e82591ad048e0f6c31f86a70026003c164820705fa111c2fb8b591226240c216932f0346067417f8457010e0d32007c0130996412c8d6824707b61a9c00f84fb2846003c35885f70846147a007c3db09961a9c00f84fb28461b248d691d7026a13240078075059e1dec2e680cc803f1b24265904b235a091c3538b590d624844264401380264714042801f004300ec008401fa35a412c35383db238a481c0418b588027004c265904b235a091c2fb82a90079004e009904b238a132c35882ed0072020c0084013a38a1b1c0378012800f0084035801f0092019c01f804f00de11840258027071e001c1cd8fda807f00fc04c80ac807f019c010806b0092010c0258027018e58dc02e80510d66491a010c017004e00fc0278071003e0e3c7ed839b004100fe02186af006e024cb2d8026803f0124021801f00ba15d42b3804f004e01ac01b8033073e024a00fc04300be013c03e8027002e0e3c047801f05d6011c04693e910aa1c7c01f859923da07241db84b500f100fe02185290a820cf4348803e803f04ec05b801f0b32023429480d50cc60cf205bc1b11556051c010405f818e009a021c05f0112009c05b804f00ce0e7c019806b018e0174024933100861fb438f85470132014205bc6e5016e001c0448027073602dc02f80490ae61b9403790de816f1b94013857b0116019a04dc003013501ee002839f00f502d68868645109a485403081a681670ca452940b1abfe4a92057d5ff1f9502b600b802081531bacaff868d27d20e3c35b86b927821c2404e8375083608e428480e504350196aff856900c201944268bde814f57fc0308cfa814b254c04bc0a522120e3c34695ff160655141d986b9039214a404b40a58dca15ec0e980a500de3c146029643155d0296372857b0ad2028e03790108063005c69f80a3026200c40a387950619028e00b8fb0806327745598031006502863f6884710f900de01980030a8200da04fc01722b90276aff89c4813700145f24097802e1662048c177152a015684f80548113005c009408186b245ec12c953d0f36432c45640738102004c0018073137d02062388ac1130901ce009857b00e500ae400802a80d30d94132402b90361a341ac838705864abcab7802b0f161e8c18c831707660ec4083806903aa08c43a6953d0ef90186861871910f900d600b86fe804b135c013802513f900ce00191b500064cac03086fd0066449c04d857b006a26c44cd898512de2d544e640619476000c893932b0136279c5268a17120e28ca020c003006f00dc2cc400580660e7c1ce800480670244001910300824b64356804120d202440198003145a018405640418122000c7be96010067024404d8003012e1ab43578cb103061bfc0b782b31efa0104987931d12ae49b4b3680cf0806095c01994db011232b414840418122000c1598cb101361ab40408fb30356022412b9219008102260488003012e0b9c2b88adc808302440018cb1010206ac0ed83491efa1bfc30980970d5a1abc33682a504ae41b4ab28089008258fc1a940898122000c3568cb1010206ac12b906d011221ea048c6af06be025c298809f013a1af435780a1073e024400b82e7145a13142b2816f055e357c7ed831106f1028604a86d123e24ef204fc68d013b005c04880208137000ca5640978d5e008c04b86af2206000c1af4099873a005c8da40978d5e008c2bd80908047005c01140579a1628fa020d4750b1e035c04b804116be015c2c88bcf0132232480840418842010420083fd016e4e943138c410ca6193a04cd22d26fa031c6808c0d0fc6266a04bc0d728ea16442c7805708c6245c4c7405b877e30ec6cd8c2880af058c02b81dd03ce15ec02d808b006a164443d40579fe24d0c00082ff00ae463c2bd858f046a022c06b94db26fa0acc0534057a6863fc40d58235231d00b60f492f30b61008603c936a801b025c2809009001a3f640d881b7037616647828ec71b9e382401680d92d02063c7308021082e106c206900120263fcc9468f7d075e3ec48fc8fca80433c140ac87dd0e5232241168cc2801b025c1c28057000205ec00691090996008427c400da65616640d4800d1d8d015e1c2932b012e050402b81a91d8e00344df4097828215ec8048d47202215f4a7e9000800b00141fd4071800a01c2019c00500650256002810c8127001409f4091800a1d0a047c00515e10236002845c811700141bb4089800a0cba041c005136d) (ReplayFast.packedGroup 6 0x6c1a88011018e001c00f8b8316ca008431b863100510086003801d001e004c2b3838d0002004426586af27a21b4c33085b8803f001c00e895100e5006e00b80af000d00460048c0f0012001c00e80c7178e58dc57585670c222a22000c00f0026007400480070002303c60e8569003e341c0308bc7109a1bac886802115d500060078013002200044e88001000e132c00d80b1108220ec3e89021137e001c346801d111217ec81585290061006e00e8b450ad2006c41d902111124434b3c83372759006e003923724ee006a008c011001e004c0118d3a8023003c009803d004615142a1817b00de132c280800916f600bc9d686b1004e002c6ae84c9059a00440168e612bc602e4b3081a91d1900461f692db0021009e00e80070ece009c1b2803300722fc2017c0351a7d008e17e8023275a001c346802f003a0104003403d800e1a340078013003a00f417e93ad004600fc020c351137e27442b480b4807f001c017d5ff0021008e9d680072bfe0b2400392a5108220ec42287d120421d5c9f480070d1a3164559802f03a61adcaab85dd02de078c011403d801e34ec2658b7b003a001c69f837100ca4fac01c403b8016109c0034027800e4ae40134039803a001c6838be301222d9201ac007006a01a45c14035803a001c2b4910d109a13b485b8719246e00a2019c4370ace0d940bb80552a5100c600e80070ad2431c366883b204244349d693eb133500a65c3800b16ad009e00e83bd000d004e009800f016628fc04f8d0a8027001c00e801f002627f427489528027003c003801d147e007c0098385014e294c35780a10e3e002451384cb0b460e744f789e707d20482009c007003a018442680a10f22002451384cb0026285c6838a530d5e00d49c88659149a279c10c8081071a27f48b485a313dd004ea5c93c114a5003e0078a33147e254c003801d0aca131444788930012289c35e809528921d94050806114121dc43fa800b20c21624523852f0c621a5491b87db107643a42ae881713ba05cc0ba860f08722d8c24e87c7058a1c4a007c007065a0224013839f000a0074063805b2bfe00a401880130da620ec874800f02de093c2d1801d000e25dc4d886a91335004e0038013255500c600489a68053001caff839f000a031c00e80090002168c0148bfb178e073c544402989760074003824f02de1574865884524ba004c4554027865a00740fe8007004e274461c80012bfe1d9401186310d2a48dc235883b172243a4a1e84c7005d009e196801d03fa001c1c780a68047002460e8bbf0016318a00dc00900362cba00ec01d16fe008c6118801000d007649280231846001c34680172bfe0074420883b108e45343e890210e3e02a462680052cb628ea011ca3b004e31341c780072bfe008c0048c05153218e4014803116820bf40f78c468063009c6268023000e1a640b288f5054642b45ee4029953231340038b7315f9009e0118009180a132c35785a306c1008e5bf8667004620ec82e89bb16fe001c1b283c51a1258dc51d401d8012301400391850d9e310c31b801c804700246028007230a40c4621801d80162eaa00dcb1d00162d22009c00b2511002600380090056001caff801b000e002434b801313fa2dfc06386d116ca113c41d40138036004c0b790f70036004c0b7801d073e001401182c900a5008e000800700121a5c368883b21d2031c4dd84bf03da266a00ec01b1476279c26b8007001212fc6c2883b21d207b450b88470e3e254c47b8a3329720e1480e89dc8037004c0b780070d2e1b4441d90e92042006c00e8009004615ec05140238af600bc2b48cfc803b4084004857b003a02cc0fe8171024615a42b78bdd27d2008606293ac803b408400e817100024f044e8401b8012001c34b89fd16fe2e4425f81ed21ce15a40328b6516ea031400d401d824a294a00dcac7150e2e42009c007001215ec34b8013003a28ec368883b2042006c6268021171615bc5ee80c527d24062010d3c11899006e00380091476031cb1b8c23077e006a00ec013000e00242bd84d7003a27f46c2883b21d250f49548a332a6e02ca00ec007097e002434b801d0da220ec87492a903da563c2b4843101322fc485690f312aa088200ec00700121a5c368883b21d250f49548b750ad258dc5c84013800e002434b8013097e008400e84bf000e00242bd86970da217a441d877321d24aa40f68569005e031c1cf8add272217fa010c007002600242bd84d713ce36142f4883b0ee643a4a1e92a92b1e28cc02b80b3086252e408e89dd0cb6293200ec6d1107643a495481ed0ad22d940638b9080272dfc0098afc803720f40e989ba8027001c34b86d11076408400986eb1899004e51d80090af601ea004c30f09ae001c009801d014a002452986c7006643fc00d86130c3e0a2200ec953000e0b74519401592a6001c52988151475004e187800709ae004c00a808b0e2d0056019839f005201ca009c0072bfe0c3c34b92a510821f44009803314960102009c30f000e00c426b8007012e001caff92a5108e1c7c42087d10d2e21dc439810f0e121ae435b809d06ea14dcb0c400f8abe219421b8bd280170074009800f209646b412383db00160e5427b854d16b2018c02c400ba35a002c825801d07b62d6427b400b8016003c009801d002a187c18d401587b6)) (q (ReplayFast.packedGroup 3 0xec3694003801a002c00080070006031c9be800515ba10a45b2400d801600040048a27142e003404d8024801b003c003868d0019003e0058a170012289c00080070c6e18c450491c3148d003652980010012289c0058a17002a28ccb498a4d0c8a001caff81268017002c4a98007001600245138001003a26b4529803710a628ca005c0170002002c00280888017007400480070016269c4d68c1c801711b42bd801d000e003404589d103ae26c486491732bfe263c426800b0e3246144e3400d8a82003407c4005800a596a000c00f00260004b1b800700222bfc03f802b158d00460078013000201fc00780130002) (q (ReplayFast.packedGroup 2 0x150400b859903920e3c04e4009811200340028003000215ec0458009183a150400b8fb10b32051c098400580062744005899b00020034044801d0012001c4d395ff000a42b41cd955501920a8c4c78165206225dc421817b096a1ef403681db00322f62002c0072bfe00244d3896f0dd6213438c9185138e) (ReplayFast.packedGroup 0 0x1c0048005012e00240068005000600042bd808b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31940 : (runProg 6 (evenMask 217) (s31940,get4 s31940 0) p31940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h56 h60 h64 h78 h86 h91 h96 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s31940 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u1 Z5 1)⟩,⟨Z885,(R Z4978 u15 15),Z885,Z885⟩,⟨Z1815,(R Z5762 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2725 53),(R Z7021 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4068 u15 15),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1137,(R Z5146 u86 86),Z1137,Z1137⟩,⟨Z2009,Z6010,Z2009,Z2009⟩,⟨(R u121 Z2941 121),(R (R Z7253 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4546,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1333,Z5296,Z1333,Z1333⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨(R Z3263 u111 111),(R (R (R Z7483 u46 46) u110 110) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z637,(R (R Z4818 u78 78) u109 109),Z637,Z637⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5564 u109 109),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2463,(R Z6782 u28 28),Z2463,Z2463⟩,⟨Z3564,(R Z7688 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,(R Z5014 u15 15),Z956,Z956⟩,⟨(R u68 Z1853 68),(R Z5790 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R (R Z7078 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z248,(R Z4166 u86 86),Z248,Z248⟩,⟨Z1181,(R (R (R Z5174 u56 56) u86 86) u120 120),Z1181,Z1181⟩,⟨(R Z2056 u56 56),Z6122,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2977 121),(R Z7332 u28 28),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z452,Z4614,Z452,Z452⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5365 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2238 u111 111),(R (R (R Z6517 u28 28) u46 46) u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3341,Z7568,Z3341,Z3341⟩⟩,⟨⟨Z669,(R (R Z4860 u78 78) u109 109),Z669,Z669⟩,⟨Z1599,(R Z5672 u109 109),Z1599,Z1599⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6831 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3614,(R (R Z7715 u28 28) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5040 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R Z5823 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),(R Z7119 u28 28),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z316,(R Z4282 u109 109),Z316,Z316⟩,⟨(R u57 Z1244 57),Z5226,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2091 57),Z6234,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7388 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z526,(R (R Z4714 u56 56) u120 120),Z526,Z526⟩,⟨Z1481,(R (R (R Z5393 u56 56) u109 109) u120 120),Z1481,Z1481⟩,⟨Z2269,Z6646,Z2269,Z2269⟩,⟨Z3415,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R Z754 u111 111),(R Z4887 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1692 65),(R Z5709 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R (R Z6882 u64 64) u111 111),Z2613,Z2613⟩,⟨Z3684,(R (R Z7755 u46 46) u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z3979 u78 78) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R Z5076 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1971 u110 110),(R (R Z5858 u56 56) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2917 57),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4407 u56 56) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1312 u28 28),Z5268,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2157 u46 46),Z6330,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3208 u110 110),(R Z7438 u28 28),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4761 u78 78) u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1508,Z5535,Z1508,Z1508⟩,⟨(R Z2320 u46 46),(R Z6710 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3475,(R (R Z7656 u46 46) u110 110),Z3475,Z3475⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4920 u15 15) u86 86),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1762,(R Z5731 u109 109),Z1762,Z1762⟩,⟨(R u60 Z2674 60),(R Z6970 u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3732,Z7810,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u1 Z15 1)⟩,⟨Z905,(R (R (R Z4998 u15 15) u56 56) u120 120),Z905,Z905⟩,⟨(R u4 Z1822 4),(R Z5767 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4086 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1157,(R (R (R Z5153 u56 56) u86 86) u120 120),Z1157,Z1157⟩,⟨Z2022,Z6030,Z2022,Z2022⟩,⟨(R u121 Z2945 121),(R Z7275 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4566,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,Z5301,Z1338,Z1338⟩,⟨Z2196,Z6474,Z2196,Z2196⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7501 u28 28),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4825 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),Z5575,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6798,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3572,(R (R (R Z7693 u28 28) u46 46) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R Z968 u91 91),(R Z5019 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z5798 u56 56) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z7086,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z254,(R Z4186 u86 86),Z254,Z254⟩,⟨(R u32 Z1190 32),(R (R (R Z5179 u56 56) u86 86) u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2061,Z6150,Z2061,Z2061⟩,⟨(R u121 Z2981 121),Z7341,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z462,(R (R (R Z4635 u56 56) u109 109) u120 120),Z462,Z462⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5374 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2242,(R (R Z6529 u28 28) u64 64),Z2242,Z2242⟩,⟨Z3355,Z7576,Z3355,Z3355⟩⟩,⟨⟨Z732,(R Z4867 u78 78),Z732,Z732⟩,⟨(R u32 Z1608 32),(R Z5680 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6842,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3619,(R (R Z7724 u28 28) u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5045 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R Z5830 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2819 53),(R (R Z7127 u28 28) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z327,(R (R Z4298 u56 56) u120 120),Z327,Z327⟩,⟨(R u121 Z1268 121),Z5233,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6270,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7400 u28 28),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4720 u56 56) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1496,(R (R Z5404 u56 56) u120 120),Z1496,Z1496⟩,⟨Z2275,Z6666,Z2275,Z2275⟩,⟨Z3425,(R Z7636 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z758,(R Z4892 u78 78),Z758,Z758⟩,⟨Z1706,Z5716,Z1706,Z1706⟩,⟨(R Z2639 u59 59),(R (R Z6897 u46 46) u110 110),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3692,(R (R Z7764 u46 46) u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4016 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5084 u56 56) u86 86) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1975 u110 110),(R (R Z5865 u56 56) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2928 57),(R Z7191 u28 28),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4478,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,Z5272,Z1316,Z1316⟩,⟨Z2166,Z6350,Z2166,Z2166⟩,⟨(R (R Z3232 u59 59) u64 64),Z7448,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4766 u78 78) u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1512 32),Z5542,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2404,Z6722,Z2404,Z2404⟩,⟨Z3527,(R (R Z7663 u46 46) u110 110),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R Z4935 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R (R Z5739 u56 56) u120 120),Z1782,Z1782⟩,⟨(R Z2689 u56 56),Z6980,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3738,(R (R Z7816 u64 64) u111 111),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),(R u65 Z22 65)⟩,⟨(R Z915 u86 86),(R (R Z5004 u15 15) u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1831 4),Z5772,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z7048,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4106 u15 15) u56 56) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1167,(R Z5163 u86 86),Z1167,Z1167⟩,⟨(R Z2027 u111 111),Z6054,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7292 u64 64),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4576 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1353 27),(R (R Z5308 u56 56) u120 120),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2210 u59 59),(R Z6489 u64 64),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3319,(R Z7516 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z654,(R Z4848 u78 78),Z654,Z654⟩,⟨(R u32 Z1562 32),(R (R Z5583 u56 56) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2499,(R Z6818 u28 28),Z2499,Z2499⟩,⟨Z3579,(R (R (R Z7701 u28 28) u46 46) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R Z5023 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z5806,Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R (R Z7103 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4237 u56 56) u120 120),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R (R Z5188 u56 56) u86 86) u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2077 u120 120),Z6186,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3039 121),(R (R Z7352 u28 28) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z482,Z4670,Z482,Z482⟩,⟨Z1470,Z5381,Z1470,Z1470⟩,⟨(R u60 Z2248 60),(R (R Z6554 u46 46) u110 110),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3375,(R Z7586 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z737,(R (R (R Z4872 u56 56) u78 78) u120 120),Z737,Z737⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5692,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2576,(R (R Z6852 u46 46) u110 110),Z2576,Z2576⟩,⟨Z3642,(R (R (R (R Z7729 u28 28) u46 46) u64 64) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3884,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5052 u15 15) u56 56) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1949 u46 46),(R (R Z5839 u56 56) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2843 117),(R Z7142 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z332,Z4311,Z332,Z332⟩,⟨(R u121 Z1280 121),Z5256,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6294,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7425,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4745 u15 15) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,(R (R Z5414 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2290,Z6682,Z2290,Z2290⟩,⟨Z3445,(R (R Z7640 u28 28) u111 111),Z3445,Z3445⟩⟩,⟨⟨Z773,(R (R (R Z4900 u56 56) u78 78) u120 120),Z773,Z773⟩,⟨Z1734,Z5720,Z1734,Z1734⟩,⟨Z2649,Z6919,Z2649,Z2649⟩,⟨Z3710,(R (R Z7783 u46 46) u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4032 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1090,(R (R (R Z5111 u56 56) u86 86) u120 120),Z1090,Z1090⟩,⟨Z1984,Z5962,Z1984,Z1984⟩,⟨(R u121 Z2933 121),(R Z7227 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4506,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,Z5279,Z1322,Z1322⟩,⟨Z2178,(R (R Z6386 u46 46) u110 110),Z2178,Z2178⟩,⟨(R Z3237 u59 59),(R Z7460 u64 64),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z605,(R Z4785 u78 78),Z605,Z605⟩,⟨(R u32 Z1516 32),(R Z5551 u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2412,(R Z6737 u28 28),Z2412,Z2412⟩,⟨Z3534,(R (R Z7674 u46 46) u110 110),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R Z4951 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,(R (R Z5749 u56 56) u120 120),Z1796,Z1796⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R (R Z6988 u28 28) u46 46) u110 110),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3756,(R (R (R Z7827 u46 46) u110 110) u111 111),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z935 27),(R Z5010 u15 15),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1837 4),(R (R Z5779 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z7067 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R Z4134 u86 86),Z228,Z228⟩,⟨Z1177,(R (R (R (R Z5168 u56 56) u86 86) u109 109) u120 120),Z1177,Z1177⟩,⟨Z2032,(R (R Z6086 u46 46) u110 110),Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R Z7306 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4603,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z5336 u56 56) u120 120),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2230,(R Z6510 u28 28),Z2230,Z2230⟩,⟨Z3331,(R Z7528 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z660,(R Z4852 u78 78),Z660,Z660⟩,⟨(R u27 Z1571 27),Z5665,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6826 u111 111),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3594,(R (R Z7711 u28 28) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5029 u15 15) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),(R (R Z5813 u56 56) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2762 53),(R (R Z7114 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z304,Z4250,Z304,Z304⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5204 u56 56) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2082 u120 120),Z6214,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7367 u111 111),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4686,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1475,(R (R Z5386 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u60 Z2258 60),Z6630,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3385,(R (R Z7601 u46 46) u110 110),Z3385,Z3385⟩⟩,⟨⟨Z745,(R (R Z4878 u78 78) u109 109),Z745,Z745⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5697,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2607,(R (R Z6874 u46 46) u110 110),Z2607,Z2607⟩,⟨Z3651,(R (R Z7744 u46 46) u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3954,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R (R Z5065 u86 86) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,(R (R Z5849 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u117 Z2847 117),(R (R Z7159 u46 46) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4394,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1296,Z5261,Z1296,Z1296⟩,⟨Z2138,Z6314,Z2138,Z2138⟩,⟨Z3199,(R Z7431 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4752 u78 78) u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1504 32),Z5530,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2294 u124 124),(R (R (R Z6697 u46 46) u64 64) u110 110),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3469,Z7647,Z3469,Z3469⟩⟩,⟨⟨Z791,(R (R Z4914 u15 15) u86 86),Z791,Z791⟩,⟨Z1749,(R Z5725 u109 109),Z1749,Z1749⟩,⟨Z2665,Z6940,Z2665,Z2665⟩,⟨Z3722,(R (R (R Z7793 u46 46) u64 64) u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4036 u56 56) u78 78) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1101,(R Z5139 u86 86),Z1101,Z1101⟩,⟨Z2001,Z5982,Z2001,Z2001⟩,⟨(R u121 Z2937 121),(R (R Z7245 u28 28) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4520,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,(R Z5285 u109 109),Z1328,Z1328⟩,⟨(R Z2185 u110 110),Z6422,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3258 u111 111),(R (R Z7475 u46 46) u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z618,(R Z4797 u78 78),Z618,Z618⟩,⟨Z1520,Z5558,Z1520,Z1520⟩,⟨(R Z2426 u15 15),Z6767,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3547,(R (R (R Z7682 u46 46) u110 110) u111 111),Z3547,Z3547⟩⟩,⟨⟨Z864,(R (R Z4971 u15 15) u109 109),Z864,Z864⟩,⟨Z1805,Z5756,Z1805,Z1805⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z7005 u46 46) u110 110),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3762,(R Z7834 u111 111),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R (R Z7841 u64 64) u111 111),(R u1 Z12 1)⟩,⟨Z892,(R Z4993 u15 15),Z892,Z892⟩,⟨Z1816,(R Z5763 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2726 53),(R (R Z7023 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4078 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R Z5147 u86 86),Z1146,Z1146⟩,⟨Z2010,(R (R Z6014 u46 46) u110 110),Z2010,Z2010⟩,⟨(R u121 Z2942 121),(R Z7254 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4550,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1335,Z5297,Z1335,Z1335⟩,⟨Z2190,Z6462,Z2190,Z2190⟩,⟨Z3293,(R (R Z7484 u46 46) u110 110),Z3293,Z3293⟩⟩,⟨⟨Z639,(R Z4820 u78 78),Z639,Z639⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5568 u56 56) u120 120),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2472,(R (R Z6789 u46 46) u110 110),Z2472,Z2472⟩,⟨Z3566,(R Z7689 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R Z5015 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),(R (R (R Z5792 u56 56) u109 109) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R Z7081 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z249,(R (R (R Z4173 u56 56) u86 86) u120 120),Z249,Z249⟩,⟨Z1182,(R Z5176 u86 86),Z1182,Z1182⟩,⟨Z2057,(R Z6126 u28 28),Z2057,Z2057⟩,⟨(R u121 Z2978 121),Z7333,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z453,Z4618,Z453,Z453⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5369 u56 56) u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2239,(R (R (R Z6518 u28 28) u46 46) u110 110),Z2239,Z2239⟩,⟨Z3351,Z7569,Z3351,Z3351⟩⟩,⟨⟨(R Z675 u46 46),(R Z4861 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5673,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6833 u28 28),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3615,(R (R (R Z7719 u28 28) u46 46) u110 110),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5041 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z5824 u56 56) u109 109) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,(R Z7120 u28 28),Z2806,Z2806⟩⟩,⟨⟨Z317,Z4290,Z317,Z317⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5228,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2093 57),Z6238,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7392 u46 46) u110 110) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z532,(R (R Z4717 u56 56) u120 120),Z532,Z532⟩,⟨Z1485,(R Z5396 u109 109),Z1485,Z1485⟩,⟨Z2270,Z6654,Z2270,Z2270⟩,⟨Z3417,(R Z7633 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z755 u111 111),(R Z4888 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1694 65),Z5710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6883 u64 64),Z2623,Z2623⟩,⟨Z3689,(R (R Z7759 u46 46) u110 110),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3986 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R Z5079 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),(R (R Z5859 u56 56) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2918 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4414,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,(R Z5269 u109 109),Z1313,Z1313⟩,⟨(R Z2159 u46 46),(R (R Z6334 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3209 u110 110),(R (R (R Z7440 u28 28) u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4762 u78 78) u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,Z5536,Z1509,Z1509⟩,⟨Z2321,Z6718,Z2321,Z2321⟩,⟨Z3479,(R Z7657 u111 111),Z3479,Z3479⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4930 u15 15),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1763,(R (R Z5734 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u60 Z2675 60),Z6976,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3733,(R (R (R Z7812 u46 46) u110 110) u111 111),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R (R Z7847 u64 64) u111 111),(R u1 Z18 1)⟩,⟨(R Z911 u86 86),(R Z5001 u15 15),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1825 4),Z5768,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4090 u15 15) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1161,(R (R Z5157 u86 86) u109 109),Z1161,Z1161⟩,⟨(R Z2024 u111 111),Z6034,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2946,(R Z7280 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4573 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,Z5302,Z1339,Z1339⟩,⟨Z2198,(R (R Z6478 u46 46) u110 110),Z2198,Z2198⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7508 u46 46) u110 110),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4843 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),Z5576,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6803 u111 111),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3574,(R (R Z7694 u28 28) u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z969 u91 91),(R Z5020 u15 15),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1862 68),Z5801,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z7087,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4190,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u32 Z1193 32),(R Z5181 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2065,(R (R Z6154 u46 46) u110 110),Z2065,Z2065⟩,⟨(R u121 Z2982 121),(R Z7342 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z464,(R (R (R Z4636 u56 56) u109 109) u120 120),Z464,Z464⟩,⟨Z1447,Z5375,Z1447,Z1447⟩,⟨Z2243,(R (R Z6530 u28 28) u64 64),Z2243,Z2243⟩,⟨Z3357,(R Z7577 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z733,(R (R Z4868 u78 78) u109 109),Z733,Z733⟩,⟨(R u32 Z1609 32),(R (R (R Z5683 u56 56) u109 109) u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6844 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,(R (R Z7726 u28 28) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5046 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R (R (R Z5833 u56 56) u109 109) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R Z7133 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z328,(R (R Z4299 u56 56) u120 120),Z328,Z328⟩,⟨(R u121 Z1270 121),Z5234,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z6274,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3158,Z7418,Z3158,Z3158⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4737 u15 15) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1497,(R (R Z5408 u56 56) u120 120),Z1497,Z1497⟩,⟨Z2279,(R Z6670 u64 64),Z2279,Z2279⟩,⟨Z3427,(R Z7637 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u32 Z770 32),(R Z4893 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,(R Z5717 u109 109),Z1712,Z1712⟩,⟨Z2644,Z6904,Z2644,Z2644⟩,⟨Z3696,(R (R (R Z7765 u46 46) u64 64) u110 110),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4018 u78 78) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1070 u86 86),(R Z5086 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1976 u110 110),(R (R Z5871 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u57 Z2929 57) u59 59),Z7197,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4482 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,(R (R Z5273 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2171,Z6374,Z2171,Z2171⟩,⟨(R (R Z3233 u59 59) u64 64),(R (R Z7449 u46 46) u110 110),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4767 u78 78) u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1513 32),(R Z5543 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2406,(R (R Z6727 u46 46) u110 110),Z2406,Z2406⟩,⟨Z3528,Z7668,Z3528,Z3528⟩⟩,⟨⟨Z833,(R Z4940 u15 15),Z833,Z833⟩,⟨Z1787,Z5741,Z1787,Z1787⟩,⟨Z2695,(R Z6981 u64 64),Z2695,Z2695⟩,⟨Z3739,(R (R Z7819 u46 46) u110 110),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R (R (R Z7851 u46 46) u64 64) u110 110),(R u65 Z24 65)⟩,⟨(R Z916 u86 86),(R Z5005 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1833 4),(R (R Z5775 u56 56) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R (R Z7049 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4107 u15 15) u56 56) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,(R Z5164 u86 86),Z1172,Z1172⟩,⟨(R Z2028 u111 111),(R Z6058 u28 28),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7295,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1355 27),(R (R Z5309 u56 56) u120 120),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2212 u59 59),(R Z6493 u28 28),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3321,(R (R (R Z7518 u28 28) u46 46) u110 110),Z3321,Z3321⟩⟩,⟨⟨Z655,(R Z4849 u78 78),Z655,Z655⟩,⟨(R u27 Z1564 27),Z5586,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2500,Z6819,Z2500,Z2500⟩,⟨Z3589,(R (R Z7702 u28 28) u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3863,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5025 u15 15) u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R (R Z5807 u56 56) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z7107 u28 28),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R (R Z4238 u56 56) u120 120),Z281,Z281⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z5189 u56 56) u86 86) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R Z2079 u120 120),(R Z6190 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7356,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z487 u78 78),Z4674,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1471,(R Z5382 u109 109),Z1471,Z1471⟩,⟨(R u60 Z2252 60),Z6578,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3376,(R (R Z7587 u28 28) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z739,(R Z4875 u78 78),Z739,Z739⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5693,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2581,(R Z6853 u111 111),Z2581,Z2581⟩,⟨Z3644,(R (R (R Z7731 u28 28) u64 64) u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3885,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1030 53),(R (R (R Z5053 u15 15) u56 56) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1951,Z5842,Z1951,Z1951⟩,⟨(R u117 Z2844 117),Z7150,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z333,Z4382,Z333,Z333⟩,⟨(R Z1282 u91 91),Z5258,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),Z6298,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7428,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z4747 u15 15) u56 56) u78 78) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1501 32),Z5417,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2291 u124 124),(R Z6685 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3446,(R Z7641 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u32 Z774 32),(R Z4903 u78 78),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1743,(R (R Z5721 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2660,Z6923,Z2660,Z2660⟩,⟨Z3712,(R Z7784 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4033 u56 56) u78 78) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,(R Z5113 u86 86),Z1093,Z1093⟩,⟨Z1986,Z5966,Z1986,Z1986⟩,⟨(R u121 Z2934 121),(R Z7241 u28 28),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4513,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R (R Z5281 u56 56) u120 120),Z1325,Z1325⟩,⟨Z2182,Z6394,Z2182,Z2182⟩,⟨Z3242,(R (R Z7464 u46 46) u110 110),Z3242,Z3242⟩⟩,⟨⟨Z606,(R (R Z4791 u78 78) u109 109),Z606,Z606⟩,⟨Z1517,Z5553,Z1517,Z1517⟩,⟨Z2413,(R (R Z6744 u46 46) u110 110),Z2413,Z2413⟩,⟨Z3538,(R Z7675 u111 111),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z849 65),(R Z4968 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,(R Z5753 u109 109),Z1797,Z1797⟩,⟨(R Z2715 u120 120),(R (R Z6989 u28 28) u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3758,(R (R (R Z7829 u46 46) u64 64) u110 110),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z5011 u15 15),Z940,Z940⟩,⟨(R u4 Z1838 4),(R (R Z5784 u56 56) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z7070,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z238,(R Z4148 u86 86),Z238,Z238⟩,⟨Z1178,(R (R Z5170 u86 86) u109 109),Z1178,Z1178⟩,⟨Z2052,Z6094,Z2052,Z2052⟩,⟨(R u57 Z2954 57),(R (R Z7316 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,Z4604,Z436,Z436⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z5338,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨Z2235,(R Z6513 u28 28),Z2235,Z2235⟩,⟨Z3333,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3333,Z3333⟩⟩,⟨⟨Z663,(R (R (R Z4855 u56 56) u78 78) u120 120),Z663,Z663⟩,⟨Z1593,Z5666,Z1593,Z1593⟩,⟨(R Z2505 u111 111),(R Z6828 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3595,(R Z7712 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u68 Z999 68),(R (R (R (R Z5032 u15 15) u56 56) u109 109) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),(R (R (R Z5819 u56 56) u109 109) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2763 53),Z7116,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4270,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨Z2083,(R (R Z6218 u46 46) u110 110),Z2083,Z2083⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R Z7373 u46 46) u110 110),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4693 u56 56) u120 120),Z493,Z493⟩,⟨Z1476,Z5388,Z1476,Z1476⟩,⟨(R u60 Z2259 60),Z6634,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3386,(R Z7602 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z748,(R (R (R (R Z4879 u56 56) u78 78) u109 109) u120 120),Z748,Z748⟩,⟨Z1659,(R (R Z5698 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2608,(R (R (R Z6878 u46 46) u110 110) u111 111),Z2608,Z2608⟩,⟨Z3674,Z7749,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3974 u15 15) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1039 53),(R Z5066 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1963,Z5852,Z1963,Z1963⟩,⟨(R u117 Z2848 117),(R (R Z7163 u46 46) u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4398,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z5262,Z1305,Z1305⟩,⟨Z2140,Z6318,Z2140,Z2140⟩,⟨(R Z3205 u110 110),(R Z7434 u28 28),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4754 u78 78) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,Z5532,Z1505,Z1505⟩,⟨(R Z2316 u46 46),(R (R (R Z6698 u46 46) u64 64) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3470,(R (R Z7648 u46 46) u110 110),Z3470,Z3470⟩⟩,⟨⟨Z793,(R (R Z4915 u15 15) u86 86),Z793,Z793⟩,⟨Z1755,(R Z5726 u109 109),Z1755,Z1755⟩,⟨Z2666,(R Z6943 u111 111),Z2666,Z2666⟩,⟨Z3725,(R (R Z7795 u64 64) u111 111),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z175,(R Z4042 u78 78),Z175,Z175⟩,⟨Z1129,(R (R Z5140 u86 86) u109 109),Z1129,Z1129⟩,⟨Z2003,Z5994,Z2003,Z2003⟩,⟨(R u121 Z2938 121),(R (R Z7247 u28 28) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4522 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1329,(R Z5286 u109 109),Z1329,Z1329⟩,⟨Z2186,Z6426,Z2186,Z2186⟩,⟨Z3259,(R Z7476 u111 111),Z3259,Z3259⟩⟩,⟨⟨Z619,(R Z4798 u78 78),Z619,Z619⟩,⟨Z1533,(R Z5559 u109 109),Z1533,Z1533⟩,⟨Z2454,(R (R Z6775 u46 46) u110 110),Z2454,Z2454⟩,⟨Z3548,(R (R Z7683 u46 46) u110 110),Z3548,Z3548⟩⟩,⟨⟨Z875,(R Z4973 u15 15),Z875,Z875⟩,⟨Z1808,(R (R Z5757 u56 56) u120 120),Z1808,Z1808⟩,⟨(R u53 Z2721 53),(R Z7006 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3763,Z7835,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R (R (R Z7843 u46 46) u110 110) u111 111),(R u1 Z13 1)⟩,⟨Z894,(R (R Z4994 u15 15) u109 109),Z894,Z894⟩,⟨Z1817,(R (R (R Z5764 u56 56) u109 109) u120 120),Z1817,Z1817⟩,⟨(R u53 Z2728 53),(R Z7026 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4080 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R (R Z5149 u86 86) u109 109),Z1151,Z1151⟩,⟨Z2013,(R Z6018 u111 111),Z2013,Z2013⟩,⟨(R u121 Z2943 121),(R (R Z7261 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4552,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,Z5298,Z1336,Z1336⟩,⟨Z2193,Z6466,Z2193,Z2193⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R (R Z7485 u46 46) u64 64) u110 110),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4822 u56 56) u78 78) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1553,Z5570,Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6792 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3568,(R Z7691 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,(R Z5016 u15 15),Z966,Z966⟩,⟨(R u68 Z1857 68),(R Z5794 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),(R Z7084 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z250,(R (R (R Z4174 u56 56) u86 86) u120 120),Z250,Z250⟩,⟨(R u32 Z1184 32),(R Z5177 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2058,Z6142,Z2058,Z2058⟩,⟨(R u121 Z2979 121),Z7334,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z459,(R (R (R Z4633 u56 56) u109 109) u120 120),Z459,Z459⟩,⟨(R (R Z1444 u91 91) u124 124),Z5372,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2240 u111 111),(R (R (R Z6519 u28 28) u46 46) u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3352,(R (R Z7574 u46 46) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R Z676 u46 46),(R Z4863 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5675,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z6835 u28 28) u46 46) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3616,(R (R Z7720 u28 28) u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5042 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R Z5826 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),(R Z7122 u28 28),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z321,Z4294,Z321,Z321⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5229,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u57 Z2095 57),Z6246,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7393 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4718 u56 56) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1487,(R (R Z5399 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2272,(R (R Z6658 u46 46) u110 110),Z2272,Z2272⟩,⟨Z3422,(R Z7634 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z756 u111 111),(R Z4889 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1698 65),Z5711,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u59 59),Z6888,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3690,(R Z7760 u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3988 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z5080 u86 86) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,Z5862,Z1973,Z1973⟩,⟨(R u57 Z2926 57),(R Z7172 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4418,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1314 u28 28),Z5270,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R Z2161 u46 46),(R Z6338 u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3211,(R (R Z7441 u28 28) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4763 u78 78) u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1510,(R (R Z5538 u56 56) u120 120),Z1510,Z1510⟩,⟨Z2402,Z6719,Z2402,Z2402⟩,⟨Z3491,Z7658,Z3491,Z3491⟩⟩,⟨⟨(R Z809 u96 96),(R Z4931 u15 15),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1764,Z5737,Z1764,Z1764⟩,⟨(R u60 Z2680 60),(R (R Z6978 u46 46) u110 110),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3735,(R (R Z7813 u46 46) u110 110),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R Z7848 u64 64),(R u65 Z20 65)⟩,⟨(R Z913 u86 86),(R Z5002 u15 15),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1827 4),Z5769,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2734 53),Z7038,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4102 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,(R Z5158 u86 86),Z1163,Z1163⟩,⟨(R Z2025 u111 111),Z6042,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4574 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R (R Z5303 u56 56) u120 120),Z1340,Z1340⟩,⟨Z2202,(R Z6482 u111 111),Z2202,Z2202⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7509 u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4844 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R (R Z5577 u56 56) u120 120),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2497,Z6809,Z2497,Z2497⟩,⟨Z3575,(R (R Z7696 u28 28) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R (R Z5021 u15 15) u109 109),Z970,Z970⟩,⟨(R u68 Z1863 68),Z5802,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),Z7093,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z277 u86 86),Z4198,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u32 Z1196 32),(R (R (R Z5183 u56 56) u86 86) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2067,Z6174,Z2067,Z2067⟩,⟨(R u121 Z3036 121),(R Z7343 u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z470,(R Z4642 u109 109),Z470,Z470⟩,⟨Z1464,Z5376,Z1464,Z1464⟩,⟨(R u60 Z2245 60),Z6550,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3359,(R Z7579 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z734,(R Z4869 u78 78),Z734,Z734⟩,⟨(R u32 Z1614 32),(R (R Z5689 u56 56) u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6845 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,(R (R (R (R Z7727 u28 28) u46 46) u110 110) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3882,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5047 u15 15) u56 56) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),(R (R (R Z5834 u56 56) u109 109) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2821 53),(R Z7136 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z329,Z4306,Z329,Z329⟩,⟨(R u121 Z1271 121),Z5251,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R (R Z6278 u46 46) u110 110),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7423 u28 28),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4741 u15 15) u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1498,Z5411,Z1498,Z1498⟩,⟨Z2281,(R (R Z6674 u46 46) u110 110),Z2281,Z2281⟩,⟨Z3428,(R Z7638 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z771,(R (R (R Z4894 u56 56) u78 78) u120 120),Z771,Z771⟩,⟨Z1718,Z5718,Z1718,Z1718⟩,⟨Z2645,(R Z6914 u111 111),Z2645,Z2645⟩,⟨Z3707,(R (R Z7767 u64 64) u111 111),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4026 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1087,(R Z5087 u86 86),Z1087,Z1087⟩,⟨Z1977,Z5954,Z1977,Z1977⟩,⟨(R u121 Z2930 121),(R (R Z7198 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4490,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1319,(R Z5277 u109 109),Z1319,Z1319⟩,⟨Z2176,Z6378,Z2176,Z2176⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7452 u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4774 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1514 32),Z5545,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2407,Z6734,Z2407,Z2407⟩,⟨Z3530,(R Z7670 u111 111),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),(R Z4945 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5743 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2696,(R Z6985 u28 28),Z2696,Z2696⟩,⟨Z3741,(R Z7820 u111 111),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R (R Z7852 u64 64) u111 111),(R u65 Z25 65)⟩,⟨Z917,(R Z5006 u15 15),Z917,Z917⟩,⟨(R u4 Z1834 4),Z5777,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z7051,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4108 u15 15) u56 56) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1175,(R (R Z5165 u86 86) u109 109),Z1175,Z1175⟩,⟨(R Z2029 u111 111),Z6078,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2951 57),(R (R Z7303 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4586,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1358 27),Z5312,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2215 u59 59),(R Z6495 u28 28),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3323,(R Z7520 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z4850 u78 78),Z657,Z657⟩,⟨(R u27 Z1566 27),Z5653,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6820,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3591,(R (R Z7704 u28 28) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3864,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z5027 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z5809,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z7108,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4239 u56 56) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5192 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R Z2080 u120 120),Z6206,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7358 u46 46) u110 110),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),Z4676,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1472,Z5383,Z1472,Z1472⟩,⟨(R u60 Z2254 60),(R (R Z6586 u46 46) u110 110),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3382,(R (R Z7593 u46 46) u110 110),Z3382,Z3382⟩⟩,⟨⟨Z742,(R (R Z4876 u78 78) u109 109),Z742,Z742⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5694 u56 56) u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2582,(R (R Z6865 u46 46) u110 110),Z2582,Z2582⟩,⟨Z3645,(R (R Z7732 u28 28) u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3886,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5061 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R (R Z5843 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2845 117),(R (R Z7154 u46 46) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,Z4386,Z334,Z334⟩,⟨Z1288,Z5259,Z1288,Z1288⟩,⟨(R Z2131 u109 109),Z6302,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3183 u46 46),Z7429,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4749 u15 15) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1502 32),Z5526,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2292 u124 124),(R (R (R Z6690 u46 46) u110 110) u111 111),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3451,(R (R Z7642 u28 28) u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4905 u15 15) u86 86),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1744,Z5723,Z1744,Z1744⟩,⟨Z2661,(R (R Z6928 u46 46) u110 110),Z2661,Z2661⟩,⟨Z3713,(R (R Z7787 u46 46) u110 110),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4034 u56 56) u78 78) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1098,(R Z5131 u86 86),Z1098,Z1098⟩,⟨Z1995,Z5974,Z1995,Z1995⟩,⟨(R u121 Z2935 121),(R Z7243 u28 28),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4515,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,Z5283,Z1326,Z1326⟩,⟨(R Z2183 u110 110),Z6402,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3244,(R (R Z7470 u46 46) u110 110),Z3244,Z3244⟩⟩,⟨⟨Z608,(R Z4792 u78 78),Z608,Z608⟩,⟨Z1518,(R (R Z5555 u56 56) u120 120),Z1518,Z1518⟩,⟨Z2415,(R Z6747 u64 64),Z2415,Z2415⟩,⟨Z3540,(R (R Z7678 u46 46) u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z851 65),(R Z4969 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,Z5754,Z1799,Z1799⟩,⟨(R Z2716 u124 124),(R (R Z6991 u28 28) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3759,(R (R Z7831 u64 64) u111 111),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z947,(R Z5012 u15 15),Z947,Z947⟩,⟨(R u68 Z1848 68),(R (R Z5785 u56 56) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),(R Z7071 u28 28),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z243,(R Z4150 u86 86),Z243,Z243⟩,⟨Z1179,(R (R Z5171 u86 86) u109 109),Z1179,Z1179⟩,⟨(R Z2053 u56 56),Z6106,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2955 57),Z7323,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,(R (R Z4606 u56 56) u120 120),Z440,Z440⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z5359 u56 56) u120 120),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R Z2236 u111 111),(R Z6514 u28 28),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3337,(R (R Z7565 u64 64) u111 111),Z3337,Z3337⟩⟩,⟨⟨Z664,(R Z4858 u78 78),Z664,Z664⟩,⟨Z1594,Z5667,Z1594,Z1594⟩,⟨(R Z2506 u110 110),(R Z6829 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3596,(R Z7713 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5035 u15 15) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R Z5821 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R Z7117 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z310,Z4274,Z310,Z310⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5207,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u57 Z2086 57),(R Z6222 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7379 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4694 u56 56) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1478,Z5389,Z1478,Z1478⟩,⟨(R u60 Z2261 60),(R (R Z6638 u46 46) u110 110),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3390,(R Z7604 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z752,(R (R Z4882 u78 78) u109 109),Z752,Z752⟩,⟨(R u1 Z1663 1),(R (R Z5703 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R (R Z6879 u46 46) u110 110),Z2610,Z2610⟩,⟨Z3675,(R Z7751 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z3977 u78 78) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z5069 u56 56) u86 86) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1966,(R (R Z5853 u56 56) u120 120),Z1966,Z1966⟩,⟨(R Z2857 u120 120),(R (R (R Z7167 u46 46) u110 110) u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4405 u56 56) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1310 u28 28),(R (R Z5264 u56 56) u120 120),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2145,Z6322,Z2145,Z2145⟩,⟨Z3206,(R Z7435 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4756 u78 78) u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1506,Z5533,Z1506,Z1506⟩,⟨(R Z2318 u46 46),(R (R (R Z6700 u46 46) u64 64) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3471,(R Z7649 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R (R Z4917 u15 15) u56 56) u86 86) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1760,(R (R (R Z5728 u56 56) u109 109) u120 120),Z1760,Z1760⟩,⟨(R u60 Z2668 60),(R (R Z6967 u46 46) u110 110),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3727,Z7803,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4046 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R Z5141 u86 86),Z1134,Z1134⟩,⟨Z2004,Z6002,Z2004,Z2004⟩,⟨(R u121 Z2939 121),Z7250,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4538 u56 56) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,(R (R (R Z5288 u56 56) u109 109) u120 120),Z1330,Z1330⟩,⟨(R Z2187 u110 110),Z6430,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3260 u111 111),(R (R Z7479 u46 46) u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4815 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5560 u109 109),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2459,(R Z6778 u64 64),Z2459,Z2459⟩,⟨Z3550,(R (R (R Z7684 u46 46) u64 64) u110 110),Z3550,Z3550⟩⟩,⟨⟨Z879,(R (R (R Z4975 u15 15) u56 56) u120 120),Z879,Z879⟩,⟨Z1813,Z5760,Z1813,Z1813⟩,⟨(R u53 Z2722 53),(R Z7008 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3775,(R (R (R Z7837 u46 46) u110 110) u111 111),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R (R Z7844 u46 46) u110 110),(R u1 Z14 1)⟩,⟨Z899,(R Z4995 u15 15),Z899,Z899⟩,⟨Z1818,(R Z5766 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R (R (R Z7031 u46 46) u110 110) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4084 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,(R Z5151 u86 86),Z1153,Z1153⟩,⟨Z2016,Z6022,Z2016,Z2016⟩,⟨(R u121 Z2944 121),(R (R Z7274 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4562,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1337,(R (R Z5299 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2194,Z6470,Z2194,Z2194⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7487 u64 64) u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4824 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5573 u56 56) u120 120),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6795 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3570,(R Z7692 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R (R (R Z5017 u15 15) u56 56) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5795 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z7085,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z251,(R Z4182 u86 86),Z251,Z251⟩,⟨(R u32 Z1187 32),(R Z5178 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2060,Z6146,Z2060,Z2060⟩,⟨(R u121 Z2980 121),(R (R Z7339 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z461,(R (R (R Z4634 u56 56) u109 109) u120 120),Z461,Z461⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5373,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2241 u111 111),(R Z6526 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3353,(R Z7575 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4864 u56 56) u78 78) u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5676 u56 56) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6838 u28 28) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3617,(R (R (R Z7723 u28 28) u46 46) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5043 u15 15) u56 56) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),(R (R (R Z5828 u56 56) u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2818 53),(R (R (R Z7124 u28 28) u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z322,(R (R Z4297 u56 56) u120 120),Z322,Z322⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z5231 u56 56) u120 120),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u57 Z2100 57),(R Z6250 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z541,(R (R Z4719 u56 56) u120 120),Z541,Z541⟩,⟨Z1495,Z5402,Z1495,Z1495⟩,⟨Z2273,(R Z6662 u111 111),Z2273,Z2273⟩,⟨Z3424,(R Z7635 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4890 u56 56) u78 78) u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1700 65),(R (R Z5713 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u59 59),Z6892,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3691,(R (R (R Z7763 u46 46) u110 110) u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3994 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R Z5081 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u110 110),(R (R Z5864 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2927 57),(R (R Z7184 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4470,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1315,Z5271,Z1315,Z1315⟩,⟨Z2164,Z6342,Z2164,Z2164⟩,⟨Z3231,(R (R Z7443 u28 28) u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4764 u56 56) u78 78) u86 86) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1511 32),Z5540,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2403,(R Z6720 u28 28),Z2403,Z2403⟩,⟨Z3498,(R Z7659 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4933 u15 15) u56 56) u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨(R u60 Z2681 60),(R Z6979 u111 111),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3737,(R (R (R Z7814 u46 46) u64 64) u110 110),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R (R (R Z7849 u46 46) u110 110) u111 111),(R u65 Z21 65)⟩,⟨Z914,(R Z5003 u15 15),Z914,Z914⟩,⟨(R u4 Z1828 4),(R (R Z5770 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R Z7042 u28 28),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4105 u15 15) u56 56) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1164,(R (R (R Z5161 u56 56) u86 86) u120 120),Z1164,Z1164⟩,⟨Z2026,Z6046,Z2026,Z2026⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7291 u64 64) u111 111),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4575 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1352 27),Z5305,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2207,Z6486,Z2207,Z2207⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7512 u28 28),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z653,(R (R (R Z4845 u56 56) u78 78) u120 120),Z653,Z653⟩,⟨(R u32 (R u27 Z1560 27) 32),(R (R Z5582 u56 56) u120 120),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2498,(R (R Z6814 u46 46) u110 110),Z2498,Z2498⟩,⟨Z3577,(R Z7698 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z5022 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),(R (R Z5803 u56 56) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z7098,Z2753,Z2753⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4214,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1205 u56 56),(R Z5185 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2071,Z6182,Z2071,Z2071⟩,⟨(R u121 Z3037 121),(R (R (R Z7349 u28 28) u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z476,(R (R Z4658 u56 56) u120 120),Z476,Z476⟩,⟨Z1469,(R (R Z5378 u56 56) u120 120),Z1469,Z1469⟩,⟨Z2247,(R (R Z6553 u46 46) u110 110),Z2247,Z2247⟩,⟨Z3373,(R (R (R Z7584 u28 28) u46 46) u110 110),Z3373,Z3373⟩⟩,⟨⟨Z736,(R Z4871 u78 78),Z736,Z736⟩,⟨(R u32 Z1620 32),Z5691,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2560,(R Z6847 u64 64),Z2560,Z2560⟩,⟨Z3641,(R (R (R Z7728 u28 28) u46 46) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3883,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1023,(R Z5049 u15 15),Z1023,Z1023⟩,⟨(R Z1948 u46 46),(R Z5837 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2822 53),(R (R Z7141 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z330,Z4309,Z330,Z330⟩,⟨(R u121 Z1279 121),(R (R Z5254 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6286,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3180 u64 64),Z7424,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4744 u15 15) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,(R (R Z5413 u56 56) u120 120),Z1499,Z1499⟩,⟨(R Z2289 u124 124),(R Z6678 u111 111),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3430,(R (R (R Z7639 u28 28) u46 46) u110 110),Z3430,Z3430⟩⟩,⟨⟨(R u32 Z772 32),(R (R (R Z4899 u56 56) u78 78) u120 120),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1729,Z5719,Z1729,Z1729⟩,⟨Z2647,(R Z6916 u64 64),Z2647,Z2647⟩,⟨Z3708,(R Z7779 u111 111),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4028 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1088,(R Z5108 u86 86),Z1088,Z1088⟩,⟨Z1982,Z5958,Z1982,Z1982⟩,⟨(R u121 Z2932 121),(R Z7199 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4498 u56 56) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1320,Z5278,Z1320,Z1320⟩,⟨Z2177,Z6382,Z2177,Z2177⟩,⟨(R Z3235 u64 64),(R (R Z7457 u46 46) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,(R (R (R Z4780 u56 56) u78 78) u120 120),Z599,Z599⟩,⟨(R u32 Z1515 32),(R (R Z5547 u56 56) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2409,Z6736,Z2409,Z2409⟩,⟨Z3531,Z7673,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4948 u15 15) u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R (R Z5748 u56 56) u120 120),Z1789,Z1789⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6986 u28 28),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3753,(R Z7822 u64 64),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z922 27),(R (R (R Z5008 u15 15) u56 56) u120 120),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u4 Z1836 4),Z5778,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),(R (R Z7064 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,(R Z4114 u15 15),Z225,Z225⟩,⟨Z1176,(R (R Z5167 u86 86) u109 109),Z1176,Z1176⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u57 Z2952 57),(R Z7304 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4590 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z5328,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2224,(R Z6498 u28 28),Z2224,Z2224⟩,⟨Z3327,(R (R Z7521 u28 28) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z658,(R (R Z4851 u78 78) u109 109),Z658,Z658⟩,⟨Z1568,(R (R Z5659 u56 56) u120 120),Z1568,Z1568⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z6825 u46 46) u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3593,(R (R (R Z7708 u28 28) u46 46) u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z5028 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R (R Z5812 u56 56) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),Z7109,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4240 u56 56) u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5201,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2081 u120 120),Z6210,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7366 u46 46) u110 110),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4678 u56 56) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1473,Z5385,Z1473,Z1473⟩,⟨(R u60 Z2256 60),(R (R Z6614 u46 46) u110 110),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3384,(R Z7594 u111 111),Z3384,Z3384⟩⟩,⟨⟨Z743,(R (R Z4877 u78 78) u109 109),Z743,Z743⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5696,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2585,(R (R Z6870 u46 46) u110 110),Z2585,Z2585⟩,⟨Z3647,(R (R Z7737 u46 46) u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3950,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1036 53),(R Z5064 u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1957,(R (R Z5848 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2846 117),Z7156,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4390 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1294,(R Z5260 u109 109),Z1294,Z1294⟩,⟨Z2136,(R Z6306 u28 28),Z2136,Z2136⟩,⟨Z3197,(R (R Z7430 u46 46) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4750 u15 15) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1503 32),(R (R Z5528 u56 56) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2293 u124 124),(R (R Z6694 u46 46) u110 110),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3456,Z7643,Z3456,Z3456⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4913 u15 15) u86 86) u109 109),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1746,Z5724,Z1746,Z1746⟩,⟨Z2662,Z6934,Z2662,Z2662⟩,⟨Z3719,(R (R (R Z7791 u46 46) u110 110) u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4035 u56 56) u78 78) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1100,(R (R (R Z5134 u56 56) u86 86) u120 120),Z1100,Z1100⟩,⟨Z1998,Z5978,Z1998,Z1998⟩,⟨(R u121 Z2936 121),(R (R (R Z7244 u28 28) u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4518,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1327,Z5284,Z1327,Z1327⟩,⟨(R Z2184 u110 110),(R Z6406 u28 28),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3246,(R Z7471 u111 111),Z3246,Z3246⟩⟩,⟨⟨Z609,(R (R (R Z4795 u56 56) u78 78) u120 120),Z609,Z609⟩,⟨Z1519,Z5557,Z1519,Z1519⟩,⟨Z2418,(R (R Z6760 u46 46) u110 110),Z2418,Z2418⟩,⟨Z3545,(R Z7679 u111 111),Z3545,Z3545⟩⟩,⟨⟨Z859,(R Z4970 u15 15),Z859,Z859⟩,⟨Z1802,Z5755,Z1802,Z1802⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6998 u111 111),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3760,(R (R Z7833 u46 46) u110 110),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R (R Z5013 u15 15) u109 109),Z950,Z950⟩,⟨(R u68 Z1851 68),(R Z5789 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z7077,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z244,(R Z4162 u86 86),Z244,Z244⟩,⟨Z1180,(R Z5172 u86 86),Z1180,Z1180⟩,⟨(R Z2055 u56 56),Z6110,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2956 57),(R (R Z7328 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z450,(R (R Z4608 u56 56) u120 120),Z450,Z450⟩,⟨(R (R Z1441 u91 91) u96 96),Z5362,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2237 u111 111),(R Z6515 u28 28),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3339,(R Z7567 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z666,(R Z4859 u78 78),Z666,Z666⟩,⟨Z1595,(R (R Z5668 u56 56) u120 120),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6830 u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,(R (R (R Z7714 u28 28) u46 46) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5038 u15 15) u56 56) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z5822 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R Z7118 u28 28),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z315,Z4278,Z315,Z315⟩,⟨(R u57 Z1242 57),Z5224,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6226,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7384 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z523,(R (R Z4696 u56 56) u120 120),Z523,Z523⟩,⟨Z1479,(R Z5390 u109 109),Z1479,Z1479⟩,⟨Z2264,(R Z6642 u111 111),Z2264,Z2264⟩,⟨Z3413,(R Z7615 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R Z4885 u56 56) u78 78) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1689 65),(R (R Z5704 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2611,Z2611⟩,⟨Z3677,Z7754,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z3978 u78 78) u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),(R Z5074 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1969,Z5856,Z1969,Z1969⟩,⟨(R u57 Z2916 57),(R (R Z7168 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4406 u56 56) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1311 u28 28),Z5266,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2151,Z6326,Z2151,Z2151⟩,⟨(R Z3207 u110 110),(R Z7436 u28 28),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R Z5534 u109 109),Z1507,Z1507⟩,⟨(R Z2319 u46 46),(R (R Z6705 u64 64) u111 111),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3472,Z7655,Z3472,Z3472⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4919 u15 15) u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1761,(R Z5730 u109 109),Z1761,Z1761⟩,⟨Z2670,(R Z6968 u111 111),Z2670,Z2670⟩,⟨Z3729,Z7806,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4066 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R (R (R Z5144 u56 56) u86 86) u120 120),Z1135,Z1135⟩,⟨Z2007,Z6006,Z2007,Z2007⟩,⟨(R u121 Z2940 121),Z7252,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,(R (R Z4540 u56 56) u120 120),Z387,Z387⟩,⟨Z1331,(R (R Z5294 u56 56) u120 120),Z1331,Z1331⟩,⟨(R Z2188 u110 110),(R (R Z6434 u46 46) u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3261 u111 111),(R Z7480 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4817 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5562 u56 56) u109 109) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2461,Z6781,Z2461,Z2461⟩,⟨Z3563,(R (R Z7686 u64 64) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z882,(R Z4977 u15 15),Z882,Z882⟩,⟨Z1814,(R Z5761 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2724 53),(R (R Z7018 u46 46) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3776,(R (R Z7838 u46 46) u110 110),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31940 ok31940)
