import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 738678303980027936) (lf 90117)) (node (lf 6641602578041397330052) (lf 1134993975837900830) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 17046683748) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 1044956069225103372) (lf 1941707) (lf 1941707))) (node (node (lf 1646737) (lf 981871589245796382) (lf 990899681167441956) (lf 1646737)) (node (lf 97318390292621) (lf 138550008840236) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1022435872735952918) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 972855590743687182) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 1089614) (lf 891816085010497596) (lf 1812127763)) (node (lf 33538661720085) (lf 1008905279289163828) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 124806381420592) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089185) (lf 8560117993903508357140) (lf 2089185) (lf 2089185))) (node (node (lf 85232590957989897410068490) (lf 123151745204252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 138550948364346) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 8559955859918876213260) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 990895282181341206) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3408241) (lf 7231916398394055458848) (lf 1138823)) (node (lf 1035920284480454790) (lf 1144001175227056158) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 1022425976460066828) (lf 14564270279) (lf 14564270279)) (node (lf 892973) (lf 6124994650483552600078) (lf 892973) (lf 892973))) (node (node (lf 42334217805837) (lf 95666437537838) (lf 846767993571999782) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 95664222945326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327403610133) (lf 124809065988122) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852564533) (lf 8559964871516177481748) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283283) (lf 15033491552) (lf 120960775290942) (lf 117110136283283)) (node (lf 134702322458773) (lf 1144016568389681206) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638552) (lf 1022425979681292348) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195149) (lf 999917874464882708) (lf 3195149) (lf 3195149))) (node (node (lf 34636831121431) (lf 126450682937372) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672815) (lf 126457528238156) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 120955674509324) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 828750296124751898) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 3441021) (lf 8560136014899087638560) (lf 1351813)) (node (lf 12416524455) (lf 6862972516317008347180) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 124804099719182) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 120955808727054) (lf 8523735143) (lf 8523735143))) (node (node (lf 81605370651179753903570950) (lf 12080701492) (lf 7305757426680649449520) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 117659421818926) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330671253) (lf 1022425977802244128) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024123) (lf 6936696429023057936404) (lf 1024123) (lf 1024123))) (node (node (lf 7895918115861830975622) (lf 1008893184392282140) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405154423445192728) (lf 819254) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1126020867820241098) (lf 1044959921273897028) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211543) (lf 6493974572352735019030) (lf 3211543) (lf 3211543))) (node (node (lf 122056462221454) (lf 1135030259721961500) (lf 122056462221454) (lf 122056462221454)) (node (lf 4765294659) (lf 14630469710) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 999889286625263628) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 846773490995822618) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335889) (lf 8925921308) (lf 6789194542823244169252) (lf 335889)) (node (lf 11611234443) (lf 9297996777246626889772) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1022424877485293588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 6936723447322287325198) (lf 958563) (lf 958563))) (node (node (lf 139279) (lf 102261292744711) (lf 1044956071641022512) (lf 139279)) (node (lf 1466419) (lf 1144013269854765108) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 124809469263908) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980484317) (lf 747678906165018644) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805780631) (lf 1144009971319816220) (lf 10805780631) (lf 10805780631)) (node (lf 1126003273486450858) (lf 9371900854828492554298) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1135030266232471756) (lf 6124958620587021942796) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3260709) (lf 7969741119849947774998) (lf 3260709) (lf 3260709))) (node (node (lf 12013838499) (lf 6641611579735509680158) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 14362116182) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108541313192) (lf 999900281741705228) (lf 128108541313192) (lf 128108541313192)) (node (lf 3424599) (lf 14898675738) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90119) (lf 3424613) (lf 6494001599448057430048) (lf 90119)) (node (lf 810742502202318980) (lf 8264979101420431556638) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 1022395190134030348) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 6051198666989325418510) (lf 1958091) (lf 1958091))) (node (node (lf 7379454317793767374980) (lf 1134993976576671774) (lf 999917875538624548) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 6862999539014284247086) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 1044959918186889238) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 990899679691046926) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 14228168788) (lf 1044938474622795836) (lf 12013723795)) (node (lf 103916265447603) (lf 126455917625396) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287348821) (lf 138003474677808) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 990895282047123476) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 918836583665713180) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 981896874993238092) (lf 12685058221) (lf 12685058221)) (node (lf 15101321437) (lf 6936651388628737638412) (lf 15101321437) (lf 15101321437)) (node (lf 3424565) (lf 120956345892886) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3359091) (lf 8560081971703559094304) (lf 1335435)) (node (lf 2751782949) (lf 8265123216608507674654) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 124809469067276) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 675618013592076302) (lf 8389501005) (lf 8389501005))) (node (node (lf 95117487743115) (lf 837765192095219719) (lf 122056931262502) (lf 95117487743115)) (node (lf 1433647) (lf 8264979110216524578862) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 16846143514) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443416757) (lf 792714901499101204) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 1106020) (lf 8560181070686570725444) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 119852807864374) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1044959920737026108) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 1044957169273602068) (lf 3162383) (lf 3162383))) (node (node (lf 34636696870927) (lf 116554944118812) (lf 34636696870927) (lf 34636696870927)) (node (lf 11732696719070832476190) (lf 981901273039798350) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 107598678076773038304280644) (lf 6493974566855176880140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 120957016735770) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3359103) (lf 1044923081460006944) (lf 319495)) (node (lf 15637749925) (lf 810742496161595436) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 124809334865934) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087))) (node (node (lf 96216999387275) (lf 8926117942) (lf 8560136023695180660784) (lf 96216999387275)) (node (lf 1071953480082866342) (lf 123156980039726) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8117540287063797563540) (lf 124809469231136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072827) (lf 990879888884105236) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 1144001175226662940) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 17046683702) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 138003609075782) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326231) (lf 7305631311597431685142) (lf 3326231) (lf 3326231))) (node (node (lf 10625473221738958618640) (lf 15435874332) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13624729795) (lf 15435874382) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 999890386136907788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162439) (lf 122057602236442) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598057) (lf 116557158711324) (lf 8560081973902582349860) (lf 598057)) (node (lf 12550758563) (lf 981879282807193644) (lf 12550758563) (lf 12550758563)) (node (lf 5302181903) (lf 124809469132820) (lf 5302181903) (lf 5302181903)) (node (lf 974947) (lf 8560036925811680657422) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 112159246368844) (lf 999902483717783608) (lf 3288604689)) (node (lf 3557187603) (lf 102266661453876) (lf 3557187603) (lf 3557187603)) (node (lf 119311441649815) (lf 1022418281623388198) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 6936768486617095995412) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 954862082686615580) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 8265123232001670463546) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 5903624713299868942348) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260711) (lf 6936768487716607623190) (lf 3260711) (lf 3260711))) (node (node (lf 8338730055520019054755) (lf 810734797969588254) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954873085387358340) (lf 123159932829786) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893003) (lf 999902480764993548) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 120959567183898) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 7305658338692754096160) (lf 155659)) (node (lf 88858040197222780681601030) (lf 918821190637289502) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 1022405085738827788) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 6936642382528994508814) (lf 2056395) (lf 2056395))) (node (node (lf 1812062219) (lf 783720896249823239) (lf 6789194543922755797030) (lf 1812062219)) (node (lf 130304812916909) (lf 9297969756748374245422) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698602707) (lf 124806381305882) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 990910674807488526) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 14362402902) (lf 999907981544439868) (lf 29139004465171)) (node (lf 103915996995733) (lf 102259816349750) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691792317210304249880) (lf 1022420481854636088) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3514795) (lf 122055723302932) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477269) (lf 12482723868) (lf 33537319477269) (lf 33537319477269)) (node (lf 1135011022429913260) (lf 1135019264605536332) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101321377) (lf 8559964867118130970636) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 990910675344359446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3539315) (lf 7969822190140798730272) (lf 1597603)) (node (lf 3288670245) (lf 123155906297886) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 1022399588314824718) (lf 6107537483) (lf 6107537483)) (node (lf 16980484269) (lf 8559964868217642598414) (lf 16980484269) (lf 16980484269))) (node (node (lf 774698310208405636) (lf 11678031918) (lf 122060555993126) (lf 774698310208405636)) (node (lf 34637770711055) (lf 9371783754641110941742) (lf 34637770711055) (lf 34637770711055)) (node (lf 117112149942421) (lf 1022408385615937568) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 972858889278275604) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447049751) (lf 15435874311) (lf 1044956072983199812) (lf 47832447049751)) (node (lf 34638441930775) (lf 14227767350) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558312547386998810) (lf 14898978878) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326223) (lf 846759197344481302) (lf 3326223) (lf 3326223))) (node (node (lf 122606352326807) (lf 1144030862041055260) (lf 122606352326807) (lf 122606352326807)) (node (lf 12685025441) (lf 981902372551442510) (lf 12685025441) (lf 12685025441)) (node (lf 57731273252903) (lf 7969714092754625363980) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309885) (lf 846766893925957658) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1368199) (lf 3473791) (lf 999907979665391648) (lf 1368199)) (node (lf 8560118009301034123428) (lf 837764092583657516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629957) (lf 1022405086275698708) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 7969714093854136991758) (lf 17114718383) (lf 17114718383))) (node (node (lf 711647915559436422) (lf 1089590) (lf 1044931877553029168) (lf 711647915559436422)) (node (lf 1071952929991475342) (lf 9371981913024715604014) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834291348) (lf 1022408385884373028) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2072701) (lf 6789140490831622602772) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 1008900880973791260) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 963872580610670650) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928845) (lf 124809469689944) (lf 123709890928845) (lf 123709890928845)) (node (lf 3408159) (lf 8560009908611962896406) (lf 3408159) (lf 3408159))) (node (node (lf 10805829785) (lf 6641602572536254922782) (lf 10805829785) (lf 10805829785)) (node (lf 55531042054213) (lf 119860995244116) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274597) (lf 7231916387398939181068) (lf 7047274597) (lf 7047274597)) (node (lf 3342663) (lf 122058139172890) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384583) (lf 229383) (lf 846766894060372004) (lf 1384583)) (node (lf 33538393350181) (lf 963864884968865836) (lf 33538393350181) (lf 33538393350181)) (node (lf 647245) (lf 1022405086409916438) (lf 647245) (lf 647245)) (node (lf 811059) (lf 990888684574605326) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 112159112331340) (lf 999906881764360248) (lf 10805715087)) (node (lf 12148170899) (lf 981883680853704756) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1022425978204897318) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832075838) (lf 990888684977258516) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14564139161) (lf 12080021532) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860061) (lf 1008908577824047162) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612319) (lf 6789068428839538032652) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457325) (lf 999895884366217238) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 98966650126366) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 139652607492186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 1044912086343729164) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 1044953867785797658) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 8560036935707285307424) (lf 548899)) (node (lf 127005338443943) (lf 981871586225799198) (lf 127005338443943) (lf 127005338443943)) (node (lf 729161) (lf 1022418279878557708) (lf 729161) (lf 729161)) (node (lf 1941613) (lf 999880490666328078) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 11543814188) (lf 8560081975002093977638) (lf 11476787339)) (node (lf 130303739076749) (lf 95662746550318) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 6644285466) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 5903633724897170210836) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980732527781374738436) (lf 123154362826848) (lf 1044956072446328892) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 1008908577555300406) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493385) (lf 1022435875017654328) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 990900779605344276) (lf 3227913) (lf 3227913))) (node (node (lf 18144022454295) (lf 1135019264605519900) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576082975) (lf 119860458373196) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101272225) (lf 828739301008424972) (lf 15101272225) (lf 15101272225)) (node (lf 3277113) (lf 1044957169407819798) (lf 3277113) (lf 3277113)))) (node (node (node (lf 303109) (lf 3219847) (lf 846764695037116448) (lf 303109)) (node (lf 7046832169) (lf 138549069316126) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 1022408384407977998) (lf 13758980291) (lf 13758980291)) (node (lf 909415) (lf 828740400520052750) (lf 909415) (lf 909415))) (node (node (lf 1171471) (lf 954862085975212084) (lf 999900284157624368) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 1008901980485697582) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 1022420480244023328) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 6051252713483388846100) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 783713199668314140) (lf 1044956073117417542) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855638) (lf 14630469686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 1022435875822960708) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277077) (lf 120956345597974) (lf 3277077) (lf 3277077))) (node (node (lf 999887088878010510) (lf 14630469660) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1515697) (lf 14362001486) (lf 1515697) (lf 1515697)) (node (lf 108203214782563297027211302) (lf 6493992581253686394892) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 91263626166298) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204807) (lf 94566925828124) (lf 8560262115688654241824) (lf 204807)) (node (lf 3959808043) (lf 837764093925867564) (lf 3959808043) (lf 3959808043)) (node (lf 1062970472097464516) (lf 1130500273425743892) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 892977) (lf 738668408375377934) (lf 892977) (lf 892977))) (node (node (lf 1187857) (lf 102263641718842) (lf 999907980739133488) (lf 1187857)) (node (lf 11879702701) (lf 837768490630168628) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713788950) (lf 1022424878559035428) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436586065690684) (lf 990882087907393556) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3825475609) (lf 95661135872028) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648939) (lf 1135009369000886330) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197329612) (lf 127558584336488) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3277089) (lf 999889287296352278) (lf 3277089) (lf 3277089))) (node (node (lf 1008894837821472912) (lf 7822194193255813709854) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681115941660810297348) (lf 138552693194836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638249672) (lf 8560081960708442816524) (lf 15638249672) (lf 15638249672)) (node (lf 3244369) (lf 122058407641114) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384581) (lf 918821194462494750) (lf 8560136017098110894116) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 123156845821996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 794701) (lf 1022420479572934678) (lf 794701) (lf 794701)) (node (lf 2056437) (lf 846754799432466446) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 123154362794062) (lf 122060556140600) (lf 11879587985)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1044959919260631078) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114718431) (lf 828743699457835028) (lf 17114718431) (lf 17114718431))) (node (node (lf 50031738724379) (lf 5234933788) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570745373) (lf 12483067962) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194654) (lf 7305577262904345001996) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3440943) (lf 990893083158052886) (lf 3440943) (lf 3440943))) (node (node (lf 88255274414894044227608580) (lf 963857187447685150) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118210990497987) (lf 138553498501216) (lf 118210990497987) (lf 118210990497987)) (node (lf 109412288176133264657432618) (lf 8560181039900245147660) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539291) (lf 6125057710773940551712) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 990882088712699936) (lf 155653)) (node (lf 774711505958748292) (lf 7527109338470707314718) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466154191170060422) (lf 138553901154406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 1044957168736731148) (lf 1941675) (lf 1941675))) (node (node (lf 1384601) (lf 1008893184392282119) (lf 999906880422182948) (lf 1384601)) (node (lf 103915460059301) (lf 139649520484396) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167571) (lf 124809334931478) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 120955809021966) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 638983) (lf 972880879511126076) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 123157382692916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 1022424879364341808) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072801) (lf 846758097967349780) (lf 2072801) (lf 2072801))) (node (node (lf 18143888236565) (lf 442396) (lf 18143888236565) (lf 18143888236565)) (node (lf 16980091067) (lf 139650460008506) (lf 16980091067) (lf 16980091067)) (node (lf 6510288929) (lf 5903633720499123699724) (lf 6510288929) (lf 6510288929)) (node (lf 3260721) (lf 999902481436082198) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204359) (lf 3441009) (lf 7969786161343779700768) (lf 1204359)) (node (lf 1035923583082487942) (lf 116558836432926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012103) (lf 1022435872064864268) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 6493929531958414721038) (lf 8389501029) (lf 8389501029))) (node (node (lf 80999653353768227677749252) (lf 95661135872007) (lf 990895283255083046) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 11677384750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486623764) (lf 15235514394) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 720657306387431444) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136316053) (lf 819205) (lf 122060286918718) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 112155421147190) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 977398781112287384) (lf 1022435875286089788) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244301) (lf 8560262109091584475156) (lf 3244301) (lf 3244301))) (node (node (lf 34636831121423) (lf 639004) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216672799) (lf 138552156323916) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859779) (lf 122055186137100) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 846764694902669338) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1613957) (lf 3473789) (lf 972865486348337184) (lf 1613957)) (node (lf 15637749927) (lf 95669054717996) (lf 15637749927) (lf 15637749927)) (node (lf 981896882577490058) (lf 1022424877082640398) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927759) (lf 122055320354830) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723237347941498886) (lf 102263507337270) (lf 7969840213335401267248) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 119858445107246) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 1022435873407041568) (lf 134705007206549) (lf 134705007206549)) (node (lf 1040507) (lf 720657308400746516) (lf 1040507) (lf 1040507))) (node (node (lf 963853893275631750) (lf 1035914782559158300) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1405154423310975000) (lf 15435874358) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1126021967331868874) (lf 1022435875957178438) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227927) (lf 6789122477532624715798) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 819228) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1144034160575987790) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8560027917512914272268) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260741) (lf 96761184387098) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598033) (lf 3624108039) (lf 6936768495413189017636) (lf 598033)) (node (lf 11745452195) (lf 9371783753541599313964) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472097415308) (lf 1022425976996937748) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 958547) (lf 7305658328797149446158) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 12483338298) (lf 1044957171152650288) (lf 2214731789)) (node (lf 3691421747) (lf 837768491972378676) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 138003608797220) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980484285) (lf 999890386673778708) (lf 16980484285) (lf 16980484285))) (node (node (lf 12416393367) (lf 98959670804508) (lf 12416393367) (lf 12416393367)) (node (lf 137451504287914) (lf 8043744288718243676218) (lf 137451504287914) (lf 137451504287914)) (node (lf 123710025195735) (lf 6493893502061884063756) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309861) (lf 990883187553255446) (lf 3309861) (lf 3309861))) (node (node (lf 11476983971) (lf 783713200205316126) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 126458199326806) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638003880) (lf 846753699920838668) (lf 15638003880) (lf 15638003880)) (node (lf 3178841) (lf 127550328651802) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155655) (lf 3457381) (lf 6789149504627947126816) (lf 155655)) (node (lf 1368103) (lf 102265185058846) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1022398488668962828) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 6124985643284297842702) (lf 1958059) (lf 1958059))) (node (node (lf 1138699) (lf 1144001175697211422) (lf 122060555976740) (lf 1138699)) (node (lf 97318390243469) (lf 810743595673223214) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 124805307432986) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 990900779202691086) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 1008923973335646294) (lf 990899682778054716) (lf 14161207443)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 103971162662587912732344344) (lf 124809469362224) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3416479) (lf 999902481301864468) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 981886979388424220) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091061) (lf 112156897558604) (lf 16980091061) (lf 16980091061)) (node (lf 123710025212065) (lf 675616914080448524) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473717) (lf 122055857520662) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3391859) (lf 6936804522011184791584) (lf 1597579)) (node (lf 3288670247) (lf 119857371365406) (lf 3288670247) (lf 3288670247)) (node (lf 1044953874296258756) (lf 138003608600588) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389500973) (lf 7969669057857863204878) (lf 8389500973) (lf 8389500973))) (node (node (lf 112709673787531) (lf 918829990421299246) (lf 999906880556400678) (lf 112709673787531)) (node (lf 34637904994343) (lf 837765194913890350) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307530389) (lf 127558583386138) (lf 119311307530389) (lf 119311307530389)) (node (lf 138554908508340) (lf 828743699054936084) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 954862087049461892) (lf 139646433263623) (lf 999917877686108228) (lf 954862087049461892)) (node (lf 9002857884217955877012) (lf 6711525430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 50033349713947) (lf 124807723647038) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 720658405899059222) (lf 3211535) (lf 3211535))) (node (node (lf 34636696838159) (lf 1035944469373550620) (lf 34636696838159) (lf 34636696838159)) (node (lf 11732696719070564040734) (lf 14227767374) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 107598678076773038304280612) (lf 6789122472035066576908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195197) (lf 122056528363546) (lf 3195197) (lf 3195197)))) (node (node (node (lf 581639) (lf 3383707) (lf 990899680899006496) (lf 581639)) (node (lf 12416589993) (lf 98967589650476) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849541) (lf 1044959917650018318) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 6789122473134578204686) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938927759) (lf 9060335670) (lf 972874282441359408) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 9371954891426951331886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002018649834406036) (lf 138003608764448) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089211) (lf 999887088138846228) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 810742494416699420) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399019) (lf 918836583800078394) (lf 34638710399019) (lf 34638710399019)) (node (lf 121510733455565) (lf 1044959921408114758) (lf 121510733455565) (lf 121510733455565)) (node (lf 3162395) (lf 7969714098252183502870) (lf 3162395) (lf 3162395))) (node (node (lf 87046200935750735069642768) (lf 16912449564) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 16912449614) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 6789194529629104635916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211591) (lf 846777889042399258) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014184452) (lf 123151744991239) (lf 828752495550857252) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 11543363628) (lf 12550758539) (lf 12550758539)) (node (lf 43435743043599) (lf 138003608666132) (lf 43435743043599) (lf 43435743043599)) (node (lf 974931) (lf 6936768483318561112078) (lf 974931) (lf 974931))) (node (node (lf 270353) (lf 963882479369502796) (lf 8560136028093227171896) (lf 270353)) (node (lf 3959873587) (lf 9297996781644673400884) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1022420480646676518) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884832141422) (lf 792714902438805524) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563877013) (lf 1008905279020367900) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162911) (lf 6051198665889813790732) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309863) (lf 792716001950433302) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 810734799580200990) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 14630551642) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 892971) (lf 8560136003903971360780) (lf 892971) (lf 892971)) (node (lf 3293529) (lf 122059078811674) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 7969741125347505913888) (lf 286731)) (node (lf 88859811084653856798556166) (lf 112160789856286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 598085) (lf 1022407284762116108) (lf 598085) (lf 598085)) (node (lf 2056363) (lf 666610814337318926) (lf 2056363) (lf 2056363))) (node (node (lf 9597722763) (lf 810742499852582956) (lf 6936768496512700645414) (lf 9597722763)) (node (lf 130304007577741) (lf 9371756733043346669614) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 138000520839194) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 999917874062229518) (lf 1728691) (lf 1728691))) (node (node (lf 29139004497941) (lf 119853479051271) (lf 990910677894496316) (lf 29139004497941)) (node (lf 99517816152213) (lf 954865381221548086) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 124806918291512) (lf 123709622509781) (lf 123709622509781)) (node (lf 3383707) (lf 1044916484390240276) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477261) (lf 1135009369000722460) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638576148527) (lf 116561923440716) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305049) (lf 720652908340920332) (lf 15101305049) (lf 15101305049)) (node (lf 3178809) (lf 999917874599100438) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 990893083829141536) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 9371954882630858309662) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 124804099424270) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 720654007852548110) (lf 15906480301) (lf 15906480301))) (node (node (lf 918813498284261508) (lf 1144009971319816199) (lf 6936804530807277813808) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 918829986730311726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237829) (lf 1022413883174158368) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523800631) (lf 120956211380244) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 16912523388) (lf 990910678565584966) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 981902372551442486) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388194831515674) (lf 16846143550) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178773) (lf 82467533045782) (lf 3178773) (lf 3178773))) (node (node (lf 122606352326799) (lf 14362001436) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548465) (lf 1008923970718318670) (lf 1548465) (lf 1548465)) (node (lf 108203214782563847118798918) (lf 990879888347234316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162431) (lf 120957285203994) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1630343) (lf 3506559) (lf 8560181050895361425440) (lf 1630343)) (node (lf 1400875) (lf 94563234922540) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1022407285298987028) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017630382) (lf 990879888481452046) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 783705509597364358) (lf 442375) (lf 7969876242132420296752) (lf 783705509597364358)) (node (lf 1450033) (lf 138550143057966) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1022413883442593828) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 6936714443421567451156) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797333) (lf 11543085084) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550600218) (lf 1008908577555464250) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218709) (lf 138003609223256) (lf 139103322218709) (lf 139103322218709)) (node (lf 3178785) (lf 6789140491931134230550) (lf 3178785) (lf 3178785))) (node (node (lf 10805829777) (lf 774706000950558750) (lf 10805829777) (lf 10805829777)) (node (lf 55531042086981) (lf 123159530176596) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274537) (lf 7969786150348663422988) (lf 7047274537) (lf 7047274537)) (node (lf 3440973) (lf 103358254252058) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646727) (lf 1105948) (lf 7969840206738331500580) (lf 1646727)) (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510207049) (lf 1022408384944848918) (lf 6510207049) (lf 6510207049)) (node (lf 679987) (lf 999895883829346318) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 13691297868) (lf 999907981276004408) (lf 11879456911)) (node (lf 12550824099) (lf 12080234548) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 1022435873809694758) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093884496544902529086) (lf 999895884231999508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7969822190145161576596) (lf 1135006070465789980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661785629) (lf 123157785346106) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579551) (lf 6936642381429482881036) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522861) (lf 8560081966206000955414) (lf 3522861) (lf 3522861))) (node (node (lf 88253503491431971867082756) (lf 9297969747952281223198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 15033204832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 990899679556829196) (lf 811083) (lf 811083)) (node (lf 3440987) (lf 14899970074) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 6789194540624220913696) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1008893184392675358) (lf 127005338427555) (lf 127005338427555)) (node (lf 860233) (lf 1022420478901846028) (lf 860233) (lf 860233)) (node (lf 893029) (lf 8559955861018387841038) (lf 893029) (lf 893029))) (node (node (lf 13624270987) (lf 1135001673023848492) (lf 6936804525309719674918) (lf 13624270987)) (node (lf 130304812884109) (lf 954858784151748654) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 15234220058) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 6789077440436839301140) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 1035951066443415559) (lf 1044957171957956668) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 102261292744758) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622493337) (lf 124809335210040) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260681) (lf 999907978860085268) (lf 3260681) (lf 3260681))) (node (node (lf 18144022454287) (lf 1144026463994478620) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705583) (lf 123158993305676) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764448) (lf 846753699786342412) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309881) (lf 738678302235164698) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3375485) (lf 7969840204539308245024) (lf 565253)) (node (lf 7046897705) (lf 139648580960286) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 1022413881966198798) (lf 14698520779) (lf 14698520779)) (node (lf 1040495) (lf 846754799297970190) (lf 1040495) (lf 1040495))) (node (node (lf 43432789811215) (lf 12080021509) (lf 8560118009296671146032) (lf 43432789811215)) (node (lf 91277957943849737030778894) (lf 1035923578652573742) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307415701) (lf 124805307678752) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 6125039689778361270292) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171548823) (lf 86865042718748) (lf 122060556402776) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 1135026961187029046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 124809335308356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293461) (lf 122055857225750) (lf 3293461) (lf 3293461))) (node (node (lf 122056529404054) (lf 1135026961187029020) (lf 122056529404054) (lf 122056529404054)) (node (lf 1515681) (lf 1135024762163740750) (lf 1515681) (lf 1515681)) (node (lf 131407277777095) (lf 6936714439023520940044) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 120957419438106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335879) (lf 98964972404764) (lf 122060555943968) (lf 335879)) (node (lf 11745468587) (lf 8043618180232095678508) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 1022418280415428628) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 860209) (lf 7305649321597894688782) (lf 860209) (lf 860209))) (node (node (lf 1140973581) (lf 954865384510095418) (lf 990910677089189936) (lf 1140973581)) (node (lf 11879686313) (lf 98961281433652) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419007622332438) (lf 1022425978070679588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14020088513050675347516) (lf 999889287162134548) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972959257) (lf 95662746484764) (lf 5972959257) (lf 5972959257)) (node (lf 1126003273486450858) (lf 954865382295502906) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1135030266232520916) (lf 127558584352872) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3178789) (lf 8560027923010472411158) (lf 3178789) (lf 3178789))) (node (node (lf 2617548835) (lf 7895981169550786134046) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 139652204838996) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638249640) (lf 6936804511016068513804) (lf 15638249640) (lf 15638249640)) (node (lf 3342673) (lf 1044938474622779418) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646725) (lf 86870478929950) (lf 120957285416996) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 9298167914032467279916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 794697) (lf 124804636590102) (lf 794697) (lf 794697)) (node (lf 2007267) (lf 990895281644470286) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 9060515918) (lf 1044956072177893432) (lf 1204243)) (node (lf 33538930286629) (lf 117659824472116) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 1022418282294476848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1148555360443678942) (lf 7969822183543728963604) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 50031738740763) (lf 116553870131228) (lf 50031738740763) (lf 50031738740763)) (node (lf 11658900734477227950124) (lf 1135009369001066554) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1144037465621479582) (lf 7969660049559096819724) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457327) (lf 999900282412793878) (lf 3457327) (lf 3457327))) (node (node (lf 99517145063587) (lf 981871586225602590) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 139653010145376) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 990910674673270796) (lf 1958125) (lf 1958125)) (node (lf 3318163) (lf 6493992592248802672672) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 999889287967440928) (lf 286725)) (node (lf 810740302977712260) (lf 837756397344473118) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1035945575462789254) (lf 139653412798566) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958115) (lf 666610811921399822) (lf 1958115) (lf 1958115))) (node (node (lf 1646745) (lf 1035914784774340638) (lf 999907979933827108) (lf 1646745)) (node (lf 95119232770189) (lf 9372080991117006307372) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 124809469149206) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 122055320649742) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1105998) (lf 120958896029756) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 9298167918430513791028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1022435874480783408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17047716064) (lf 7231970434992514236436) (lf 17047716064) (lf 17047716064))) (node (node (lf 18143888236557) (lf 138546787041308) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021045) (lf 9372080998813587701818) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769312) (lf 6124994649384040972300) (lf 193520556769312) (lf 193520556769312)) (node (lf 3309873) (lf 8560136009401529499670) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3457393) (lf 990888685782564896) (lf 1597575)) (node (lf 1035923583015338118) (lf 8043744273325080887326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 124809334849548) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 6789077437138304417806) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 95666571755566) (lf 999902482509824038) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 1135002771930923054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308434414017740820) (lf 16846127130) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549845) (lf 738671705165348884) (lf 16980549845) (lf 16980549845))) (node (node (lf 810731505810817156) (lf 1089636) (lf 14899970110) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 13690830902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 124809335242812) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260685) (lf 122060555845652) (lf 3260685) (lf 3260685))) (node (node (lf 17044242358287) (lf 138546787237916) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216607263) (lf 139651667968076) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859747) (lf 1044912086343434252) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 87965091233818) (lf 3473723) (lf 3473723)))) (node (node (node (lf 122887) (lf 3506557) (lf 120957016981536) (lf 122887)) (node (lf 11879653541) (lf 9371729710346070769708) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1022425976594284558) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 1044913185855062030) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723245044590043142) (lf 102258474139655) (lf 990895283926171696) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 9371927869829187059758) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 124809335013408) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007707) (lf 7231844334202947633172) (lf 1007707) (lf 1007707))) (node (node (lf 963857191877664902) (lf 10603446300) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622761) (lf 1135033558256894006) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 124809335324742) (lf 123709890978005) (lf 123709890978005)) (node (lf 3277079) (lf 6936696430122569564182) (lf 3277079) (lf 3277079))) (node (node (lf 53328528793629) (lf 138546787418140) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 15033172046) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 747674508118507532) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293509) (lf 972874282441244698) (lf 3293509) (lf 3293509)))) (node (node (node (lf 335897) (lf 112159112134684) (lf 990888686051000356) (lf 335897)) (node (lf 12550791339) (lf 112161729380396) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 1022435872601735188) (lf 5302214727) (lf 5302214727)) (node (lf 958515) (lf 990883187016384526) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 1144016568389681159) (lf 846777889176649784) (lf 3288473613)) (node (lf 3959857203) (lf 8043618184630142189620) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 1044959919126413348) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980353213) (lf 8560036929110215540756) (lf 16980353213) (lf 16980353213))) (node (node (lf 14563877015) (lf 837768490630152220) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (node (lf 140202833862875) (lf 639588117061419020) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162407) (lf 999890386807996438) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 8264925058224903012382) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 138552827412566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909421) (lf 7969840193544191967244) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 120959432949786) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286727) (lf 3359079) (lf 747685503234785312) (lf 286727)) (node (lf 30239724216359) (lf 9297996769550045495326) (lf 30239724216359) (lf 30239724216359)) (node (lf 598087) (lf 1022399588180606988) (lf 598087) (lf 598087)) (node (lf 1859787) (lf 6493920524759159963662) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 1144001175831429150) (lf 1044956070835716132) (lf 1006739467)) (node (lf 130304007577765) (lf 8264952088618760306734) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916739) (lf 124805575901210) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 999907978457432078) (lf 2056371) (lf 2056371))) (node (node (lf 945853788350218387) (lf 14362001413) (lf 999906882032795708) (lf 945853788350218387)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691760790363645214744) (lf 1044959919931719728) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3449251) (lf 8560136008302017871892) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025421) (lf 1008908577555300380) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091053) (lf 1035940071326990412) (lf 16980091053) (lf 16980091053)) (node (lf 15101321433) (lf 990874390789013516) (lf 15101321433) (lf 15101321433)) (node (lf 3522869) (lf 1044917583901868054) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3424627) (lf 828750296527601696) (lf 1335443)) (node (lf 3825541159) (lf 9298140884738121613342) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1044959917515800588) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 990874390923231246) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835723) (lf 95666571952174) (lf 999907980068044838) (lf 112711552835723)) (node (lf 26941189316623) (lf 102266258800686) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785989) (lf 1022407286104293408) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 846758097832853524) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813060) (lf 15435874309) (lf 8560262135479863541828) (lf 954862087250813060)) (node (lf 9002857885867424645268) (lf 639030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558312547387064394) (lf 124809065988158) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244303) (lf 747680004065935382) (lf 3244303) (lf 3244303))) (node (node (lf 10551816850933027127310) (lf 14227767324) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12685090977) (lf 1135023662652096590) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076771388835266596) (lf 6936696424625011425292) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244349) (lf 1044923081459761178) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1171591) (lf 3408255) (lf 8560172043696106668064) (lf 1171591)) (node (lf 15637815465) (lf 9297969755648862617644) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 1022399588717477908) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 6936696425724523053070) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911371) (lf 116557158711350) (lf 120958090723376) (lf 96217938911371)) (node (lf 1071953480082866318) (lf 11677761582) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9002984002601856041108) (lf 1044959918857977888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056411) (lf 8560009907512451268628) (lf 2056411) (lf 2056411))) (node (node (lf 2214797335) (lf 94561624227868) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 8265060181606887161914) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103053766869) (lf 124809335472216) (lf 139103053766869) (lf 139103053766869)) (node (lf 3195163) (lf 990879889018322966) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884619280) (lf 17046683676) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8338874188302428700867) (lf 17046683726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 6936768482219049484300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 101159230963738) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 229381) (lf 990893084097576996) (lf 1187975)) (node (lf 6862972516324592599178) (lf 1135001672419491884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231113) (lf 1044959918052671508) (lf 5302231113) (lf 5302231113)) (node (lf 974899) (lf 792711603903922190) (lf 974899) (lf 974899))) (node (node (lf 401425) (lf 963882479503720524) (lf 120958627594296) (lf 401425)) (node (lf 12550840499) (lf 9371783757939645825076) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 124805710331942) (lf 122609976631495) (lf 122609976631495)) (node (lf 14093884496544902529086) (lf 7231916391796985692180) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 98962757812252) (lf 12416458905) (lf 12416458905)) (node (lf 33539064438813) (lf 9298140900131284402234) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612375) (lf 6124985642184786214924) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375405) (lf 7231916392896497319958) (lf 3375405) (lf 3375405))) (node (node (lf 29140078338083) (lf 7896017198347805163550) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 126458467762266) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 120955674804236) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 120960775290906) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 990883188224344096) (lf 548875)) (node (lf 88859811120682653817520134) (lf 9298077834343338311710) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 1022408384273760268) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 7231790287708884205582) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 94566925910060) (lf 990888686185218086) (lf 11476770955)) (node (lf 103915460010125) (lf 837765192095285294) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134419) (lf 124806918242330) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 122060555796494) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 14630821978) (lf 999917877149237308) (lf 46732801187861)) (node (lf 103916265447589) (lf 963872580610506806) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441764553) (lf 1022424879901212728) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178761) (lf 7305793440084505690132) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 1144016568389681180) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148511) (lf 8043744298613848326220) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709890961569) (lf 747674506507796492) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211577) (lf 122060555862038) (lf 3211577) (lf 3211577)))) (node (node (node (lf 106501) (lf 3449251) (lf 999900283083882528) (lf 106501)) (node (lf 7046766629) (lf 10604019742) (lf 7046766629) (lf 7046766629)) (node (lf 6107521091) (lf 1022405085873045518) (lf 6107521091) (lf 6107521091)) (node (lf 138554371571884) (lf 747675606019424270) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 918828891447050372) (lf 98964972421172) (lf 828759092620623920) (lf 918828891447050372)) (node (lf 91277957880799342247591950) (lf 8265060175009817395246) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 134705007239381) (lf 1130500274231050272) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986798679) (lf 122055723008020) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 16912539772) (lf 999917877820325958) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 14362001462) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350227) (lf 127558583386174) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195157) (lf 891795194289274902) (lf 3195157) (lf 3195157))) (node (node (lf 122606218043535) (lf 1144031961552699420) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548449) (lf 117654455763022) (lf 1548449) (lf 1548449)) (node (lf 108203214782563847118798886) (lf 999887087601975308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 122056796831770) (lf 3244351) (lf 3244351)))) (node (node (node (lf 57349) (lf 3539327) (lf 990910676015448096) (lf 57349)) (node (lf 3154485291) (lf 11543167020) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1022408384810631188) (lf 130305886822541) (lf 130305886822541)) (node (lf 909361) (lf 999887087736193038) (lf 909361) (lf 909361))) (node (node (lf 783713206245908614) (lf 139646432886791) (lf 990899681972748336) (lf 783713206245908614)) (node (lf 3288719405) (lf 139649654702126) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 1022418281489170468) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 738671706910261268) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410069) (lf 1135001672419213340) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 102261292908602) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103322218701) (lf 1044959922616074328) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211553) (lf 6936714444521079078934) (lf 3211553) (lf 3211553))) (node (node (lf 15100813471) (lf 6862963501421172195358) (lf 15100813471) (lf 15100813471)) (node (lf 97926090784102505085681668) (lf 14227898452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258153) (lf 990888684440387596) (lf 7047258153) (lf 7047258153)) (node (lf 3457357) (lf 972880879511109658) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187973) (lf 139646432673799) (lf 990895283120865316) (lf 1187973)) (node (lf 33538393350157) (lf 9298122878036193493036) (lf 33538393350157) (lf 33538393350157)) (node (lf 647241) (lf 1022413882503069718) (lf 647241) (lf 647241)) (node (lf 111830139851395718072385586) (lf 6936804512115580141582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 1135019265209892940) (lf 990910677626060856) (lf 10805715085)) (node (lf 12550824083) (lf 1135006070466002996) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 124809335062566) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783983) (lf 8560081965106489327636) (lf 17114783983) (lf 17114783983))) (node (node (lf 32437673631771) (lf 102258474139676) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 9298167921729048674362) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144037465621479638) (lf 666609714825691148) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3359023) (lf 6936804516513626652694) (lf 3359023) (lf 3359023))) (node (node (lf 88255274378863047984037892) (lf 837756396002263070) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1135030259721994336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 8560172032700990390284) (lf 811051) (lf 811051)) (node (lf 3473755) (lf 127558113624090) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 6936768493214165762080) (lf 1204357)) (node (lf 783718705347707014) (lf 10603839518) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159881) (lf 124803965501452) (lf 7047159881) (lf 7047159881)) (node (lf 1024109) (lf 675618011176157198) (lf 1024109) (lf 1024109))) (node (node (lf 909820592747806859) (lf 1144008871808172039) (lf 990893084231794726) (lf 909820592747806859)) (node (lf 6936768500368374268044) (lf 981880382318624814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972369429) (lf 124807723647002) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566517) (lf 6936651393026784149524) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840616371656237060) (lf 1035951068658057312) (lf 122058944577598) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 12482723894) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905638600) (lf 1044959920468590648) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3293449) (lf 8560181044298291658772) (lf 3293449) (lf 3293449))) (node (node (lf 34636831121435) (lf 116553870327836) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705567) (lf 13691027532) (lf 69823216705567) (lf 69823216705567)) (node (lf 827491) (lf 76969974906892) (lf 827491) (lf 827491)) (node (lf 3326265) (lf 747685501624123418) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1155205) (lf 3391869) (lf 990895282852429856) (lf 1155205)) (node (lf 11342766245) (lf 6641611587432091074604) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 1022418280012775438) (lf 13758980235) (lf 13758980235)) (node (lf 909391) (lf 78069486534670) (lf 909391) (lf 909391))) (node (node (lf 43433863667727) (lf 12080685108) (lf 846773491130138672) (lf 43433863667727)) (node (lf 97318524510351) (lf 11677581358) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704738771093) (lf 1022424878290599968) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783959) (lf 6493974571253223391252) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 837756396002066460) (lf 1044956074325377112) (lf 118208171532435)) (node (lf 1515577) (lf 15033172022) (lf 1515577) (lf 1515577)) (node (lf 1126021967399051474) (lf 124809469526084) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326229) (lf 1044917583901573142) (lf 3326229) (lf 3326229))) (node (node (lf 122056529404046) (lf 1144034160575987740) (lf 122056529404046) (lf 122056529404046)) (node (lf 1450145) (lf 119853479051342) (lf 1450145) (lf 1450145)) (node (lf 131407277777063) (lf 7231862344203410636812) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178821) (lf 122056931065882) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598023) (lf 98959536390151) (lf 1044956070567280672) (lf 598023)) (node (lf 11611234467) (lf 8264979109117012951084) (lf 11611234467) (lf 11611234467)) (node (lf 1062962225558880396) (lf 1022420479438716948) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657385143260479536) (lf 990882087504740366) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 2214731791) (lf 963872583899070522) (lf 999917876343930928) (lf 2214731791)) (node (lf 11879686289) (lf 1008905279020384308) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 1022435873675477028) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549853) (lf 8560027921910960783380) (lf 16980549853) (lf 16980549853))) (node (node (lf 5973155865) (lf 11677319196) (lf 5973155865) (lf 5973155865)) (node (lf 137451571470514) (lf 116560715481146) (lf 137451571470514) (lf 137451571470514)) (node (lf 1135030266232520908) (lf 639588114645499916) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195173) (lf 6936723451720333836310) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 94568603549726) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 119861129461846) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108541313192) (lf 828739301411323916) (lf 128108541313192) (lf 128108541313192)) (node (lf 3424597) (lf 118753161887770) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253521) (lf 954849991481524254) (lf 122056797044772) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 11543543852) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 794641) (lf 1022424877619511318) (lf 794641) (lf 794641)) (node (lf 2007251) (lf 999902480899211278) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 126452897726542) (lf 1044957171689521208) (lf 1543675923)) (node (lf 33538930286613) (lf 9298122882434240004148) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 1022420481317765168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114833121) (lf 990893083023835156) (lf 17114833121) (lf 17114833121))) (node (node (lf 85231410240267290920763402) (lf 117653515976732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11658900734476825231388) (lf 1144016568390025274) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1144037465621446814) (lf 990873291277369356) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3178801) (lf 8560117995003019984918) (lf 3178801) (lf 3178801))) (node (node (lf 99517413499043) (lf 1008893184392478750) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 15435874404) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 999917873928011788) (lf 1941731) (lf 1941731)) (node (lf 3375457) (lf 6789140497428692369440) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 8560027928508030550048) (lf 548869)) (node (lf 810742502000967812) (lf 7896044219945569435678) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 139654889193596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056431) (lf 5903624714399380570126) (lf 2056431) (lf 2056431))) (node (node (lf 1646761) (lf 10604306462) (lf 990910676283883556) (lf 1646761)) (node (lf 103915460059277) (lf 810743594062610478) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 138003608682518) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7305793436785970806798) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 116557158842452) (lf 122058407657532) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 12080414772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 124809335144496) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7969840197942238478356) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477275) (lf 139646432886812) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021037) (lf 963882476215320652) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212121) (lf 6493929530858903093260) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375413) (lf 972859988790198294) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3482023) (lf 999895885037305888) (lf 1204363)) (node (lf 1384489) (lf 117658348077086) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 138003474382860) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 6936651389728249266190) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136398098436) (lf 837765197128482862) (lf 120957419634726) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 837765193437495342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510599237843) (lf 15235530778) (lf 121510599237843) (lf 121510599237843)) (node (lf 16980549813) (lf 747678904554307604) (lf 16980549813) (lf 16980549813))) (node (node (lf 954846693886673028) (lf 819207) (lf 127558247841854) (lf 954846693886673028)) (node (lf 9002857885867424759956) (lf 117653516173366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627771322520) (lf 124809469460540) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293453) (lf 1044956069761974292) (lf 3293453) (lf 3293453))) (node (node (lf 34636696870935) (lf 139646433083420) (lf 34636696870935) (lf 34636696870935)) (node (lf 11732696719070832541726) (lf 9372081008709192351820) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 57731139018789) (lf 6125039685380314759180) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 972865486348091418) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3539325) (lf 122056528609312) (lf 188423)) (node (lf 12416524453) (lf 6862999537914772619308) (lf 12416524453) (lf 12416524453)) (node (lf 5167947789) (lf 1022435872199081998) (lf 5167947789) (lf 5167947789)) (node (lf 8523735119) (lf 6125039686479826386958) (lf 8523735119) (lf 8523735119))) (node (node (lf 87420906365067) (lf 112159112134710) (lf 999902483180912688) (lf 87420906365067)) (node (lf 792729753094504590) (lf 1008901980754280494) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9003002018649834406084) (lf 138003474546720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007675) (lf 7969714097152671875092) (lf 1007675) (lf 1007675))) (node (node (lf 963857191810515078) (lf 1134993975837704220) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716906541208) (lf 16912449590) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709890977997) (lf 124809469542470) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293463) (lf 720658407912374294) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 139646433263644) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 819278) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 990883186882166796) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342661) (lf 120958090608666) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598041) (lf 9060335644) (lf 999895885305741348) (lf 598041)) (node (lf 11745452171) (lf 9298077842039919706156) (lf 11745452171) (lf 11745452171)) (node (lf 5302214671) (lf 124809334915092) (lf 5302214671) (lf 5302214671)) (node (lf 1007735) (lf 999890386271125518) (lf 1007735) (lf 1007735))) (node (node (lf 139277) (lf 112159112151116) (lf 990895284463042616) (lf 139277)) (node (lf 3557187619) (lf 8264979113515059462196) (lf 3557187619) (lf 3557187619)) (node (lf 135804250415303) (lf 1022413883576811558) (lf 135804250415303) (lf 135804250415303)) (node (lf 9335178535360133824700) (lf 6789194534027151147028) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805780629) (lf 98961281417244) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 9298122885732774887482) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195679) (lf 666609712409772044) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 6789194535126662774806) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 95668115193886) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 139652339056726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893027) (lf 990895281510252556) (lf 893027) (lf 893027)) (node (lf 3227993) (lf 122058944577562) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548871) (lf 3408231) (lf 7231871362397781671968) (lf 548871)) (node (lf 56628540203047) (lf 9371783745845017919518) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 124803965206540) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 6789068429939049660430) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 783720902088310828) (lf 1044957170347343908) (lf 1812045835)) (node (lf 103915728511117) (lf 98967723868206) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 124805710135322) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 8560181040999756775438) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 14362386518) (lf 990900782289698876) (lf 1220629)) (node (lf 103915996995749) (lf 9372080995515052818484) (lf 103915996995749) (lf 103915996995749)) (node (lf 12691792317210438467608) (lf 1044931878828441648) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3482023) (lf 120956211675156) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 102261292744732) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905971885) (lf 13690847308) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025179297) (lf 999881590043754508) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408183) (lf 999907978994302998) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3506547) (lf 7231952427191074488352) (lf 1597587)) (node (lf 7046766631) (lf 9371927861033094037534) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 1022398488803180558) (lf 5302231115) (lf 5302231115)) (node (lf 16980484301) (lf 999881590177972238) (lf 16980484301) (lf 16980484301))) (node (node (lf 112711552868493) (lf 954858787440328750) (lf 990910676418101286) (lf 112711552868493)) (node (lf 34637904994319) (lf 9297996778346138517550) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785941) (lf 1130493677161185312) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800679) (lf 81368021418004) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 15436128358) (lf 122060556238916) (lf 1237015)) (node (lf 34638441930791) (lf 138546787237942) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558312547387064346) (lf 15235514430) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260687) (lf 792716001010728982) (lf 3260687) (lf 3260687))) (node (node (lf 88521357582479) (lf 1135023662652096540) (lf 88521357582479) (lf 88521357582479)) (node (lf 1548473) (lf 1144030862041055310) (lf 1548473) (lf 1548473)) (node (lf 1892455) (lf 720652910354235404) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 828752495148040218) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1237127) (lf 3441023) (lf 990900780410650656) (lf 1237127)) (node (lf 15637881001) (lf 9371756731943835041836) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 124804502077460) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 720654009865863182) (lf 16040911023) (lf 16040911023))) (node (node (lf 6420178585566483398790) (lf 8926298166) (lf 122057602351152) (lf 6420178585566483398790)) (node (lf 1071953480082833550) (lf 1144009971320258606) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9003002017000365523092) (lf 1130531060557086752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056379) (lf 6493992585651732906004) (lf 2056379) (lf 2056379))) (node (node (lf 3825410071) (lf 837764092583575580) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 112162668904506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766861) (lf 122060287008856) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277083) (lf 999887088273063958) (lf 3277083) (lf 3277083))) (node (node (lf 10625756950164750401552) (lf 1144052852273938460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1613893) (lf 117661971955796) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 792710504392294412) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 120958627545114) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 1089564) (lf 8560118002699601379364) (lf 1253511)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 6510207053) (lf 124804636295190) (lf 6510207053) (lf 6510207053)) (node (lf 811091) (lf 7969786151448175050766) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 981896877879017548) (lf 122058139222072) (lf 9731956877)) (node (lf 12148170915) (lf 112162266251316) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 1022424878693253158) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884832141374) (lf 7969786154746709934100) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14563942553) (lf 1035926877187244060) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 9371927876426256826426) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245099679) (lf 6493920523659648335884) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440941) (lf 990888685111476246) (lf 3440941) (lf 3440941))) (node (node (lf 55528894308389) (lf 8486313008707584557086) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 138553095848026) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 122055186432012) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 122060286918682) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 999890387479085088) (lf 286739)) (node (lf 88859811120685952419553286) (lf 963857187447881758) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028805) (lf 1022413881831981068) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 990873291411587086) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 954857687928700972) (lf 999895885439959078) (lf 13624254603)) (node (lf 130304812884133) (lf 918829986595913774) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569923) (lf 124807186710554) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 1044957168870948878) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 123152013983751) (lf 122060556173372) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 981886979388424246) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441764505) (lf 1022425979412856888) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211529) (lf 8560172037099036901396) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 13690830876) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 117661435084876) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304993) (lf 792710503452590092) (lf 15101304993) (lf 15101304993)) (node (lf 3227961) (lf 1044956069896192022) (lf 3227961) (lf 3227961)))) (node (node (node (lf 172037) (lf 3187075) (lf 8560118000500578123808) (lf 172037)) (node (lf 3825606697) (lf 126454441230366) (lf 3825606697) (lf 3825606697)) (node (lf 6107521035) (lf 1022407284896333838) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 792711602964217870) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 918833288956182580) (lf 990893084902883376) (lf 918828891648401540)) (node (lf 91277957943850287122169870) (lf 112161863598126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237781) (lf 1022418281220735008) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 1044916484389945364) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 17046741118) (lf 122060556255302) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 119853479051318) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610379350219) (lf 1022425980218163268) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 972859988789903382) (lf 3227925) (lf 3227925))) (node (node (lf 87971601760398) (lf 1008926169741606940) (lf 87971601760398) (lf 87971601760398)) (node (lf 12416589985) (lf 1035945568885194830) (lf 12416589985) (lf 12416589985)) (node (lf 108202919607636519910162470) (lf 8560009903114404757516) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3277119) (lf 792724797103849498) (lf 3277119) (lf 3277119)))) (node (node (node (lf 139271) (lf 86863432089607) (lf 999917875270189088) (lf 139271)) (node (lf 3959791659) (lf 1144008871808253996) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629901) (lf 1022413882368851988) (lf 130306960629901) (lf 130306960629901)) (node (lf 893033) (lf 8560009904213916385294) (lf 893033) (lf 893033))) (node (node (lf 783713206178758790) (lf 918836587491065914) (lf 8560172052492199690288) (lf 783713206178758790)) (node (lf 11215841098488869093392) (lf 9372080992216517935150) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788998) (lf 1022420480512458788) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436586065756220) (lf 7231862348601457147924) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5972893717) (lf 1144008871808172060) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 12482887738) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053717709) (lf 15235530972) (lf 139103053717709) (lf 139103053717709)) (node (lf 3244321) (lf 738672806421889046) (lf 3244321) (lf 3244321))) (node (node (lf 15100813457) (lf 7527046288075924013086) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 126458065109076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 999895883695128588) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178833) (lf 120958896013338) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253509) (lf 86865042718725) (lf 999902482375606308) (lf 1253509)) (node (lf 33538124849165) (lf 119858310889516) (lf 33538124849165) (lf 33538124849165)) (node (lf 794703) (lf 1022418280549646358) (lf 794703) (lf 794703)) (node (lf 2023669) (lf 828740400922951694) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 117656804573262) (lf 999917876880801848) (lf 11879456909)) (node (lf 837768498751226002) (lf 954862083760619572) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653068439) (lf 124809469280294) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783967) (lf 6936804515414115024916) (lf 17114783967) (lf 17114783967))) (node (node (lf 50029859676187) (lf 112155286749212) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570810909) (lf 9371954898024021098554) (lf 68723570810909) (lf 68723570810909)) (node (lf 1008928926708973726) (lf 7231790286609372577804) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3408175) (lf 828744798969462806) (lf 3408175) (lf 3408175))) (node (node (lf 88255274414891845003001860) (lf 954849988058726430) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 126458870415456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 999907978323214348) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 127558247841818) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 792721499508572192) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1134993975838097438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1022424876948422668) (lf 13490512069) (lf 13490512069)) (node (lf 893005) (lf 5903633721598635327502) (lf 893005) (lf 893005))) (node (node (lf 1155085) (lf 810743599364210734) (lf 8560118003799113007142) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1008901980485500974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 124807857881114) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 7305586274501646270484) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190675) (lf 15033475168) (lf 122059078811710) (lf 99516071190675)) (node (lf 103915996881045) (lf 1135009369000722486) (lf 103915996881045) (lf 103915996881045)) (node (lf 8265118743802991411352) (lf 1022424880169648188) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3326217) (lf 990910675210141716) (lf 3326217) (lf 3326217))) (node (node (lf 18144022421519) (lf 119852807864348) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638307647519) (lf 1135019264605716556) (lf 34638307647519) (lf 34638307647519)) (node (lf 843875) (lf 972854491231764492) (lf 843875) (lf 843875)) (node (lf 3359035) (lf 792721498568917018) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3416479) (lf 999902482107170848) (lf 1220741)) (node (lf 11879653543) (lf 783720896786710572) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 1022420479036063758) (lf 14698504387) (lf 14698504387)) (node (lf 909359) (lf 972855590743392270) (lf 909359) (lf 909359))) (node (node (lf 81604190059559036492267526) (lf 12080021511) (lf 7231970450385677025328) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 116559910174766) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206597) (lf 1130511269347491872) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 6789122476433113088020) (lf 16577781975) (lf 16577781975))) (node (node (lf 711652314142883974) (lf 963857187447488540) (lf 127558248792168) (lf 711652314142883974)) (node (lf 11511025036863824265240) (lf 1144037459110920246) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967399051466) (lf 138003609059396) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3162391) (lf 6125039690877872898070) (lf 3162391) (lf 3162391))) (node (node (lf 999887088878010510) (lf 15033171996) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 103366442483872) (lf 1035947767908483150) (lf 103366442483872) (lf 103366442483872)) (node (lf 135805324288199) (lf 990882087370522636) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 828759092217905178) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204817) (lf 98965106622492) (lf 1044957170078908448) (lf 204817)) (node (lf 12550774955) (lf 102266124582956) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472097464460) (lf 124804502372372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974965) (lf 8560027918612425900046) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 981886982408585274) (lf 122060556075056) (lf 3288473615)) (node (lf 797232803100295312) (lf 12080037940) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 124809335046180) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549821) (lf 6494001592850987663380) (lf 16980549821) (lf 16980549821))) (node (node (lf 10268893333) (lf 1135002771930857500) (lf 10268893333) (lf 10268893333)) (node (lf 137451571470506) (lf 9298113878533520130106) (lf 137451571470506) (lf 137451571470506)) (node (lf 1135028616763703500) (lf 5903597691702104670220) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3227941) (lf 7305658333195195957270) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 9297933719155262193694) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 123159664394326) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108541313192) (lf 990893082486964236) (lf 128108541313192) (lf 128108541313192)) (node (lf 3490133) (lf 14764458010) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384593) (lf 963857190736281630) (lf 1044925280483262500) (lf 1384593)) (node (lf 97318390292645) (lf 126455380754476) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644405983100600336) (lf 1022425977131155478) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 2007219) (lf 8560136005003482988558) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 638981) (lf 882808885621538876) (lf 1812111379)) (node (lf 31339638464533) (lf 119858847760436) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1130506872374657072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089213) (lf 999900282278576148) (lf 2089213) (lf 2089213))) (node (node (lf 85232590957988797898440714) (lf 119852807667740) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12685107381) (lf 126456320278586) (lf 12685107381) (lf 12685107381)) (node (lf 1144036915530088606) (lf 999880490532110348) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211569) (lf 846759197478977558) (lf 3211569) (lf 3211569))) (node (node (lf 99517413531813) (lf 10603642910) (lf 99517413531813) (lf 99517413531813)) (node (lf 963880284776317062) (lf 16912449636) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 122060555780108) (lf 2056429) (lf 2056429)) (node (lf 3408225) (lf 6936714450018637217824) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p37893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79423382bb15d21944547860b0c0e0d6c8f886f9219d0aee35b86c104b20bac15d834f06ca0dbc90642bb8b3e1e843d2870b0e1e1ddc407881b057611942dc44678726480a232c46b0bf10ad615c82b51496182c2fd91fe856b119c15a917b16190ad62338667160e189c2ce8637041619443268af3151e2c2412a82d5240a1ad457d82b50eee1de4385870d103220442fc84650b6d0ad615c864d161248143288a8f15e6090c11f863704160ad405e89f10ae6438a233c2b904862c1c313859d047e18dc1059201161a19443268af3151e2c2412a82d5240a343c2da880f10221c2c38688190ef217e423382b4a4032b7c305860724020e5c574921d87060d7a900c6c305722c1c2ce863704161bcc42788510e1a1c3c408877b24022a3c10c92071611486e3bc9215906a2042900c2b90c6e182c2fd820b23fa292c8ffc38d237547f612a82d505650ae610591fd05722a3c10d8651161a2c24357859f0c6e1bac427870d1022481a15cc8c105520ae4586864d04450e1e1f785b885732bcc15c8aff086647f48bd83870d8a07940ee86370c16181c1058adf07421bcc428870f0ef647fc159825906b62ba28ffc60b0bf60b4c16a920ca2f71acc56f438786ca0ae457f8637070e45ec574438785722bfc362863704160e1c525825515be47c41d086f323de0aca8bec5f90fea209c40d517ba2f625c21c3c38712e145ee3628259073605e48bd86f2870f0d943758849109a1c4c385883b0fe21b6c585838715d205e48be46db8d8a14b433186d6857347f40f2802d005218dc10588c123fe2c242de864f0c9a2a3c5798b0d15be480435986db242a2bec90c856713e2035c0a380bd026238c432d82b8a433484c579521785d60d3a90ac563242711dc58146db95be1acc36192010c6e182c30386f31092213442887130e161c3c41d882b0ef64844240848b15f22c1c34f859d0c3619d41758ae906c20d948f886db05662c2c12a83871495484630486070a85483e12c82eb06ad47fe8ff86b715bd47fe58391ff161618742cf91fd03ba18dc10585d10d3216d44068713100a207c41d85ab0c3a1b0431b860b0bf61b5432e836504e20b4c906c29f1495482e30e92098d821b4a8ffc59f23fa079431b820b23fe481e2da92058ba22c1a900c60b0c0e48128ffc80d10221c4c386884f240247fc57c52058736480e1b18ae8a40318dc30486070c0a122c35286950bb61bdc58686eb8d861baa8ffcb07100a167c30485fb0d3e174430d85a9079e0f4c577854f08b147f646091eaa3f720ec36951f9838a25c28fbc7ef23eb212c41d42b98d861bcc8f782b8a3e7209c3bd51f185aa0e0452551ef8ef6209c42851ed81ae0354013807d028147ae10e864f044147a6028821d0c9e465a8f3c34100d647963cc871b903a1c6a8f1c3c308010cb6020823d03ba0812191c3230cfe0cb28f0c03d051e02c28efc73523bb20e43aa51db892214f28ecc0e30391475e08381050d294756004800b02f9474e176835aa3a31a1c34984faa39f13742718694a39b473480d823b2051473611b8239206d472e20c841b20b1472601f81690111471e2e18423234d47162d085c50c2d470e0ee8202a3830c8c12485dea37f0c9c35483e8a36b014c8da51bd8b460f9a8ddc23f047a0a7a8dcc41b082641328dbc40d198146d61e483fea367078c13651b1847208d480d828b1ff946be8d790190452401a8d7c22f046a3fe28d3c051234d46b60288241011146ae11b833ea353096c319843b0c2d466e1188013000209c40f9919b05ad469e1108031080513b627984ed0d29469602984230111468e2d086cb0d761a528d0c2952339467e8ce80b30c660a7a8cec03d0161466e3bf875d90721d728cbc23d232d46661db83ad2179465e02881dd04411f2641b87c88ea31e8441f8750a32b1c4c8c9c83b0db54646360879f0f4e1c4c388883b0fee14bc29886630bd21b6a0d6c399017a06b23b7c1f106e61dba3d1c6c30d660e8c37945e78bce1b6c41d87130f3e20a41a785f50ce9179e2f385eb0cea0d3c41688350f451f4e081812a8edf0f4c34f80a10b3a16b4404870d0ede1f4c8af85f70891463e24886cd0a8610fc200518d90961e7a8c5c6c305d61acc1ab91650dd94626385884ca30f1a4c2a1518584d209ac8a0d1410a85460e367825f07020d7a8c0c6c30f421e9c3858711109a1fdc37585ef0a61457e316915ea2ff18c41c682a2a2fb1b0c1cd864904b21bc48bdd16506a545e6176832aa2ef0d741af867f0c061b9a8bac74310661cb28b9c6cd087615028b8c6c30c8e10cc375866b0a5945be364862f08761b9c33e8540a2ab05dc8aa516d86e607c408a8ed2a2d705ec1ab47fda2921ff28b4c69d0c560dd436a51678d861bbc378865f0bca1b528b0c6c302ea4584389883b0dae197c33286ef06a245964269163907e1e828b0c6c30f3e21241a8866d0ddd457e050827ca2bb0b941a7515b884e17828acc6c30fde1fc4389870b1076213436985e50dd5455e0bd82590a5e19cc1ab47d78e5220dc3eb5155886214c28a9c6c30dde213438587f1086218b48a8866f0a594546361864904aa1bb48a7c5f9109a20fc40c514d85d60d528a5c6c5090a14b28a4c84b1091451e35286e6a28b15043498360a28715048a0c497093200ca2edc54d0a7517662ec80870bb5) (ReplayFast.packedGroup 6 0x1b0c378884d0e16230457f852b13e21c363d0870c9183119432486c3118222f41b0923516161bc4424871310761874369869b15f215142a588bea46b22f446083610a92153c45fcb030de748d4577452b88ca192436188c1117a2b7c35986f310922134389870b10761fc492f8b03117e2bfc579852b16160e0c1b0854f08de2bba295c6c30d9e14ac1b292618db21b5c314869b15de2be4927c43b0916152c2a0452b8d86230445e83610a562be434d86d3228a18ac12f8a4aa28b1b3c1af452b8a9625c4577924f0a550d86367914306c2451417982f5244522fe23286490d862b7c35986f310921c4c41d92630cc622fc58592610dad22fe2328adf0d66498c2428af90706460c4008a4b0aae22fa931c4650c921b0c56f86b30de6213438587f10ef614b2930d24f12e1497e05885670ad62bcc57f8afb08664976243852c8e9720dc3a5525b8eb2496638d806aa2871b3c30a826904d6450a3cbc8330f2d1fae3f5879b8ff61e6a92bc7a10a5d136624384d8a4ab170c2ef52538c7622ea36dc6db0dd5493631d86ea9037206c2fc51858d9e4932058c6cf118222f40588aff230a0d8c34982f305ea488c2a1518581622bfc36788c1117a18548c252518d362be2925c70b107914ae31486d8816325c42958b0b01622c3492786db0d8a492c9285171a2e22bca928c6cf15be1bbc1d0835f04ca2a3a927c3792306292a925c52b01622c341c0924a8db71b14424884d0e261c2c41d87f10db617a436c524b9616292c315922b15e51de636284310c521de2921c6cf04ca0d7a903c2650c2d02c638080b0a30f1b3c13286510df61a1c1b151518e022c3245dc6c51176461c8a851fb8cfe1a4c26551878fde1bac389865f23f545de42587eea2a31b14298852f0bde481a386c6c50fe220f4921452b8e0602c68c3915112e202c44f8917715fe05dc3628b030a56492c37f8b0d0c761bc4426870b0fe214bc23c84850e19461e1c1852aa2ef14ac1c180b113e225c429588bd22a2153c5779177249e292c05a80a1249637ba8bbc6cf0882461c8bb524f8d9e230445e9245249b1a4c17982f5006610fc2a1524584be48fe3678360a46b11bc57951f98d861bc28bbc6cf04d60d828a9c081010a07628a8c0b113e2492c8924d318dde2b7a400c6cf22ed14ae58580b113e22c0c400852a917f454c577452b961602c44f88b032306292c29583b512e20714823452b8c5634c47f086c10d9e0d7c1ae860b0c2a099434386930a862a3c37d8adf15fe2c3435986ef22a24494424852b0e2648d441d923f15f11bbe35986ee91771b04424884d0e261c2c41d87f1248520068fc86c1016227c458188bf1176492c1da83b3075e47c481a9027108a4914388c7111001492e9258a8f073e2b7a925c6cf04ca0d6c3438adf07462c3432886faa48b08dc2c280ed083205748f2c06b23ca0d0a921c5310a5e17a433186d2a47f1a6c36942b587462b7a058c2b5016147c61b28381247d0ad630a86cf056a0d7c8c18b0d06ca0e0c52586c315be2c2c57986b30c8e1482058c0b104d647c2058c0b123e30ad4586924315fe1b3c1af917b15be1acc8c1924b14950ad6367836306be1a1c9228adf056a19443268a8f1612083c8f883b3212d49263748704a2f7191c579477b88662bca387c6ff16151c3657c855715dd02c61328a8f24862bfc3629249161a19248bd8adf0d660e84379884f10a21c3438787910ef609945479249161a2b7c1d086b30c92097c12986cf06ba0b848838fe1117a49340e980b112e206346f7524d837606f409780b906720adc19e82d3077d45ee1328a8f24922c34324825f149645ec925c3650d8a0e0c2908b0aa4930994547825f149609a430586cf1182491434386bb15be0d745848225041e0ecc16a9096a46b0994547864904be292c3628adf07421bcc883884d0e161fc4296843115de155c4b883791615148631592350dd5147628e80850a41491e246848f0065491636786faa4871b3c46088bd0a861a4c8c292418d9e0d8a91fca4b0c561b623bad1f50ee9140e367920089fb140c34284fca47b192436186b307421bb291dc20f214d48e636186af0c821bb291bc24d0bbd16e62cf85b8a46b16dc36c52338b42169410f48178e26205c2fc52318bf220ec42588168fef1c443fb522f8f4227c2916c62924571b0c91386d3245320ec38987ef109245c2913c4330c8e1b0c32f86630dd646242965225907e1fc2911c441087e00ca910c43d087200ca8c4d1890fe1487e17a8032a42b17442da520da42a213a903c66b0dd5480e2d185a500654806248856f0a8547fe35886ea8fab209c3ea4d0fa2f61baa40fc65d107a20fc4104811a292207a3d0c17712e11de6426870b0fe22124389883b0da6198c29647778c76199e36186ec8577079411242b984ca0b3215ac2bb161a0ad415c8a8f08cb0e8456f42b985720aec586917b0c6e082c10c8b090dd6213c386881108c911ae1cb8ade856b17ec15c82b51616119c15d8b0d22f61b0431b860b08d618ac52591bb06ca1bb436b85b7a3ea2122235c5fb057208f415a8b0b08ce0aec586917b0d8208fc31b860b0dda2124389883b0daa0d9414f8a4b06f225c2233c699160d119631b859f240d0aee15a8b0b057208f411f86370c16181c2fd820b118219443268af3151e2c2430e8adf044a)) (q (ReplayFast.packedGroup 6 0x215433352158c72167c90a434f8d8e0d3a1abc6c706ad0d46363835086ab1b1c1aa46d98d821b62298c6c50a6114b6362852c8a5f1b1429745338d8a14ca2d5c59d0b5516b62ce85ac8edf18b43b7528b80a64a2a944c04d251149fe2d1927ea3bb013c8ee46f1809a1bc215dc051057547a611e91e8a3d701448f551e181ee47828a3c6c9228d478e02991e2a53f191c8ff52018d9a48028edc6cd23b5474e36791d2a53b08f48e151c78486471a10ec0510439087e028821e84430144110422580a20892201c0530805101e02984068803014c20043ff80a60ffa202c05308091bee36586fa8447014411142038082080a29fc6cd0a7d14f6366853c8a871b342a1453b8d9a14ea2a0c6cd0a81176e36685daa2df153c8b740b5807a02d2059c03d016507a62d281e8879b168c1e6412b807e04aa093c03f024d049601f812481a7013406940d7809a035a2e6c5a10b991f4e01f87d28283013c0a04143809e050a0a3c04f028d0516027814481ab013406a40cf809a033a068c04d01a102de01e80b6825300fc094413f809e04fa94dc03f0259172e2d085ca8b9316842e4420180820802104c041041108160208204840f010410343e780860f9a1f2c04307c90fae02183ea87d3010c1f4435d8d9e0d728b4c6c122d11b9e36486e6a50b1b04942524f8d9a493a40cc6cd103148ce0289232a37b010c8de5299819e026494bc09b0c2d4a5620185a307961a526c1cd831d32062479552938c1e09ac13486952523124c24a8032a51f183c306809d24054a3684990b306663da2945c3c908014a2604d80d0a50f013402882caa50b1b143638b6ca507189c0f88278a50316943078205054149fe2108425079949f60c1818f1b4149ee792818f1bfd49e68028ecb05fe40d293bce1908d23c6a93ace8508d2447a939ce331abe06247034d319f523d340d28e528f3f1b043cf45b58b3e191435b85b4907b34c441e45b5841e16d28fac6c123e9479e0aa91e6a437486c15951938d82464a938c6990c461b5636086d48ee3209c3b8526f8866452a8aec18919153e767cf8ebd031236a236bc6c10dad3aee12c915c9b4f3e746d381891d7549b6243852ea3eb1b54240d1f50901465688485a721fd37c67898df1031e41226d6cd9b1b5a06247d14d9b8306063c6cd479fa32a1e7a935c2f70d29202e363825907260d3a3c5c80b104e1e2a934d1f30f49499e1148cf8a43b4874035526580d648740535263904e202a2d9c6410b651c66419871900d5204e035881303e5498640488351081497e0e691550a1d1f8e3f1873f906e1cfa415c83f105619d292bc4d511ed48d60e58aef95de1d0a917c7e50e6b20e439a521f949e0dac531521d90921c5a90bc757039d484e07e8134a3bb059409f4721a3ba1c823c8c8350f2147c6350882d906a20b433a47e790661f9a8bdc7530e5320dc3945171839645563f38aef90661d5a424c8390e41204e3ae87168fff144438dc06b0e361fa23afc8330ebd1b4e0b8808889a3452c34d85e90da51326264867d09a11fc61e583c3098d1fbe17a82f324411f863d487bb0ff11c4e36383970ddd0cee35c833a8dfb20d43f045db8916176a376c7bb0f51186616c82c888d70b641664467904e204a232c6c7072e485a1afc6c705d60e541a740b1816218bc1af40b1961602c4525863306bf2bbc2388af2816302c4586846515d2119c41d884b06de095c1af846b090321243cf86c30dda19b41a7435f816245ec58640b18e1e0d7c57f871301622ba41af8aff0dfa18644f8848115bd179e3ff858489031b1c17583950fde1204248848b15f62be435c869b0bcd1fbe30085ff0a851dee8c6883a8c3315c430c46fd86e225c230cc6010bfe17ec2a186850df50d7e0588ae90dfe2c2c233883b10961fbc3bd835e88cf1b1c30c846686bf1b1c2ff85fb06b627c492e8afb0ae61af437d435b8d8e05ec29840b18c061fc457f8af3086618041ad8b0b0d8202c430c835f0a621fbc425883b08cf119c369435f8c02180c1ad8b0b0d821fc457f86190bfe0d7c1b286d91076212c3f7852d090e2bec2b9922e86b71194586835b0dfa2c0a1adc465161a02c48b891550d9e1be437286170d220d6a8aad15522e318bc379515588ca2c3405886cf0df2185c2d08b07161217642e88d589a6320fc3ff4d0f88ee2bca1b1c6cf0d220d8a3f8c465161a02c4389caf30aca484a385c6cf0ca2185c220843f22aa0d8a1c3c59f070d1196579864708ca1fc4385884d1a1d0ad615a871291831abc32086ea8e271b0c69846f181e60342232c6c308ca0d944608aff0ef614b433186f116161b5c41d8713109245c28aac2f3243d23063788b0b0d861b3c8bd8d0f10921c4c41d9260903318343478540867704c419d47a187de16ca386c67f05e6131c1f0803288cb11949218a8e8de31194547852b84ca1b3c90e44658d86192423286f10e1a2c2c29586c3107a47c2386c3830a551bc6385884d0de117e621380888a57230457f852b13e2119432486c30de2213438585f90e1a2c2a2fcc7a108ca192436186f1109a1c2c40c87f111822bfc29589f10d9e17e48a38af9090a495a2fcc6190c5e18c45778a4b160e10c412a859d0bf11e8623286490d861bc4426870b0fe2230457f852b13e21e845859257090a2be42ab8aef22aa25c23d0c4650c92) (q (ReplayFast.packedGroup 6 0x1d8c39d87272787045c00880a2a77b019c0318013002e4ef29e0c4e902854efe2df85de8a3f134c28f53bd81464d9408c53bb81fe062408c53b989ea0ffa9dbc0830bc54ed63b1873aa7670ccc0ed82148e57023406080a510921caa9d8c3c307d1030e04680c2a75f12dc09353ad80fa14929d5c4b907d14ea604980ef01a119a63348671274f199c9d2d165069d4e8e1228204903f207c90453a1848e080a2fcc0430bf14e7e24884fea73b2fcc2848bd4a7371a7c3508af8a7331aa492384cca72f49842d453958cda0d3a9c9c09101814e4607580e11c91434e20c841321a54e3e24f8968a71b00dc01d80391dad483601b803b1c29436e812858321b516ce3579239241a16ca9c5c6870d2613fa9c4c10d006545ae20f916aa70f076c0f953858516080a3a8cc6d060233921a9c6dd0d4a0fa422c41ad873209640d6875106a54e0e1bc93818c561b629bfc16b25354df612f9144a6f702040ec53798cfe48fa9bbc5b70db14dd617a923ea6e716dc36b53718a12045424184a2a6df03d405b536d82c205129b5c0f101a9393e0d28e4ea6d3490417a8146a6cf08d492c52a78d364a9a2c2c5090b094cf6312933ca6cb1c9439c536384ca49029b0d2590fd214329afc6290db14d7612a80bca6b71aa434a535980fa049a9abc4290bc54d560f893538d4216aa9a8c3a30ddd4d3e1b5882ea48b0e0492248358732096441a534d873209643fc86ed10694d2e12d82a2a693096c166534784b6185a9a2c17b06a94d0e37f855aa68307c4181533f890a14ba99ec3d30b594a4e176929323a54cee3c093398f2e0d0a99bc6bf0d294cd62f9852ca667024c01953318ca21bea997c62b24114afe34e92be8f47191c3d1532d82be04fa995c6bf0b951ade2cf86b710594ca6176835ca317192c8c5532784d64512992c5cf0b954c8e16980bca643099496c531f86ee4c7634e86d686bf095c1b7835e817b02f432582b6a63706640ce8f86a6331c7441d525ba4b6072298bc7190e594c5604380830a4d4c4e1e184cca6231854151530f85d60d42986c16502894c2e07a845ca6130904111530780fe020c0ec530582da076403f8346a60702041f35301883e0f9a97fc48909954bf61f084c6a5f705d41a852f985da0c9a95ad2b50df54bde14b8616a5eb058409f52f38e6a1c52978c07d0a4d1ff635885090eee1ff42c24837873a20da977c2ed0d2920f641e8584a5db1fdc4298776a5d7188c34c9208a5d3026406b52e784be4b62972c26904d6491a971c09523394b860fe829e89a3121426851fd887647f296cc37f23a545668ac852d0bd217bc96c52df8b6e1baa268c69b09a24564296884d25bb17bc37552db8fee14ba96cc6eb25af21349259208a5ab16dc36a52d38c9e1722968c1e104014b3e1e183fea59b1b543bd8350a59705d492e52c98c9a1aec21084290b914b1e32686bb0b9a172412185e2a58b188c91540c984ce032416652c384860872960d2250a594afe1bb86d4a5331a6c94c52bd87aa1ee403552bb82c604fa95cc02f08014ade12785e08bcf142426885e6a56b182c8a252b3859a0b3c131822089af135c37e87f2a5631e1438b52af82d20492956c265247d4aae8eb8124a55347dc36a52a78c561b52268d22524961342952c13725471cfc38452a18a96122c29d52998c524822936d1f70dad497612c925ca4cb47dc904525d86e21b543bd8352a4271384292520f886214b28fec5470a7547b62ab83e8a38710cc29651bf85ba0b6c04451b189fa13ec24a813ea33f124429d518f81e603528c5c255102945ae1e18402a29710c48a5470d85ea1c328b0c03524c91c2e132870a8a431b042905157808646fa8a6c39922ad4506026929889a31b042684ebb8d9a45026cdc0412385212e01e919e8f431ad43d0483f847646c241cc053231d20de1b89160906b1b1c8b54833872e462a418c1911b3520be3638eba9053011c90945b38b3e16ca413c6c324d92096362925c903b18fc8fe481b809e47b2406c393241d1bbe36186ee825b00f409643538d8e0d4a2d4c59d0b51045e01b811683eb00e40fa41f7807207da0f9c03903e50f5e01d83d687ab00ec1ea43d980760f62051c0350145029601a80a4814f00d40534137808e04da09ac047026904e602381388267011c099411b806e046a05fc045017d030e02280c28183011406040c5808a0312109c04904250856024821484230124108411d806e04721edc03b07b507e601c81f8842f012410b4119806e0462403c6c722990fce02583f287eb012c1fa43f180960fc21fbc04b07ed200e41f88068e3b212c38e47cf909620323e1c81d0f851da640e87688ec320743b04725903a1c923c1c81d0f051cbe40e872e8f9b20743e7470790661c1a3e0c8330f811d9e41987668e8720cc3a1473790661cda3ddc8330f991e363dd878c8ee71eec3b947df90061f7a40ac8271035202641388248f1320d43c447dd906a1f723e3c83510111ee63dc87c68ff71ee440a47ed8f721fb23edc7b90fb51f463dc87d08f631fec3d847858ff61e123b5c7fb0ed51d8e3fd87628f7f20e43df47ab90721eaa3a6c8390e991ece41b87b28ecb20dc3b24675906219d238fc82f0ce91c76414867480d71c7c03547178e3a01aa38ac71700d51c2638a806a80371c2400d47078e0e006a3d4c7a90f76) (ReplayFast.packedGroup 6 0x16842ec8ccd196e31c41998b412a4f17445a155258b4217646668b098b422c22629d52518ba0bec629552585fa0bfc66b5523997232dc348867b195a0c94a6fc2fb29bd548604181ff2535547e2c18d228f631ec4a8ec5a10bb1546e11a822f19a1546601d803919b1204e0ed8812aa2f545c0c88187189d545e62e8183192d1ec61dd87b0aa27544c38a55158e321c5439193c38e6a4f0aa89c7350239544665c8c1118a232f40ca8447132d1ec6318838d0c1e1ec41dc829eaa1f130422983eaa71f1d449c75503806e00ec63047b187721ec2a73c9171836063c62e49178322540a3d8d4db06320be41238917071a16842d2826f04421b44a8394ff29ce53f402487b1296e0644a7bc65b19f91ec60a9803701d6352ca7b840d0f621c5aa86c02100da02caa85d4b71955245e318838d0c1e245c1dc829f2a130c64a6d5501a9a6049aa7cc5831aa9245e2d085a50b4610040438221071a0ee42d085a30802107c2108409122e101aa73cceb19f253e462a4c5f8092011461c4917a9fe134c38195072a02245ca7e94e701d600dc0a9871b0e32127c62f8757193a53b40ce81caaa0f333432d8cb2aa0b024c06951bba3760882a81c19318155406a7885831a4653e46aa54ffa9fe34341158cf8a9ff08e41178ce6a9ef53dc69449178092245c67c485f8842217aa7ecc6d29f7196c62b54f9832252daa7bc19106f953d666494f38b063542a78c58318c953be0c18ca6a9db32f40c18c9c989b318c26a8c4ca9d720543d28354a9d30ab462554e79aaa31946508183296d539632d8d06a9c705340a98c81292a319262fcc5f093e34aa902c16725352f5e2d08bd50ba22f5a584d205161153863f48510a9bf169c583549582be5252a6ec729017d536e2d294a8a9b346343c354d79a2a111c60c54d588b2534e01380b2a9a3325464682ff189d533e2d38cbca99b053409a4c7f8096011c63f54cb8166009c09254c98b42169411054c78b063532a62c5f70a65530e2d282490409530665e849f198552fe0bc84870a5d52f62d184b307d1217e2d085a309c2100a42dc85b10be0222a5dc33318e152e66728c6d05fe3472a5bc5a1296b270c2e889c8935705a494d49a98b4226a23dcc06b0f720f6a4d4c9ab0ba226a2a59c5a112de17444b64969a94e25a21a8d16306a152c6662891b984a061465149178b42245c2e8891aa95f0884164548b8e32522a958d2b105ad52b619682c8a9571d9438454a9848e0812a53ccb7195a0bfc62854a59a8e354426a8c84a947168404280830bb9528625b937ea93f10cc29852558846495238dc71b0a15527638b879b2355526e2fd86030599526620783c1093e0fd428687cd0fd1525e0f282f6a78305949e054958206049292ac24324a9524e2d38926a9231f0c3f4548f8b8e0882a46c4f109f21a52a45c757039952261208220a90f040ca42c15f0285520e0ee8200a90303dc8ce547f8562424aa3ec205065a09242e5547b82ce0492a3cc5cd25861722559c47908ee2aca7d8cfb11b76062476954778c660a92a3acde920ee09cc8635473809e01340e05471a30a51b2a37c43b0a8e14faa36d46b248146163499184a8d71854134826b1d7551a63598666a5271afc94954678b421afc9ad5465899a114c265535b89124d6aa31d2d50dd5518624392088f43167c3d0545f82c205028a1c6930a6a450c9205209a41247dc8e1545d805a0872a2dc56d0df551660b18144a8af01f409f51858a8611048c252178e32485aa2ad2d7253d140e28186152481514e2ab9146a8a315348a348c190764524460544f88764802a26c3890649512e2b191daa893158c8fe54478e46028a3bfc0e505ae028c424877ea88b199c2f8834ea887470c3fb9441908a1b62a1fc17b0a5d50f612b834ea8770a7c15282dd016550e621d843f07cd50de3438324a86b187436c4acd8c3a482434c8acc9043200c4105433a292199aa18c2a7054607f41308032a85f0dc436c542d8d3a0dac36a52938d9e4a4aa15c69b241150a68eb940ca84f03740cd81c8a84b0bfc0f9542382861f4608581090d291cc63e88730a843038405287230f7611a41f8541f8436507632782c8a837500c3845419893e03f408d54178bf6182422e446388c6180422d541588ae113c30b541385e609a491f5411822e0cfca07c79b0e754f8e20583c102324f8c1ea540d82ce049a3e2c7630f89502e16293e4a81316c4109540781c600d40a9811d0e721c9492c8009014950160b18241068d500e39f8765026608440cb82a9019d500601a80e70e1116ee2dd8400a7ff16fc2738402a7fb038c01a804701fa1c5439a93f8a7f7180c30a845ea7f3063c08c53f781fe060c08c53f5885217820f7c1ef07b11c9e2118726a7e71f443a453f1893e0f041ea48b38096011c7c748a98c9a1bea451c8b311520e5c45153ef8bc24fb60418524a7d704cc00b8210a54310ec95053e98cee1a1426553e78bf6182422f53e58c664d1a9f1c7b90e794f860b78524903f187440f53df88221c629eec6010c2a0a7a9edc63127b31a9c37353d7846600e4023814f24b14f561279356a7a7055c07e84d5026d4f4625484b90d294f3e1788346a79b00bc1ff53cb81fa04629e4c1e104094f1e18981248643092401691d7064208129e2c23d04391c9e2e1840080c7019c031806903e6)))) (q (q (ReplayFast.packedGroup 6 0x522aa7bc099057a034aa6fc1cb23be0462967c41f259d509e15f821f0052034a9d7c03b082a49629d1c091017d359e18e84c3135520c64188d67030e35ca696cd2d0326061c607539d840a0a7a407c4d51911200e2d58803101d4ce693381872a3d499e2c18ca0a46f34a40c38caaa37b183c8de51ed8b063462629cc5319aa34441808c5aa37b0a9463b82a293531a3c33d83cf093e13344d44d01896e54b2676cc5102ae330a647c2fd02aa045a5ebc14b01fa04ca5d0c32f067d1ec62d08bd707a61ebe2e88ba08f57106c2098d408f33546c9338ce4802f005c0f9454986024e1a1bec15b02a631921bdd2590e7204620fcc631071a183c13786d10f6207e4a8e8c8f0a920a7c3cc837b02b23404a5b8d0d195608dc0748a95191233b41be87af0f561e0c3aa82d7284e07241548c4b032e34160778093019d33b617c82fd292a31b254ac1590b4204040cc81c90ea61cfc0998333232e33e23ccc38d1a09152664786910c1e0e3491f85a30c6219ec373879918f654740fc87b10c1a0a2c1928a952a2e33b4a5094951a52325c66b8d1f18f2348c2d3819916f228d40bc8beb0a921534900939d17c12a563d8951d06f60b6c54a4c8faa3a07e43d886310cf60e34373860f0546323c6768d2d992e061460d4c8f8c620e3430782a505460914a8e87b1191d344e020803d05493406a5b8d288f3354740fc838d0f323404682cd05030e32ac32d8c909a0b53dc6944d01871a07e43cc9517010a0204a8e87b10c6219ec373869119da325c0c28c1b05160c94092929b004e514c0594ced9936545c34885a30cf6064c0c38c0f19560a2ca878325191a537c64e4c9b9a22061c64a4799810e54743d88799191f0dec54ac38d2a3a07e43d8826f0da252dc348860f247e16946948cab152a081467282fb12ca0d3469a4a959a521a442d2867b05f20c941be93850f5e30b439287ad81c6023c05147998c1e0e34043951d03f21ec431885a504de1b4414f820505f20dec0ac94b71a52343411b837d26721eb21bdd4b71a3907e62d081f9152a48dc3d886310cf60e341bd86e70b262a5434881f9107e0c9c63b83bd0b461e6465e9523199931de2d293a2952b168c318867b071a1b9c1bd87990b2607e441f95030d221ec419386050c1e1694151829f29860814196807f0106089c29394530166024c1658d130f3a106ca5b94fb29ee055462f82fd031632446478ced193520fe0b584b70a4d07e62d186310cf60e34373837b0f321ec430786910b4a0204042808703f220fc151829f0166081401393af064d20fe21084290812021c2d2826f077a32dc65c8cbd199a330411d804b107e4e14a888c11096e039c223952d18e2053c645818d22c120fe65c8cb70d2219ec1928cad29420bec6458c51031652ca0fcc37b084210a420480870b4618c433d838d0dce1e643d8860d0c1e1a442d2844508ba2a541938205053e0ef465e8cc1294e32b41e08ccd04de20fc2d381f90f8a0f5a54ac5a30c6219ec1c686e706f61e64306845d0b26155c28e84210852021c04280810f621a442d294a12a5a0c949c295310d061a3c28286050c1e16842d2822105921e74307860505921a4491f83bf03b206cc32d8cfd1a0230ec6738c91065e0ac454a4799884a31ea1bdc5a30c6219ec1c686e706f631ec04387b10f3216842d2822118ee0ef465b4c7ba3da0f9a63bc631071a19ec37387b106f61e6430786910b4a31dc1528c7b048a0c9c1024c7b898254b41de952898ef1a441c686310cf61b9c3d8837b0f32168c145950f064a314c1de95248f33183c34885a50b4619ec151829f08a6543c8de8327010e08121bdc7b10c6219ec1c686050d1e183c2d085a504de1b4438186ff0bb254ac1de82a3053e00f407a8c770936514c266950d0166059c013809303b204949a4819705f207fc10f808929fe1024689837b1a0a1a44307923f1a4633cc696879919411e76348860f247e34a46868d3519f232ac3ccc2ab065e2a521bdc15d18be0d0c3ca87990f3a1eac3f6850d09a6050c63d837b0006040492c8c9101be30ca689c6910c1e48fc6888cfb19d2344c64a82ab069a2ab263bc6910c1e0e3491f8631053e16842ec87b10cf6169463b8327040a0cb4113952f2a6654c42d085d929fa16842ec82fd1a52347ca9ac49f17ad54ce68c8d2305fa3192a97d5030b421764a978d191aaa31946798d051a5a106c076815500920cbca4e552faa0616842ec952f2a6333ec32d8d1caa5f183c30282c90b4217640ae8b091a82343469a8cf9082a0aac4518ced865e33b263bc6310c1e0e3415180f5053e1ec42d085a504de1b44a90952d02ce4814a0681d905f203ec110819718ed2a561a68a9499db03b4a4e4c77a9fe31dc63d8d550cb6341263bc60f0c0a0b2467d8ce91a2631dc1558335154531ee0ae83430f261e5439f87ab06f604cc198833319d90dee63c8c6f18f60d341bd552b8b420e342ec87b10b4a32f466695232a562f5ca608c512a4254b41109528aa5b057c0818126aa570e343d885a10c6219ec2ec8ccd197a32dc6619523008208ec20a803b02ba1a3c2d2849b28a61334a9682f903fe048c09083430f3a1fb428684d32a5632cc16c821f028654a2a95c60f05a60a8ca86952aaa5b52541969528aa570be4090834324061e640498c35008a037c92c55299962) (q (ReplayFast.packedGroup 6 0x7bc923849b00d2019407d8cfd19fe0be417886a902420c2ca3391a31dd2171c08d90c10e661ce439e87c30fda4f5486181712ace14940408425217e0f041ea84452ae256229eac73f0b7a3da4034806501f61354a98850b032e16042be90c6a2ab008c00e802d004e07bc923822719fa33fc9ea8ee922aa430421195af212608a48318205277e0c2a9eac1212b7145562de8f69044e4f5417c87cb2186135411381ef093616f47b4806900ca01843e590c3068e05b48aa901ca7ab043c0f7849b0b7a3da4032822701f6009c08d87330e7e4f5485f831d218654c40cb955d068e01f40b680d1203a5604735555d804600740168027248e0bc4086431d884e33fc0b8831d2b45523ea3385dea7ab07bc2de8f69044e33fcad490c302e2568c214831d8f96177c9e7946683df0c7477495b303de0be4a4790c10b7a3da40179545217e56a49ea90c2863b56cc0f782f1044e00b467e8cff020e0c74aae8695212617062e08220ab53135403480652832127c39987390e7a1f243e187ed2b52142aad9c1ef05e2523c2de802d219256cc11a868520c60c6408655c5a7524d22ae1c18f2b83073c9e18754ab7f165486255bd9b9a56ee22990c4ab6b009c8ce41ef844e00b40f790c9046a56da0f7d5b5291e430411387cb03de430aadcc169068d5246a48850a83df16f47b48227005a00bc67e8cff040a418c1149093044216bc2e091d71dd207bcad247cb82e20d1a0f7c3c100d213541fa87cb0e6a1efc0f755b5a91e089c01686772b660d1c04285e2ab67089c864822f212608848f585c8ab5f170c11055ad89a60ffaa47d5af291e3ba4ad69590a91f089c0168cfd19fe05a48eb83472aba523c84955adab5e56b48618227004e008c00e802d19fa33fcad992912b6a424c11085c30d7e432434a823505e256de1029062ab6b56b486195b309a616f47b4806900ca0184017822f2192551485f849f22ab160c8aa9564ab6716f47b4806500c2089c2c195650eaa1cd49e68085083e0d1c85f82f9283156be2de82270cfa19fcad7834702d20432ad8c21d212555960e781cd031e55946e655af8cfa19dc67e8cff0616418c11482352126495486455ad82e2108429195ab89c2431a577caef039956a603483c107e211bc1ea41ef80d20194a0c849f03dd569e0c49578ab4b551485f55a382e25686214959faace1492acec1891b9a03d4accc4530165564eac98dccaad705c421485228b7b089c2de90b302c655aaac9c4452b0703d40594d9b89a605140d890c68b7b040c7748fc100ca089c07d802d005e33f467f822d046608ec8499063219208842e185c121821f4419686a92a8a42fc2de808502ca0584861901d093e060c9f184452b0516f611d90c9044e00b411690930442170c860802f0466418c67e8cff0b821f4419686a92a8a42fc1e082f90b5e08740818d9b0b7a3ba4034806501f6564c861849f02361ccc3e483f509a6051486381b52691564e11d90c9044e4d5aac7c183203955aeab58346ab1b045c8ef81c8aad7058cac990c92b1a0be40818ee91f82042c11380fb0046007467e8cff2b32424c114906306161afc0a2958f2ad602240e9901cab330be40818ee91f82019403080fb2b3240740c181170e6a1d540e4819d21795666113802d23d6087417c8027233256640d7959b81e20342accc2a902063ba47e0806500c203ec0138e6b269206a49d1872d0e6e045c0c48dcd2b2f03d48ce559385f2040c7748fc1021603ec67e8cff046a08ec83190b32b260c2aac6c227005a5634864822f2b09563617c81031dd201a4032822701f6009cac685deab2b03447355593aad656461dd901caad7058c03280610306045c39a8755039255ac27b90c6ab1f01a403280fb004e563604084230852109c86090c3217e127c08d87390f864fc4ac5c445088e56260598dccab0f042c016830b040956161109092ab07055c017957f01f6046439a875500c2160c0e7558183363f02abfc49b093e0f9485f557d8786107c1f2557b81ce111c0525579811e0292abbc3bb216555d620683f0a46b05340cc9235026955ce2458540aae3111c86284b3217d55be0a7823b02660d04ab6c79b0e8d55ae0cb8199028a3da2ab4c42107fd559e2c690c6aacb065c0cf9563a75239aaab0c09301de02caaafc10302852236245853c911722344458088aabb08b411490b30632418a9efc04b27bd556e00e8023011155660f082f6aaaf475c093430b86360c2c34a53c390924f0aa07c15505fa46aca07811caaab01f404085250912149aaa9c0470332496aaa8c4e107fd553e22984b307c9553602583c12579552e1858204a7ef054c9fb5549812a025c30b5547806e073c3aa87570e6a1c6400581188fd714443f58342aa8b109c1f45543856202faa41c23d290555063ab81c8aa7f11a4060553d810605121bdc03706f554ee01b815708320dea4e2c1af2751263e4c7896d06d62712a9cc3c10b620fcaa9bc0ef233954ce2448504a7b700f407a808885830e3c9ed42bd857a0b0430b47bd881202043de93f1088a02caa98c4d5026954be07f82ff022d2e861168ba0aa57072c8aad1550a1554a62c581d8aa4b05942728140aa470124a8fc7172a371e6c19f5511810201fc1f4803104094d9e01c8151008e10749b354fd84660cc419f54fb8452076c0fb548b81d2) (ReplayFast.packedGroup 6 0x3849ef872d27250c6e77481552166054cac842a788d2431c73581b501a1084e77480230a46084c0a98157203a4f8c86142138a464f54153831b20c63ba401b806901f6008c00e8213218610a49f1901d0b7e0224acf80d901de134c7359581238220a47b484e91f824304048840d262e54fa8e0c7410e7e1cd43a981190396126c2c085268b7f03ec0b281711ed242cc17f81170e761e6ca7e90bc8b7b163428e42138a464f541538ee900d203ec00e802f0b7a046439987390eca1f0c2df91c1088a56ec85f8415275e4fc41ea90c10032108c8d292550bbe424c2d78213042a0aa4a10901d01ba5414735542182c205b494651c19dd20a9c9ea8523005e16f4a6985bf80d203ec06c953a8b7b126c24f90bf218a109c22983e48a473ba415393d51b9a148c2de85bf2186055c8e085e2a80f0ffc86051c180d203ec20480e706f516fe9ea806901f6008c00e802f08524eac85f85bf1ed2052c8e080892b3e03641bd840b2b5643028e0c14b00d205bc8e0901d2182102c9fe45bf88524f5403480fb004600740b2808901b216fc1bd840b218213a4acf45bf9f82023c00e842900460594044806702a6055480e90b30b7e03c4ad18e6b09a613a486083c1284116f67748cfd19fe16f40a5815702aa3da486190b3280e1f422decdcd01ce373429182a701f63ba49ea8069005e0dec20485bd088a557420a9550aabb3ba41538dcd0a4616f422293d501f601a41bd8409005e430c20990bf07ca12cc862555187ce42fa2dec0fb02321ce439280a5011e3f02291cee9005e126c29190c3093e5692291c49b054e0c6c8318ee9218a10a42de8f6902ca148a2dec14b085200dc07d955d203a038caa8811705fe42cc0b885bcaaa3011c034873924b2470420690c08b7b149c2c390c6854f3ba415385bd2aa2559e6e681891f8155762ca816f0a4d5546013802301ea02cc9f190c3093e56ec85f53e388525572869c49f2afe114c85f42a79dd20a9c2de43f583063f02153cee907ea0c6c83190d31f810a7614e8603054d434e8ab8f69029601a401380230312373486293db01ea4674059959d02de05b41378445217e430c85990d305fe506439c87610f8607cc00c83d4a2af008c7e08183031240746e6816127b50fd60408409084610a421390c1218642fc0ab83f51ed20c742ded58f1f810fd621490c302ae109c85f842321820f04204808101f6009c26a85bd0f921cfcaba8321aa6211a41fa431d806e01a40138fc1031237344e280b31cd61114ab3431b9dd200dc034802700460c6c7b48fc122ae0c7480e81612aa24f8c19081891b9a43149ed80f5138a02ccace84231cd6111485f90c12acf0384aa653e382c200bc24d9545217e127c86190c50852165429343219dd20c6c7b4955127aa0c7480e816122ae01a407d8027003a0c841bd90bf01b2469486093e301ce1114ac4555199fa33fc0ab8155218642ccac3940789d6568a9eac02d2aa10c8618d8f69063a40740b091571dd201a407d802319fa33fc19085f921820364025837a863b455c18d8f691f82042c7748069005a00bc0c193d5217e109caa283e7063a126c102844505f21aa4a0394651b99558eab18dccaaa3012c02490c12b5e424a9ead55122ae0c6c7b48fc11dd203acab390c302ca10a49ea556781d6060c0a9806901f6009c24f858306f6537c02283f4aaa33ba418d8f691f82060c0a9915700d203ec017808100fa03649ea90c3093e0dec02593b9a1824ee486353d59dd20c6c7b48fc10306054c8ab806901f64f5424d956706f6149402584e921814f5618d8f690a47148c9dfc4e5218d455e18d8f69005e33f467f840922ae430419090bf082a430c9ccc4e907fd47062119155805e5544863473d80fa0d1a2dfc07d27b6111c6e6431b86364304097802d040a0bc49ea802d040a108c0178cfd19fe177c2df830b092a0ffa2e0c0270046007401693988643108c0138023003a00b40179545248e081417886a9277e1a5218dcee90296011c01b806901f6009c011801d005a00bc8ab831b218602ec85f84272a8a0f9c24d9247040a0be4354811b28ca1ce46e680e724b102ee0a58037005a0f0419084d5008e01a407d80270e661ce43e4873f24b20fc4a9880d901760fd60cb95948637455c2e08ee90296011c01b8069005a33f467f8429063a42fc1e0956b0e121f24102873d05e20c6c8e085af22aa0fd2ab5c023003a03640448171291f42cc9f9c3312179455e207840b21860c7485f45c1805a170410247bd8e7e04da2e0c2f11dd21704861831d217e0f04214814b01f633f467f873d063647042d787bd22ab134c8aa47bd826e4fcc1fa431b85e210a40138023003a00b4ab5831b0bbe4a4499b473d85e210a467f86a9064e523cad1431d885200b40179545040a0bc418e91568b83052c07d802d005e4f4c3a087350b8242fcaa2849b040a0be408d45c1a7a61d0439a814b06430c84a0c45bd8296011c0348027084e42fca0087bd1b990c8617c820480d301a4859823b219208cc831822d2126089c0168cfd19fe16f42e083208b7b16f439e555d82de4f6a2dec0690b7a0bc49eac3270cfa04328aad5670a391cf60168069216608cc8318227040907be1429415016501a68aa90c9046a418c0168227040a089c0169155219208bc8498221046a418c011801d004e))) (q (ReplayFast.packedGroup 6 0x2ee2048081003a059c0818f69008e3f040348027005a054405d90c1083e42fc01d8213218e48743848729063607640d98e6b217a4e8c154821d0122550c849431b8b16431205dc01d02063da40a880811f8203ec01380bb0e7e54c4109c197034a565205dc0bb217e040c7b48151081202040238069004e1f9205dc1031ed213540a88409010203ec01383c101761f2439f832107e102ee01d81031ed2054402380690e12029e3a490c6803b02ec9178161014e430c7748725093e42fc00e804b008a4304735841f018703c4aad401d804e3ba47e0922f014e430c392849f217e4314ace80c30426432420e831b006e01a401787151092007404080f52afe37340f6c4452af1007677480fb004e02ec7e0922f014e430c392849f217e4314ace831b0426432420e8069018600dc92c8739022e0be438a88490e121d9439481610046007401680892b32107c6e690c1011e028c137820120c60bfc0f690b32332455473581af019e0aa4a049405212545560d4953e8e4b48bc06180bb1f82084c86480a72186107418d8ee9006e01a407d8027005a1c948ab8189010237348629583138a56642228e6b217e011492c87150e721efc8aa811a8e4b02ec91781610186084c86480a72186107418d8ee900d203ec0138023003a0dec08c804b008a00240078739218239ac39287c301e2022420f90bf2af6564c1ea522f818602ec7e082132192029c861841d06363ba4034901d0306160c91790bf093e551a917cfc10306107403480fb245e0dec02590c1218e13d4967522f8b063f040c1841d006e01a4917841f21824a360259216a45f43147e08183006e01a4017957f21a611146e6808f014a1c8c9ef93b88a1b03740718e6b0a1a3732061c0c3017516fe0d881d88a1b06d49d440c381d6039c070901d1b9a271473540bb8426432405390c3083a0c6c774806901f63da402380bb018642fc24f837b243a431a061c0bb1ed2084c86480a721860c6c774850d0186407420e8047006e01a407585bea38349643f4850e8b7f160c90b450d805e134c26a90c1083e0ffa061c0c30176084c86480a721860c6c77490c1083e107407d802f0a1a126c1f4450d823248bc28640c381763da402382132192029c861841d06363ba40348027018616fc9e9873f0fcb4314acc94011b9916fe7b485bf04260fb401691eb044217243438685021916fe849928d066a46621ecc5af0b625612061c41d006e01a407d802f0102036407a80f127be0dec6e68e6b0e4655fc0468445014902ee7b480470426432405390c3083a0c6c774803700d200b42df90c109aa0fd480e80bb217e470406c80f501e24f7c3848dcd1cd61cb43e4846901860fdc15485b12b6102ee05390c309aa084c864841d06363ba424f83c10176418c2d383d90f7e1f9428651c18426432405390c306363ba401391c126f64f566e693cdab3243129bdc2132192029c861816d2166011c20e831b00d203eca00873f27e604da8e0c047083a00dc0348027218a56646e680e72802496439f87e91052065c0ec85810a1d16fe7b480270b7e020420f90bf2b16431c8e0921d81d61d2480e51c1814e430c774849f008e084c864841d063600dc034802d24b21c5439c87bf283245561ed82f90b4e56da3a4c0e701c2373473581b3275116fe77483f5203a4f342698f69008e084c86480a72186107418d8ee9006e01a407d8023003a16fc09a87470e8a1d243cd92590fda0364044816d2166143408a83428b7f3da477481971f8206240d295628a3f1c24208c73f2b5a04d2053c0a7218210848aa41efa4b21d640e540a7814e065c77491c1203a03ac1fa804b00d2084c864841106363ba401b91c124b64072053c04b00d2084c864841106363ba401b91c1203a03ac92c873927be1c8c07d802f0a3e021403e8171216607bc85f921d06f6029c24d85bea43b063c90e40a7a3824074075831b1dd203ec016802f022e0be417f9063040209bc053921d9b9a553c86241ef9dd200dc025821321921044034831b01d61c543df802703dd147e77480370096084c864841100d20c6c8e0901d01d61c543df80270a3e556c21290bf03df0f04ac583d7009601a410990c908220c6c774803701d6496439c87090f9203ec013802d19fa33fc2d39063040a080c17c8117031e373486293a903de39ac23491eb2a72424a28fc0690426432418d8ee9006e470480e80eb27be1d5c040851f0b024874ab28f68a43b16048e0901d06363ba48ab81ce8a3f012c03482132192104418d8ee92382407407580fb0a3e3da48ab837b0936149a28fc04b00d2084c864841106363ba401b91c1203a03ac92c87390e121cfc7e0819927ee20a424d851ea3830c6c10990c91dd200dc0348023003a05bc20d91c11ed2011c90e90c1218e163c9d7937b27b602246e680d901e25004735872908d2023406081ab21794dee0b7937aa75f065c0d98fc11cd60384048846927be1cb4060521da18e10840b784e10b1e14928e0c16f2382430421084e92b7e14928e0cfc10426432420d816f06363ba401b806901f6008c00e802f0096148c85f842522ae4f6c0448dcd01b2023c9ef837b0e46126c05285bf888a0f92291c04b1f82106c01b80690a4637340c4808f01ce4874abd45239f8205bc01b8069004e03d415390c50b2a07644e281971cd6) (q (ReplayFast.packedGroup 6 0x50a1edc41901da1c220fac4170b4e02cc8ce844504de0f6c3e281f4a75718bc37344b18962131434a539989aa040409b537b810e021410e9301805a050a977c04702a21c620fac22f0b4e076c0fa52bf81e6034ca7b9296a45f099c1629296a43b0574288519f80761f0438c800f07a91f5e3eb847e80c74ef4031519985fe04728abc721039d45563aa81c8a2874b1c2ec50d383364e8a861c5fb0c160a7a3c1c7830eb143061778032a17f07749e25093a7d2132498085009f8352441ea4dcd8d9e4bba6cdc0f3228133fe95f82e326310b3e04093ac858f0b3c30582c6856f18fc15b4833a3a61a9c30186e68fcb096c16c949b05451f2642a91f88f7714fc2a084910af91d0674984d51d1916f61da8326827304e422c452386de263222dd3b108b514362d183e8882312442b6853a87ef059c09381070a810d0e24b854086371a4c8a1946c8427096441941ed9d2611a489a41398c66467423140a78ade467a034c14b2795007609394670249001e00380870106084c26981ed0426134c053801d1ed2040c77480371f82001c0438069005e0c6c09c957f088a43148698dcd01ce569c39187190096501a09cc213014e00747b481031dd2001c041806901f604e4860804b218e0d0c1bd850d1b3640721a1c01d1ed2040c7748fc1000e060c80e90c50362162c98341398426134c09c42138686084c860801d1ed213d48634343805e001c0438213280d0c760179398863700bc00e8f690216042418d4213803a3da40038083010e00bc67e8cff0426103c20590c3217e4eacacf84eb0fa1084e053801d1ed2040c7748fc1000e01fc01382132126090c864834303064074862959d217e0c7424f852321850d0e00e8f6902063ba405380070426424c11e9063048242cc7e0952f003a3da40818ee900d2029c39d879b000e084c8498241216608f483182a785fe0d0a109c00700fe009c1098e6b054e03421f9c26f040d0a9e00e8f69036a431a109c01d1ed2001c03f8027054e012c053801d1ed2040c77480371f82001c03f8069004e084c1fb85b12192092412790632166038492c87170e721d8ca97841103123732109c01d1ed2012c05381031dd200dc03487c901c21c22053c01d1ed2040c77480070106021c0ab90c3277e567a00ec01d000e021c2698083014e07b6acf90c28273001c017808707fd029e00e84d3000e021c01784d5280d019e04680db0149007600e901d000e03ec05380670296053c0a88ee92166430c1208fc1212607b48cc81a7066a04e20f6c007049e432412390630482424c03f8087004e00bc3a387410ec61efc0f690bf0b4e562c1ed94fb09360be490241ed89760fa2053c047000e01fc03480fb004e00bc0538ee9020a041c7e0831b03da084c09a87450e7e02eca0093d5217d084e003807f004e084a10bc2850c2d07b601780a71dd20414083831b000e01fc03480fb004e039c0708dcd1cd64ea48ce9561032e09bc22281350e8e1d043b187bf03da424c11e824320c643248629599217e169c1eb8019803207d20f6c0fb01c239ac0738dcd2752065c09a87470ed642f419a800700fe009c8ce808700d200bca8282a904b6085c42585af049210040f640a7803a4074053801d203a011c003808300fe16f4414819707e516f63a087450e6a00dc03480bb24b242fc00380fb005e106c8648249049e418c85982ff2a8a126c08d441185fe4e1c137919c87e7431ca9490c4803b00747e043d983b608420f6d0c10b62432200ec047029a03ec0cc94cd0e8a00743a08849000e021c034802f01d648d42c190c3218a02ec85f954f096637340f683e4817700ec2099258803b001c03f8069004e00bc0c181851dd237340828107279a42fc01d80eb06364962003c0bb203a00740818f691f82041c0828069004e00bc18d851f1b9a16f401d90bf000e03bc9e640078b7a001c20890c9005e00740828107063602ec80e80eb02063da47e08199005a39ac3f290c10e4a11a439687bb07b20fca3f2c5bd007642fc00e802f083e1f941f284c121891f962de803b217e01a400e8fc102063da405d901d005e0414083831b0a3e56f22dec02f003a0414083831b0176407407581031ed205347e08199008e01a407d870924b21cfc3ac813509a616f486083ff0842430c2c181cc8e93108404445bd803a040c7b480fb017640740a68fc103321cfc09a84d3026654c486190c702d642f419890b3068e04842de4725812254fa208c02f003a0414083831b0176407407581031ed205347e08199008e01a407d87250e121cfc20881352182134ca9890c302d65682392c01d005a00bc01d8039217e418caa281210409104621180fb003a3f040818f6901764074017814d0332104218dc40908361034864831b2181147e0c2803501d60534aa9431b99fa33fc2098419217e147c86140bb803a041c0828023005e33f467f81670176556c9ed8dcd0636106c2098419081a432485f90c32182147e9d593ff0d290c6e7e081031ed203c473581a5011e00d406c804700d2147c860953f0e5a431438c81510636430a28fcfc102063da40d28035008e01a407d802f0e4a430c0a8851e8e4b431418dc595107d02ee00e81031ed202ec0a79576817702ec86184212182109485f803b08524324040801d02ce0c6c190c59903b10c6e03493af218d) (ReplayFast.packedGroup 6 0x121417586c710594cde2489336a5af0db496b555185b25542b29c63b2799594612b93ccac9f04ec0e881ba96a711c45a9564d90764524926564b8fa2051ab23c4910a86591c8ed56498c56518a3d4c7a906ad591e21d8560ac8b0dc4b149622ac87058c0a156418c76424ab1fd19705915316a628356905b1c4cb00884f0bda20b299ac841107620b48bb9334ac3f095c1b7961f0ef60d3ab1ec12b2c770bd41ae40a78876153c0535595885e5652281c56f230a140ab1cc57128e158de413918923fd58d631d91feac031b14375884f2c0221328b6c20722d91e2e0f893550f160c1ab01c62f2c055366172825703e20d54a6c8306a74f0e6c3248259274d58ce16a865cac6320b43f9852cac5f18541664411a8b61824208562d8fea575e21995d6ac57182c15156299076589e8a4918d2889589632386eaab8b0b64ae282a28b7319042dc549d846e5272b11c3710dad5886102829cac3f0dbc9535409847e5022b0ec399269d586e11f82deac3319ec94e8324ac2f078434a5615816a025c2a056138d7a1a52b08c56f23b5583e1878694ac1b12442b68542ac1715bc24886cd2bc64802b04c1831e0d581e020803f06555816328945b8d7a516aa9dc15f2a75453e320914eac07153c3735601905a489499a46698d8619a224bc819092e1502a19c23d043d19d6a19883a8cd319a433a882d0dda213ca2246698bea19a28c5c433231557fe2128526abfb19f4282449389fe13f42498400abf71b2c32891a8ab7b499493741ad82ea06b2ac4c5712b11125e24b84992b7a185aafcc1951b2557de1fe9478abeb19342e453478c6207e49a355f38d7a1944af8434b86962052af8c5730df557be35e84faabdb03c48a055eb83063f12af4c0532522523408655e7aa9202d2af2d1f725d519c68c68670abc7488caf0c60d0d29488e1779222abbf430434a55af8d361b0424195ae8ce317d4338834eabbb05ec0ba89bcabb7196c89343d78b4e0f5aaecc1891b65575e3258814abab05e4ac755d38306128aae8c05100a61732ae7c61505411da610887690e895736043821eab97083c40e517ba2f6072a252c03700761292ad7c59f2b5d57260bc8bf102ea51bc2b38a3aab8f01f4a6955bfa3ae04aa935c02f006249aaadec26704c600ca3efc49f20a91c7e3ef871eab77159ca3755b9804e049aadbc0eb24694ede04293b6ab67060c7e74a2f82f228baaa8c25b2aa65544ad8d1e9053d56be35a882ca64b47cc40482b30cba082c992550585de5412ad6c64d0d76172aa82c25d2a0956ae3008615054956a6131821b03d1116e231841f08b55696020803d0539568e45485d8937705d40bd89ba973f187c30d8b9e8c5b0284316827aab430914101559f9dd63f0c0c48dceab3b3c246f3818f207956563168814ab27065481e5591878a110aac7c4852b1710cc299546ba8d6461491f5589a482182c30a86fb0d0a150aac3cef11f8e06246ea4455889a115430b55859f9e40cc0c28ddeab0306440c98d80aaff10c4299557baa9202caabbc72907b52086410865caaeb03dc05b5571884a0fa2ab5c06b0fb611faab2d0251de2060c7e355639dfa3f3c0c48dde87fb014c1fe8032aabb05940a05553854655841635551854655849a4554f809e01340df554d85921bc4168554ba3a2477428242f385e64902aa3c62104f520ae36284851055550e2b39470a58347fc24392c110994eae2aa93aaa86f19dca1b52e184ba4b82a9fc26523a554ee0818140aa7351640a2815f064d54de31186990b5554c621d853ea4471a4c17892230a8554be29e853f093211040195529892e10fc29d551b80620f2c91c550583fa07a2a7ec69917b1486e107921b29bd53ae36394eaa9f7093c2f1544989225122a7bc0a106e636eaa71c0b5012a4512401c61b0ba2200ca6f477386ea095416a916925061dcc42352d5a5aa199a9a7d42d0ef64d3aa6fc5d10b695376172836925f550f61728367287947be0a995468fd705743f549a98a0e26a2386c6930e19453e361914ea12718748f74fc18912424a20ac4151f8152f6119951aa933054ca6f549188165532a08c15528210d4e3178352a52b014c94a514d8d8e45329e6c6b3279948d60809234a8db0534a7e545382ae52629fec14d27f94cb6081932ca7eb093c9fa53ef88524fba334c5ed0cd14a062fe9280a5af0bac96b52398c9a48e29d7c6bd275d4e660a89398a43b107490e519982aa4662a13c1552a5d1c960708724a84b0384a9f542182a254c21a1c43f068515261148548a833056ca71540981e6509a9fcc15327f11cae06d872aa77b08cca1248338d764ef23e2c1650f890e161c288328b8304842e05407848e552a9ffc2432b5d4e1e1149386a37b17f48de47ad830a1eb22ddc4230b751e8632187a0a70b09149c2539181da4e42414c14b10512036363880c825b059c09653f3a9ba1df29f8c0932a6d4fa607994f6a763107c9d853e381de54129eac425297922a635d88a8a7a718bca2951e983ba47a28f1c41f23c54a76020929ca79b0e5c3d48464a5af095c1cb834ea4731aeca3c514f8b3e453c91c51efa5ae51a2860c2f1218102f68f780bca79705e429853c584b60b229dfc5312312199a2f2c5e50bd64e9a9dec57311514ee62148526a75f193445484f50b991b4e12586d2a75b091410047c589d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5d496a866d25992ffe1cb8b3c906b174451b46a9a47a2cd2353c50917c9128e25186e90d4e1c1435386a9106a2fbc251863b17fe598c35484a30dd61acc59c4835894618ec5ff861b0d2e20d48be91fd08e24854a3186b3164a512459a5215906a11c48fe925d06e20de490a92e714ca5124539525d936651244cb521596ca51245a751fd906a5afc5ff517d894620d43538471174619f492e48358c7620d4426924b17fe1a9c9758bca906b1bac3598b2c905b1acc41647118d6213421a5c34b0fe91aa62518bff0d4e1aa438884a317fe20d4311917d2456128c34b93bf165945f641a8bff0c46128c9158b5726424bac55e883b229248f4596483589461b0c5ff859d0d4e2f2c30d863d086620d45c092d904a645f493748358d4e20d43fb88530e262d1a41ad5d513951c465ec92c51755161631d91f8894720d4ac784a30e022f1215bc2d5056d128e251883523fa563c33f85852d8e2d5a2c2cbff0d522eac975883b22ee16145e08485287d16165ff86a917561a5c96592eb108a1c444d181c50b0a2ee42b6960528b622a431b9214a59705d44d144a3906a128c50e4835adc2563c2518835259628ac33e969d08ee28c2965c4a3106a1aa451196db23f920d641a8bff23fa5b84ac786a90d2e19f4b698b5d25965a7423b8b72a597188cade8b6a906b2ffc8fe86230d2e4b2cade92cb106a47f4b70958f0cfa11dcb72962d072a0bacb6f867d0cf65a74afd961f14f158b659e969d16714b2eac786a92dc520d65ff91fd0c461b04b70958f0b3a1aa433e8259259611dc5988bd305d65a745e895d70f4a20d2965c25917fe47f431186c10b3a58b433e958f2dc247f45ff862307321a5c96589b92d3a11dc4df562dac5a49ba3d0c5d10f415b96564969d158547f6ac786a723f95b8e23b870117a55b86ac796d9aba65b62b6fc70117d15b6638096bb973611c45e255d388f211dc5c7558f97fe1aa45ed86a7180e128c51d95d317e227340bb92eb107645dcac78bccaba7574c5fd95e588ee2f32ae9c67d2c8a49762a3917289471a9c2518c0723fb1c045e5847717f1128e35491fd24ba1c0425185e7975611dc5e944a38e025b64af284850e022ffc311819705f21a5c9758843108220ec93187dd22ee5b6c5e296bb0ae64cfc5dc85090bce128cae980eb2dbb03fcac6c1532b195aee5ff86a70d521a5c33b86fb115217ec3048bc90ba216a41e796baadb72ffc24286230d2e4822b6ccbe92dab11dc5e055e58e0257945f484791731579635495e5172611c45d555e597fe57948a5926f171d49768fe8bf10d522f6c5ff92eb108649745c1883b22ee2f34aea89cca4bb2ffc31186c10b3a19fc990837f247e2b5412995d7179947f692e86a70cfa1c142b391fd2c8b2e942388bcca4bb19f433b96d4a42b4bac41d918d108620242338623157a268c5e4925d04b20dc42e883550cba19b4155921497ff2d04b698b7905d62ffc34b96d918021acc1cb964513855b663808bf32daf11dc5e356d58ae2484690886faada719fcb6356658d665992b68c3a12c8145368bb918d22995b3e34b920aad9b108c12485e2ad9710ec2a156c98c3a50aa240c64904b20e6c1b884812b255b1e1bf835cad575aac2a156c589ca14725ffc6a717fd5b0e2e88bfea4cb18a4335865f24ca483ab60c571254114ee24585450a755afeb31929ead7b0e34a2856bb8ab611629f5c43b2c19204e11488128ecf1d0c3b393ea811b023405f56b98512520a369c4250086013407986d2ad6f0bd492056b583163efab59c6bf2b7d5ac601396af80fa0492b56c0f708c55aae04b80b4ad53121c8e156a7aa6e498693092eaacdf1514b3752efa5de1e02b52d1df02395a8e07e837aac474ea415056198d225862ac9c69b2c450f5e20b83d685e7063cac9426984d20bcab33c6b12ccd4cf634f933c8b731abc2dc53478d924d1a5cfc61d173d53f634f94fca6ab189c9aa540783c2501aa0dc049283533fe34e8cfeaa4700e4a91567585b259d2b50c07f0bc55a7e3189146a61f0784a3e479f8f3e4c3a93dd27b20b557d635d95f4ad3b15948fe569b86ce2a12b4cc1e304495a5e2a796958c5e4f62978c08125e15a4e05a844124014f661c593d8ad231dec40552fb85d60e5497d568f87262a4ab46d26f134d5a2e36586bd0d2a14148e881652d131f4409f480b85d6202ab43c259069d176e2ed8601228d5a1612e821cad070f0c1f354c5a2c64894a624a678c3e299a99bc56f266d46a636685a10c9e46a2b40c5810e0959fe3c181c8acfb05c41df53bf872e5902091c6a9098e132c1f18122a3030bac0bc9181277d59ee21284cea77f0d5c2f885f7277d048e0918088acf30f3c267567788664f2ab3ac25b053d215637688550f4e1fdc24386670bde14cab39d1e309994bce979811aace31534446566f8ace2232abfc1792afd594e12b9652accf191c333566585d60e5c2f286d52cca599a548c36915211cf603f873cacdb1afc1fd84fa84ff09fc1468616acd7165c89242138c92084ab34d26f16b14d7616a935ca66f1b349119336accf179496a5665907617c48c68464a66f168499b4a2982f228a2b31c84d24964baab30c109028d597e30482ca88d71944235565d80fa0b7ab2dc59d26324baa0b6c16d03b15966027804d036d595e021803d08c159563189550905b) (ReplayFast.packedGroup 6 0x41d29e0c9cd161a04545ed537981c6054c0c781c8a5f71874915485b86ea0de442d52ed9d2a11a489b52698d7a12445ff521180e601bc29251e78c9a1aecae85165aa5254ba18ec421063a4f025ffc04f00a614125fdc6872a952fe62a2888c97ef0b641504be9ab121a1c349921097bf0af48a0474980a61d225e9c6150c06595a5e2c0f10e7a0efa5cdcb9b07460e844f34b9b95460e944ff4b738a9e1c123c4c6310dcd16b608a8f2084fb5834304945a84f321348b1884f0f1221443b892630c4e095c17283670d4207c49aa846504f20c0c13e83070b5a105c11c91e6967b1b14a21866f2bad19163818642856719141594b038c9247d2564c25f26f21b9a53cc37728c528c63808642937f063c6f14921a64e033a42ac19b1d09202e2438855298a0d5c42685f10ccd1c76243958a8ddf18c4b5e4669822a3c7a321c35f17f20cec37f8bfa86770cec5b98bff0dde2fa4b5d8643249e2f4a321c35f17f25aec3778be90a9e190c35186688c871bbc5f4835f17f25aec2a786430cd35a5458146438dde2fa41af8bf92d761c74b0183650c862fec4df833b16e60b943348bdf014e28c4a6e916512411c763778be92d760d7c5fc854f0cfa45ca321c35f28890e1e358866686bf0e1c53c862b137e0cec5b983710db20d7c564833b16e626fc1b8880a86bf0e1c53c862b06762dcc12b9269137e0dc43778be90d8e0d7c2b892152be622a43568bdf167a2fdc2cf92ed0daa1c744218483178a2f4c32192a12b2a2e6a1afca31070e29e4315833b16e626fc1b886d9107646341af8b3ca3171ad48c54387a4d226fc19d8b7306e2187436c88431076119c8c696e715920e1c97d8a30870f1bbc5f484db0416485435d8bf72be62f7c3569441070e2f12b73c9bf06762dcc1b8861d0db2202e41d918d1015577e25186cd0c1a1104aef55e18d9a57842a155e389461b34248856d0d7a578cb06466989061ac43345547a87a4594b3354458dfe2fe2a20c63d178919c636386d5108620ec33891fca4631674311923124e11bbe19d8b73137e05e4377543f90761b62377c6ef0fee5b9a97dd2fb16794e962d085dea3eb47d4a1f8665274950fe333865f23e949a65fd8b3d0c76187419d8b73072e1acc333884d249626fc19d942f16e51bbe19d8b730dde2fe4a1f92689017202c59e52698dde2fe430e94408ddf1bfc5fd833b16e62ffc37f8bfb10a61bba5f9c6b3288918663b888430db10ace1c9880b041e49a415944db84b6186219dc33b26522fcc581833b24862b2459e8bf7041e504c11284db230629e4aa390a0ad8f128c85f821d04820c92a3ec24904052fce5f9833b2826136c8c18a7906ba451434382ed0c1651f458181f120e2551e1b989be92435ba459e433b86fe2c0c1c18bf9230629e48b488430ee226fc1b284db06762b241d983b504aa0b54aa396c71f850cee132924105c22cf41bf8b0307062fe48c18a7922d220ec8bb88410f2226fc26d83b30e0a1944164820b124228c419d96eb17be516c5f4492184ca49041708b3d06fe2c0c1c18bf90d3a24845e256edaa924782b63c185203d59261018324ac730e0c38246ef8dde2cf28c5c643070d136e26d8b0322db0bb4b6344dba31628c426d8bfb07462cf226dcbc52c72462c5188b3d073e2b2432884db05920ecc8a244dba31628c48b68bf9167a0e7c564918314f2082cb248687266245a441d917709b615b45f496eb137d136e8c18a790d0e45a442086fd1086119c93193310c7a28c45ef85770d7204c41c38bf709b60fb4afa85cf26aa2fca26dc4db09062f4c9278471173559269209639a31628c41328ac9073e2cf28c5d16d17f21a74b7682e1167a59245fd8bc51242460c8b48a789243248448f963917d2460c53c8bf90c561b0442188411076462c35b917717ee20ccb548bdeac9345b45e28647167a1acc5fc869d230629e41ba9648addb45b45fc869d230629e41ba862b1242247cb768be92c724d8c2818bfb15922f7c32486b128c55bb659e916d17f2460c53c9169108618ac36096ed23162fec1d093631591462e2438bdf0cde57cc564918b17895bb6171916d17f2460c53c916910821a7436086b717ee5bb435986b917f620cc5ef56ed8d82460c53c91690d3a0b8c99a516d8dfe2fec8b68ac907422cf28b6c3832826460c53c82652a7e2c0c4df837322da2e6ca7180a1160629e45f9820703e236ea8b6c9bf1606460c53c93d317a64dd48b68bf2a6eb4dd409546198ca21862b75c1772dcf5b9c29856e98f462f12b73c43317894bb634c8bf2a3274bb429847378e6e1b5238ec2eb0d821c748c956078946010401f8328a527128c176960725251dee94e85cd2d9a172a39bc77b06a91c1e39b870700b2045ab72c23105ae1e043af8719001a07cab71c04910254d160bd93450ce614bab70d5ab08b958ce31f9632adbf108c200526180fe033a2d4c62324c216a2b6dc37f247d5b4e30a8458ad7f0ee4191569d87424b5291dc3a1247509f613e80e504f1462693791892c49598e21892c0ac5b0e941d0893aac3f44940d18e94a3f31c4c4c145b78b6e47e2aeac257100d563e9378bcca87f0dc44df539595460e5c55652cb8d6627fa962c95d247a260a92ed1f90eee17c49ca52158ae24cc28fec2592bad4656954926ea2fb4654838479f86e20e5c3cf466d86e2)) (q (ReplayFast.packedGroup 6 0x307c64e818d15352b465688c9c98634dbc07a8557233a2b5e013940c95a3061c54dc6e51a3d16f633d83b50dcd100e198949c826f100c09b85bd29d91ef62c48d3c8b7b16f42cb8d3a8b7b30c460f80f529862b5c6818ceb1a2a055408786050d1e183c33d8d2b0b7a4c1c0ec94c902c205bc67782c918fa34e426682ab065e2e8407e8a9b153e1e4c28487bc8b7b30c460f803d15ae043c302868f0c1e1a442d085a50b4616f40288225059a024c0d793888b7b2b5c6818ceb1a2a34ac6188c1f2986043c348867b19de2b44155832f0b7a2a1a618c403026e063c65e8195243d2b5e1de840329da04da201cceb1a2a043c11b82331a062e1466c413799d634540aa8c3118fa03f42018c1f2986045c39c81370ec22b5aa61cceb1a2a169417c82ff05fa336468f8295040d100e6188c7d01fa33ac68a8155021e039c09b811705f20bfca618cd8826f03f40238ceb1a2a055401b85a10b461ccc39c873f24b210243d5840d1a6e100c2698137066654dc67754c3970a340ca618c798cb63502618cc792bba1ce46188ceb1a2a055401b85a52d36340cb478cd9193a03fc08b82f905fa0cb4a6182071a3e33bc6a0826f052a339c60f88492a515a3eaee873919d65a3c68a569b99d634540878b8519b25a3ea138c9c98f303b40758c791a0557763b095dd15af03b40708ad71a06310c677967f847e581e15f9232abbb00dc6188ceb1a2a055492c804919de33ac68a95dd065a336417f885cabbb043c34885a10cf6465c1944c31881210642068c311a7154a604780e50145487e1da8d1ea3c30ef468142a78eae1e5c0aa8233054d2b5e2d280ed01c2039c6818c43183e2b3c9c28ad71a3e3364137854899ef009c09f4ceb8772340c2d0865b0bb23502673c049045e1c5263cc3bd197930c6b748d36970b1a4433d8289064e31da5bec29527e12b5e0499480959f024c8f04ab185a25aec1664a9381d259fc16b48219a3a339417d8d28900757740cc819b18610d8e0c1925a84172084105969b1705082e41088032e2a5bac5a48ad72e3618143078349243e0d8c105832f05920ecc688436386c65c54b75880306925c6c56b8b49243e2a4cb5d86051042183c1668391077e34440d7833118f12a4e41086050c1e339c16448218b4a5c54401820716922b5c2d082251526334441083490726581cb474a938b4a5c54401820716922b5cb8d832f19aa2a4c2d08b4915ae183c34892412e3d20862d085a5044a5c54401820716922b5c307869119a24904b478acf03e2298a401d71516922b5cb8d86910b4216949228b85044a5a3c5be8ab12e3a33a41988c731042200c66882fb19cf0ecc6754b7d95ae2d245c2839315a92b3e5be8393159d2e1616c8b852e2a2c325c2c60515ae183c16495372e2a2e145a4971b19cd0d8e51d8ad706c62d241ca8b8299cf54a4b8b4a93ac0e2a4a1b1c60f06c52e16302860f0b42465c63b82c89043339c5a48ad707260e7c1578a0f187206d467b480383d65bac5a48ad70b4256844108393170a2dfc5be869910055c56a8e971b15ae16842d29715044a2d24a949722ae2b5c6c302860f0d2216842d2867b05525c9416482cd0442465ca9b8227064a0e249f883b516922b5cb8d97152a525c846558c2d199a023c13981850efd5c96b8d82d907665862b8bcd1d29720cc4b8b56198c0a183c348867b2c320c94ad082c8add707e45a48ad72e361684b75838b0bb254a4b0c97239a3a0cbc67c572199aa3394197953719a15bae2d281f9040e2d2456b971b0b421764a948d1d065e33e4b5d96eb0dca3562b5dc5a10b4a08fc11054bba97632dab4dc69126c5577663881a5186928beaee8a2f1291581e56781f1148954de2d085a504860882a74c6910b4a19ecb038325064e4e14a74521fa43e2e14b4d8b0e95af16842ec95291a692b46302860f059120860fc85a105a60b645678ad715a2188cb5d8820a97752ec6584821904254dab8dd5292e355c7e1c9971d96fe083c558571b8d220ebc307923f0c0a0ee4b8782c92a3a33e46948d0d1a6a0aac558834d19552b462d08ad10ba22b3ab8cc56b26595c5ea4a8c88ae2b32cc6488c17030a2732b88d71119815c4e20d84191aa95c4665885b119995c3e2d085a529115c362d085a308015306a608c50a99f533c666568fad1e2bb28aed15d2e17063c0c28c4eae1309349d255a18b4a5682b83cc13088e3362b82c60d0bfa168c63d970388be0f9ab80ccb304e232e290fd21f06ea0dbc576515b8b42093c8ad56ffa8ca0f9ab7ecc11196609cc65656fb855a32c2b7ccc6f1866067c64556f7995a32dc17d8cb8a2bb457462856f5847e48cab75c5fd0c1e0a7cb758d0cade7341c66f827318495bc6119823719a55bbe1e784ccadd719ec34883251a3a339469482fb04e2293ab74c5a10b4613a420156e7897654bab6fc55107cd533ea678caca8230bfca0856bd85fe3372b5dc63f0c722b42b2bc3890405580e69b84471841575e077808886070b941b58302aba3090c919558b8b421776040807f0bb956262d085a32dbd552e31c8699103d54a62d09528aa5f109428655299802174460254e982064a3a144c5a505125682a72d4e51ab1537666f85a71a755316306868f0bfa168c33d842508be132c1f5545b80224fe2a22cc4b1a6a0abc6865441a9d233e283ac2fd05fe) (q (ReplayFast.packedGroup 6 0x51f45389307035e06cc27f8bb30da529c6048842727491b4ea528c290da6342c1398ce09027109c39d8c612e12183c2fe83b505451cee078804d084e5c242d183e72a8a183430785fd02ce13042fc845f27e209241da829e8da729c42d48a7487c7082c0488c3507c6109cb84915b0122082c61a86d307c6109c9d28cb7196608dc0768c5102aa00dc2d195450936109c1f3804d008618342fe85a5048609246588cad294e01244098cc327aa117c049803301f6046c39c873b24b252f48db83332dd231c2409c049196603b462880370a0e10646308bbb10251b4e2d183e316aa55121f1d5070da6168c1f180e71822543c66243e3977e32b4b3f8cb103b603cc36996e71986333420d82350072013402185a50b460f8c6088093006603ec0818c7102a2506c19a8cba87c732c40248ccd083632b411a80390b460f8c38b876b077232dc621809f1962333411a860d0bfa117c26093b12a5a5c449d98c7087c75b9c661815d02a232dc638824b239233641f1952c99b3168c621c3eb16ab130466246d3999a106c6288b551822039ca838c4302aa055c65b86d31985310e5df8cad2cfe32c40248ccd046a00e42d1871510921cd464595a72776126c22283ea96ab2d54ab04bbf998a33345df8cb70476106c2d285a327aa330c0ae9507170a4e1414495a10982304465c826f07d64ec464580e7088a33040c6804b22c12efe66685a5048e536ca84820305f20c546288bbf1986055c6628c4308a65582621c037197209bc20d860f0bfa304415180e7032a4f0c673960719612efe02680430c1a17f42d1842527aa05c41f395d708bd2eee2d2826f28fa5bf25dbc5a50b4601340498033176b1a3c34881af02192ece07886830d1e16848b584ff035e05840ec4b8b883e5b7c9d8420b84162e2c04885a123c61764a5b8b8d88d2352a5c5c20b13452d562298cc49537052cb514a0588920762414c5690ae607623eacd4d09aa320a3a1c36f0da9190618085b195c62bd41b78a488b1f1a3c2d1867b07d60f9c21284ca841702441058c8b0b1e33142d193d52a1e114c6308c5107ce062c0408cb9016e0a3ca83458f8b4630448ae8cc518fa130466095451885082e05c80910b46082c2c793d518fa16c43a18641098214341f5952d0faa16042c594a5197a2eca3ead52d0172454c0e087d50ae24d0a3eacb730ae919060488c7d0c8216c23a1cc7d27aa010c341868f1536140494781030c830ed4320818b0312306a320cc0b031a31722d8cc0f0122163c64f84690b62313c0ca83b5192d18962c585be8b63327c9ea8ca10d061a3c2d085a309825514a968cab0a0231bc26a8bb50ba22eda2c7c0b9008616848f185b100e6109c21294c5251e03ec0818087077a5324a7f858f194516c630685fd0b465c0a2c7c0451a8a30946a68c83006a036c20781a502a24a8ca10444980861a3c2d18085010601bc03e816f0a1a1d0c1f3420b812216848f1809119b234540488d0301ea027c341868f0c1e1a442d1858f27aa162c22983e7016e02148a981f90b7e157428092410ae2082c31286b1179616842248b8d17162d2c32086230b6111263148829108620ec3ea914925ba1122414d42f25d62d52312c5a1176a2edc5c38bbb16a2189432086af0b631a641b894628b1f340c07a85b12dce10942c7816f0b7e07640cb80e10a4a134c6518c6719064e4c8ba88288e87048c68f45b181ea328c6a687430b6231840b3859103b116c66818a05194635343a1840d01c2111407a80450b4a35642d88bbf040a337c01c82351a3e1434902915318ce16040ab956a9a3f1a3c33d83e30996059caad8124977f164498345b19a06328c6a68743081a03d42d88087177e126c2864743832e06c43928c830e5a04043a19420977f089c04182f91a9a07642c083450fd6346a2d8cca30d1e18342a0860f0d225b6c2d84a058d1e18342a080f50b4619ec1f583e7016e02cc2658085010e109c013812525ce328c2d8c5b10d061a3c5df817902ee14040d88a04977f35342d8817902ee2d4450284d50362320a2d8cd590b4216942d88bbe9a2b024407a8ca71a3e349c68a8d5727aa114c63080b71ab60a3c32d8d0a9a2b168c68a4d1f8b46062c6348d15aa1e355a681c5a123c611a466ccc9f0b463364a878d4499b3318c0c583b51a4132f62348d468b531a642d44bb38b2e2eca64ec16f03b131f620f970c98f303d40ec4c618d1e168c33d84272dfe5512621c469199a1684568cbc90ba22f1a3dec5890dca15722d8c5b1044233d2048cd3b0f7a024254dc6830d1e013c0298500946f040409a474f809a4cca2efc407085506069b394e0826f15343824091812232f451b85a10e0a17646a08ad1296d024654d813718c216840b385df0a5234f42d085a3032e06cc0d8856f080e310c64e8d2b18fa34dc0488101076a347c1a681810e9e1cbc39245df83b2454c98380f90bbe31e46814ad195a234ea51bcd3d153615b42d085a3080e34dc09b8c610ae254ec63e8d2b19b232f40d08a37144e0fbc50e4cd99a7a2a6c09b8c610ae2059c1de81d91a06562c63c4a9b953634e42d086430bb2160c6a08cbd0cb6478254dca9b0dfe3362677c103240533aeadc919c953716842ec8d41296e1c1469d8ad1153632f266cc13718c234ec618c4b70ab5307e0da8500953704dc63081f91862) (ReplayFast.packedGroup 6 0x1f641f9c7e70a210a260c187da811f03ac1054067812216848f1820b012203aca7c815b2e26168c6a5804b011e30b401a873b0e2a1c6442487570396065c144850d07d6020422280a500ce022c0688c4a8513082c0ad8091030253e40478c2d0e7603acb898d4b009600d438c87570396065c38a873500d6126c260871b18da134c1f193f902c603ec0a0408f9a96012c1058091030203ac0ad97130b46543c2298c6d07d600dc24d83f280d702440c097130416168c4098289011e01ac61680eb2a1e114c63683eb07ce00dc24d841f1a96012c1f9c7150e6a4fdc655406b81220604144808f0416204cb8985a307e6126c260806b1832316c0758453006e0f9c20f8d1700961c5439a93f7192901ae1f985d70512082c40997130aaa060404884c10936082c32b8c6501d601ac38a92670e6a4fda32bc20b0b06195a3edc0ff06f5195e0c080910982126c10580eb00d5175e2d089228aab168449385d1126101ae105871500d61cd43f6921d18ca4fdc65043f381220604144808f0416204cb8985a307d64ec422284531842308c025858301d6190c2aa85470cae54b4605803707e6245c2eb46579842012c61186830d1e140460684d5121a4702144c60f0bfa16842d282270cae08e411d8235045e33ec66a8ce904060a248dd4657844e16842d28d1d045a088467c408f811e082c071881301220604b8986570e761f6c24d84c123de31b23edc20b01c600d404893b1251a352a39dc20b030a32aa32bc08f0416038c01a881301220604b8985a3125a195c63284c107d64ec42228d4327be328439181850e75195e10580e3006a02442d1864307e6064c5c58657093613043ff804b18c5195e32185a307d611142aa85470bae012c63f952d18c5175e2d0806b0ffe1f6c3fd847f0cae2e342eb8bed180653f4ade4b8dad86174434d919517d50fce1f9820a925b023c10580e3006a204cb89818f07e721c490b408f8416204c04897130b4253cca7c808f29e224b468c823b07e6350c8b593b109ea126c9fe8c8087e708ec105818f01c600d404885a500964f7c38a87230e6a2e3424d93f9023a466400882f919ba0fcc0514b8d806a1c5439a85a50b4614341f58087088a02948b0801104de045c10196bc925b160c105408f8416038c01a8813012206042d184c107d64ec42229267011e06140528723125a4f7c2c18d42925b08ec8f64923925a17444914b55847208c411b8ce52a12347248dc01304211cee052808f1941102663e80908303353410580910b4617f40c0860d08be0f9c20483eb0936531c0ad873b0a161f9c3ab891b01d6073a39dc20b0122168c2fe81810c1a117c1f3841f084e1024043808507d6126c2c78d590e7608ec68d85a10b4a542411087988fd7304ca848c188e77134c5c694c70b4a2d5401a873b2a12081460c82f90fd52e36aaf8c7e96ab056c07594c70ffd060610580eb2a3a3564a5b81810bf3082c224cca30306319a0c0c1812a3a082ca6385f92a12112494d949509362d5410594192e26531c0488d59176a0ebc5c64bb58b4232846468c6f007208d4023871b09a613548b58c9e889317e4105831708922ece6518b8d830e3492224d51d2a1617e4a84951d0416531ca5b84488da7013c677444981225c4c10580430b4a168c6aa844902b6013c08186d30066024c62545f981225474b89820b298e010c2d085a50b46204c5c68b55296e013c0818cab0066024c62585f90da60aa49c28d0d286651025c6c20b2a3a328c0c38d25076653925aad50b296e112610580910b423224224923509a645aa0c0c0912a3a5c4c10594c700861a3c2d285a30cf60214041806f00fa052428683e70246126c2659495040a35646a68cdf0302320a3c5c6a10f152a960cd87248f071e0c16b4aa182b605346404a7189aa1c6a502c04b009233c23eac7d51a89204e0ad880f82b2346239dc039006a304a369c045041602442d0819b0bf2072c15487530eb21ca48f1864124b200e43928cda8c83089c91987988bf3066c8bd90d28b53312c6948ce5171a1902224ccab191256dc1f1cd55101e352a105c09107c616a410585f901e2013402186910b4216942d1867b08920ed439d96e7084a0ef42cc8089140a0eec5da832700661b4c066822504a11cee1da844901e21cec1de83bb0c1a183c2fe93a901aa034422f82a32c32009c092858e8e770ed4341860d0d1e16842a081af036613fc8b594a50d22183c91f89b317ba2d940bc8ca28bf30f8c10585a901220ed42cb83bb077a19ec021860f0d2217f42d285a30bf21304a87850d240a0a8c04396488bf31a4433d83270da6314c58485f918d91b4e30785fd0b4a08141039307176e0a8a2fccd291a1a183c2fe829f19ca4fc41388c2d032a252a105c5a907c6082c04885f9185e312c348867b076a0eec61f8327187a0bf458445f99892312c2d1950f181230cca5b818d076a30fa2d4c20b012217e42d485a32a8a130462445a98122082c2fc86d3084e5c2461d915b187a168caa285cf0c0a1a3c307867b099631ec62082cd2ba230e4155832f154a16a455046d3a7aa31222fcc091084e5c242d183e707c6010c302860d0c1e17f402680f10e761b4c9ea816f08be17e45db809304860b2406746d381220f8c39d84272e12168caa285cf0d061a3c2d2867b18c2132cb8285971026)))) (q (q (ReplayFast.packedGroup 6 0x10c58a88f291cf00fc02184c90a8a154c47788f50c4648ac4734b8b899a122c2ae4b1f808e4a9256ccad911e61f6c23c833a95b31f6c3748ad90e092c562a8846295b300f4021855708c52b3e2ce91f0954b07c4a7b4a0584ea419a4b1c487288524c67638db103123e9a496d2c72565249e1c087d886b70d6c2fb9344924706947a7491f9ffa0c0481549178d26133a486c6770d0a133a459c6930999204e7d28e4f1e8d1ffe76495d91f511f7e82587df1d911da61c687688ff70dcc0bc94d88fb71f6c49b47ed9ae63b040c28eac8fd7056477d47e78d7a4e7a3edc701123e11dc480476d8b3a205c3b692828fb30b64ad247998b323fb23c1c03f0086144c264476984b618c468943d780a2013430a860905a100662d3801907ad1d6e079961a83e722cc0248f6524aa07ca3a7c5430ab917163c181cc8523107cb4141f383e63e6202ac055001e0034005800900ae0c040ca8707288d07ce0f9865b1ee10a36069802b0052026404d91c52b9a10020f9c0491eca01147178c85190e22cc2e280491eca011471782bf047e03cc16f81f307723dea0f9c2931b1e0a447c180451c5e09bc004805700b607cc3af87230146064c1de8f4e83e701247b288b3001a321c64285c504de0a441468f831eb20bec0f945c5857e50242e292be8e774ef49da94268caf0ab416b45f9a3d64d2410e45d781c202ea2ded37f0946555a2c7c7d30a2312ac25e869488ff0a04971440985fe3c321dbc5612d96156a02fc0eb00be31c407683bd18e907d62fe85bc80c30cccab7405f80c20ef402f406183ea017c030803d07d62edc9d441f580be018406c86910cf607d41db8027233a1024902944d00c2017c0fa83b701b2009c8ce840903f217f43068065079e02cc22c81670b4a4e141f585970d061a3c348867b0ab607640d995e0881317f43068065079e03641db8027016611648ce81670aa207641de81f90d0618141f581b307e71bec38243b782ce1a442d2867b062a04941f5938507620c920fac05f00c207d418a83b707d703b40708c3a83eb542402f806101b2183c01383ad076e212a02fc06101d6036403283cf0d061834347860f0d2217f42d283eb1916040407080ed186a32cc02680932cfe0c54ab093f1270a2b3c658810d08b209bc6568cb9247e017ca508cc307e6092c4d591c9093607d4666842319763304280834d066a135458a43f399725bdca5d8ad906e2258a1f5c0eb19160184307869101c203b461a8cb32cfe4fc45678cb103f232e491f8cbb066a0d3458f405f81d632b4b3f8cb103b60be49c3875b00be32ea18ac03d0b4a168c3a7406181ce0182105c16703b101860768c1701d60ef4608405f80be018406c8335280502461e083f0811f1da4099406790921cd4a2d80a480cb019ca8e809100ca4f54a72406b8b421694113822129fd019e033809100ca4f54b73858f088a54bc24d820b00d630940718ca327ee4d942aa4067812201949ea96e718ce0244032952f09364f5410580671892328c6ab93f710be1ccc6a287291549019e105815301ee024403380652a5e126c9ea84252dce010c3478691009a024cb3f920301f604340b296e9011228146a28227011e10341bd41cb881a4962035c09100ca5b9c9ea8c6680cf024403293d52dce17e2032d51d00d6019c0328d55045e5c3c679406580ce01ac1f5806483031694a7f93850f3101960338181045e072c035820b0b06019403082270b4a5c3c62a8c150f32536c10182f904de570a0c0c1cb00ce0194030822700d6082c2d294f918da0604a6d820305f20c541378d2903220fccae08c2c87e701ac03383eb830216949c2970f29fd072e033806b2a120606b87879880cf02440c097130416168c03381cb0982543c6118ca10a3e54b464041cb80ce10246a181cb041602440c080eb1aaa168c1be8c65006e4f7c3ab83f309360fac22985d718450fce0338c6504160df403584090a1a03acb8982891941072e033809103025c4c10585a129e60fcc61181cb22d64ec427a849b098232049fe94f0839701ac19e83f30a22019c611820b01d65c4c28681cb088a11fc650851f0aaa320439187192a5a0df223fc0910302082c24d84c106fa53c438a818f10920294008837a8397082c048818101d6168c1f5849b09820df40e594f087e7082c048818101d601acb8985a32a1e114c1be94f107d60f9c24d841f0a1a072e144926680cf082c2c1806b01220604b8984090a1a019c105815b067a168c23f844507d6126c260808f07e6144438c871b0eae134c32b8c0b189a5c2c0e5819728b1195e286815b09360a24607970b296d0fce0c080912e2601ac20485a308fe11141f5849b0982023c1f3808501021434105815b2ac202cc013808b07e600dc14487190e36327c619872d09a61354a128c6f032e05021f9c15b18c6313c6178aa507e61cb223fc20b01d60604b89806b00ce102423f850d0416056c19e873b0fb2144432b87151092155432d83b919211f6604885a32a1e114c63184692ac230ba39dc18101225c4c035806708121434105815b0b4600dc38c87570bae195c22983eb09361ffa32bc65b0772305a2ebc20b031e073a23fc50d0416056c19e80910b4611fc24d83eb08a603ac288956a8aab0614abc4511806e00e401a87eb18151436b878a0488ff082c0ad808f08fe) (q (ReplayFast.packedGroup 6 0x47f2484c69b23291e2e34c892e8c4f189c3c548eb921201922ebc0450bad0c0e34e83028e8718ac3a145bf82c216fa312c1610c49045e0a581168eb703fc4754091881602421ecc2bf0eb5015613b8054845308a41ec47e78ada1f9a57bc0dd21a5023606d808c95b3128c97c4acf89463732192c4a306490cae251832a864f128c19346ab89461aaa0f9c04703e52a562b69268946703ac54a49fd84b657124d4c25b2aa524de3608cfe926708c4a91492f8d82596a492c6c52669245631c921a921f128ca9c4909821e26a2483c03b29211ec63d8806488d7096c235486f863e5ae2391c2372915045e07e8116802b111c8cf8723014a002400a886e839703ac0e54555888e1552480d24b22c60b94a1685eb069d23be351937090cf066c71640258c8611dc321802500e623bc1f388e910f601bc03681d910ce54340e28db3088e412a477c8ef08761eea477c57b11dd23ce2348f8e91df23bc026804f10f63a547ca81ab224923c6029804d1caa11a482848ef80a6013497648eb8316323a473c2ab04561d9a194c4a30651238e0c1942686c700dc074819d06c5236e8b8850e91af288c3218509144d20ae0b1813f028a13dc3e847cd80ca111c60e472fa2a61492288c16b0a2216f21f8c6b30c760e5c415884d0ccd04d60cc813481831cbc3e680c1002a0fc2468c5a7093e2bda467c23105560f62466c03501ce1c5a464c1b1027d231e36782ed28cd230e34d8bd0917b1a7492848bba8de55822aac0e30aa922e6209841b225122de15782ad214d22d67388e6505563a0a458c2d926920b1c8f490c2915f007c34687ef240d22ae2cb8558914f05440a790f4914328cc4fe83971411227e25182f1065522660a88134912f06148ab87ac8f4f11e45a945338f4e1bb43fb88470a6617a436c489584ca0b22449c631053a0a8c0ef8204818b038423480c4911f0cc45eb486f8076111c20992bc86bf17ec30582a480eb383476f82b11dd5007e480801f0e0201d4499847706bd21a630a845c90cb1874b0e482f8c3a1db61c9934e87a70bfc7fd42b3831e060c6cb407984b20aca03bc6a1268101d637f801f803e24da021c04321d60c047804041841e462a01fc6270ed900f67758dcf031e407a00fc01f007a01dc45e838d0c62344c12f88e3007e0da4437403f95b2007c01e838d0c62344c12f88e30736249430d860b04a656941698077117a19241c7882f0d5a1abc3d29325125d00f644c8ad905aa01dc45e8899124a01d41e9807905be01040f8803d181a418a01ec041007a36e401f8ecf076a21bc0c78ffa90c30bf476e4077803e2b3c03b8ad90c92226446888e3183259423edc63308b9007e00f89328da30c0417f8dda8813128c8bc438f85ca4e9a03bc03f00820e3cb5f95a480870bec204401f803e010c43283d300ee229c9df88a080ef218400fc01f0da20f4c56787db00ee227c1ba886880ef007c3688acf0fb622ac00f86d1159e01dc3edc0430c3a18ec1e9888f112a225c44986b307421a6c3ed92d49157010c45592a71076452491e88b50ee6233a455c8b90ee6241a434c04307a621a4457889711721a74455486987a61a6c36b883b229221a445888ab8dae20ec8a488430ee248f412a82d5116a4a0c467486987a62c0c44746d1807a010412f838128ed007e02186d115b221a41d088cd118e007c8c18894803f4a644218771159e22d41ba801e90d32344021964110cb1a6c48446d180860f4c43088ab115e229c94c883b22921b42430c04310c2236c461869b2da1218630e839b0f060dc402188690c761a6c849886090b71a6cb2047838736216a368c7131141010e02186d12491010e01e80430f06118c46488f28f071e0c5da8bb71192187431d855110ca23bc47588bb0d621b6c0bc837711ae2b3c45b478391921e0c2a884b511ce23c23c1c4a30d2e232401e80410f06243c36b836511e622f45e9916928ee2262487c83b22922efa464c8c92d9e18ec5da890f2cc62452487cbb7121d232641d9149119224542a28783177f243c94f89009193232441d914907a648f445848c9a45a2322581d23d11292b661e988b090b70964581462d86de47d200fc3d31142095403c801f043a00fc01e886110b6028431682ab1ad92b3e01f804109460dfc8bc4a9b85c62b3a493c69b0c524aa48a548f58c06117244dc63b0746424a42dc861022a22d242cd18d22920e7492e47fb8c76197203dc047153501de03b807500f201ec42d47db86ee21623ecc63b0ed31874a3143d387a62b643ed89090d361da444c87d9124e0d9447186d71076452438988d08ed30f4c31588d10ed20de443747698fb61acc1e98ad912121a6ca31864712010f4e3fd83d30ed222621e9c7fb07a600f402088f51136096c3198bf68ff724cc1e9892515b200fc020890911e61a7c60488bd03e22efc1c1886f11c604543fd89150a9e3b625dfcc09117a2b645df8c0d86e621ba5dfc909007e01045df8ed298131f6c1c593212d2e21bc471891506da23441cb81791fa50f4e3ed8933181224941e987691132234460693210716238c1cb8c1518330db44374c15808643fa606c8bd0ede21ba604cad912112efe08a886e9777127c8974bb7807e010c244851309992ed601f8043091615142674b8d891615142a04b158c76598a56ccad908e2240256ccad9007a) (ReplayFast.packedGroup 6 0x198c99746618cde1984904516185da26448b886ff13961a1c8b09171231657cc90a834b8d8e268c4dc89b30c7a1874243843328c2510c8e186610695462e4c1839312b9461661c845c930325e423b8980a2f74f4c38251798c621c128bac143036d45c64c18397139945ae1c49550872b0e544c35165a2ca0e641ca8958a2cb24e41c9893aa2c3457c4a283951305457e176899089af121c26b96a8915f1a44457462d84ae18b25f9d18d22920bac1cb8bf2976f10cc31e8bb6a29718ec8a5515b8946583a8abc64f268d452e12b836f279944be0a780fd05fa046a894c1df0401447608084190a1d434e33f8693098d43060ab815b02ba3afa849c4af0ab5419e01b95149f1f056ca954f7b8fa2517a491c19b12453d96041965c9eb338dc7cf819f1e5d3c3e35c89869df70b4c3fd4eeba0f643b417f8f0e901705e44054ed78c76363a413c69f0d4625b23f0c17906aa1f844134d9d9d5e3e940c78d9c9b7b411478781831fbd29160148dbc94832914520499b83ca08824c4c97713360e5c4c44ebb8726261a732c12f1a6206640cf8e40941f28bc5074ae19fa23ad417f8fb494c70b941758ae0948329045314b6985aa01e2514c189030a3b0a4dbc0f3011125064db8941145228224dbc9b7131a05dc5b449b782ea05ec4db4dc19afe378417f8dc09c9f37fc7f981891e4936f601382f699cf0b8c3599600977b014412180888e4705643914b898d3e20b255dc1e1040d18e631f863d0c722aea578c19503263b2a552cf11220e37bc0ca8aa4940b51d4502827104ee375a502ca051b812a96788910720fa339c6de49bf97122ef45788aa514d107c60f88daf2072065476141f1937e06440f84ab988e22ae26e6c3a112b92cfe6f48f0b031e40fa450c8a1073a2cfa4c5c9bd13160e5c4bf4dbd8602252a6dcc277169b169c53e496788ee259a5a5c081010e0b7a3d3c7a7169a11dc5a54a5b93aa296c0bb894e9a8b44441a68fea967f2cfc1ca8b76948329041d08a50948b35145224acb807600e401a8dbc95532aa45bb8b3f07262b2a554cdb915520e8458c4db987360e5c54f4d978556278a6c7c1792c6d0cde35983369a8f40b480082ff1d851cb60bc872c96431a4c17b813d0a012c6e79d819f1c852bb688e91270b4e41f2555cb1b041e2aaa52bcb2105c62bb2522ca57072629126a2c39b072e28fa6a1c5e90cc614b26a0c69d06d659921c7c369071d34f683890e505fe3c0a4dfc9bf1e0534ee17782029a6f035c06a802900fe0872690c02728ad323e21f8c8e9a3f1a542638ac9879e01923c3c5d126a9028605086ff22da2c323b7c64308f22e92183cf0b05fe41da0f8cec3032635d2050d18301421bfc5f886ff180234dc17c86ff070607c418393d3174a2734a0994e3040e53da183cd3715921dbc0f886a105c60be437f89cd27820dcc183878722ee563a564c6ff17b51dbe37f8b4881430e0c3b780a109163482050c3830ede02843188ac881431bfc5ed86ff07061dbc68f8a8322de2e944e6811506e602847848cbb1bcd1dbe2a686ff17b61dbc37f8c008edf1dbc69cc6ff13991dbe2a786ff174a460c68f876f1a6f1bfc5414d1f8e06190c23c8d1e9a57122c2a68d21a8a218042a04d1f8dfe2e9437f9697161934662a682c08493092412783289a2f59ec2654bd5a7362c1c3518bd49a2b0c5ca4a4d1384e61eb2094d5730a82041c0944d0b84e2037c11882af05ae466c9f94d0384b65a125ebc0ff28211c1e007800d001600240c78707288d239e19282ef0439226647395408fc7011c9cc840f2545143e0a8850f0fc62262480c36b120117b62f785ed2c611d9e3008609089e5524ac1472da5b633c2047c65f0cd62f5a009c22b0ece1cb405f80110026023a67fc4e5036254ea046c0db22f60232679c245064933c6429858499df13842ba435785d605e41ab4ce79bde09dc83e4cdd92a625c4a1e89908c530574a8f46198c520de430c915e99b3074c0e88088887310e41e64cc1824a00b41004cbb816a02dc0139358996300d401c803b006e3b646b584531dad1c7e47786a309061c7a650c0f705bd129624284a495ef00c40ef845507cd233e01c80492956233a3b0c1a7029e0cc45e2956d235515261578af6822f152418087610e72045a369c223044a021c0188400803f007c3694c95803e578a647c01f2bbd1d2600f8748991b007c8b24123803e048a643c01f2bed320600f933698fb007ca384c7b803e51aa281c01f0a0531d600f960a892f007c24b4c6f803e57a21fec01f07f9319600f954298c3007c9114c55803e430218dc01f0635313e00f9430989b007c9724c49803e4612621c01f2521310600f9280987f007c9474c3b803e46fa3f7c01f0fdd1c3600f870c8e17007c3854361803e0d8261cc01f2441308e00f92469843007c9014c1d803e3aea60cc01f2359305600f91a48067007c0194089803e0222538c15114e130360a7890698134e541d0839b16392fee347967900c92fe6365961297af49b42974bd3838a416a5e8c68f0d0a1a2c33e964a8b6f16dc36b4bc5829e04ca5dfc0f317891c1e01b87068397012c0e548e7866a239a397c16f0e5d225e07188968caf037c32b406781c6019a00cc235003116f60b585bc976f1b04918480b8d62202a5dac56317f12d4e3498bfa960700e4b71492f8d8a))) (q (ReplayFast.packedGroup 6 0x6dc40988349ee7247486881a11ee510a621485e32286020c9094f6da35e3c5a7b3d1c91d2d3c5e6c891b924ba499a2e9c5d90ba53bd611382232121386e817902b206e3ff46dc8daa8ba7361c2e990bb1c2b361c7b64dd1829a05647b3865b1ef901ee03d8dd09bb316842ec95069b2303b46ec40699d36357c0e487550eb21cd408e8f551c363c5a033c73500ce01a46c8491d923a42ec83482ff1de935ae01b8039006a35aa6faca350c36488451c4da98bb247346d48e151be94af603387549f333fdc0cc8f98a3c320547ac865b23c1334ea6796fd14f9305e032829d182e33f46868db919a54a4632d90489b53473493392911b514aa61238346a54f395c9538f50a3fb47f477a52138842484a41ac83514694a9e0d59048a54b05c49fa923109c2173245cc40d1171492633d8bfa97af47345eb509d86620cd484e500b86620cd48054813a492204a48bc67f122d045e2ec8225022d4a8e30196d2a52f28443215281846e08ac805526d821a3082935c5a324d548f65a58f650a4947868e48e449ebf3b943aa873500d24fdc79e4e7f81de024c8f04e6981de024c9e280d29cbf3d0432d8f509c37175c70d411d80d20472718ce3124cd38860238e209c6346e48e6925c822f47247348e1b1c62397c08b8e7e9e5700ec075926c9c67011c7af495b9152194495949239cee256a409c813124638cc0d58f2aa35737d48d5521f865e3cfa8d5d23d1d7939de0cc81a11fc1047673b811c9c3b1af445491aa92b7248c4ad81a31c393a6e0a98e9aa357478c2824bd7a4ce3ffc7a890071f5a41241988bd6a0a708c411b8ffc9beb196c829424d849a487a6c3c239046208dc941906e80f7196c6fa4015a1ae1cac03d80151b0d3db69419280802b01ec00a8f6ca0a746ac2069052a523039c91e528f9576081c946c5a50d2901860808060a5070cb484850d78826106c86b5281846608ec834526d8826485a934c0450f71499e75e865b1d9949768d5865b24793c06773865b1e013efe0758f6720c242ec7df8047046a106c1444fffa036196c81b47b58f2e1ed23dcc0390b4e105c3dc4f5f809601247af4e21809201147104f5398ee0914b0b82049cef39dc7a983011ee9247e48f82fd05fe3ffa7aacf551e0208d47684f55846608ec76e4e7785fa0bfc7aa4e259cee06847125251a4a23f0c0d58f2ea4a306a40d28f6a91d311e423b88e8a383160c86e4e1f80f647040228e1ea48f0d7c37d51c1806e544a776c23b23811fae86087ea9d8b3cdc0d08fdc9c2b11f43214bfdaba6190a0a5c15502a6052c7a145d38baa174c5fe49b7809a26da395cef51ade3b9c9238eec811b02347078e151d8a386a046c08d08ee11e4395524782b23b1611d8417002935a68dc8ebf1d3235a47668ec5029e491a924c92312b6068c0d08e1c868b07fc1a28322a48f08ec00a4dd981d6039c6d440db9bb2392406d8da89abf03ac6af4a1188f211dc5084d5f81ce03846af523da0523d0420d807a9d3705640a68e9aa46b01340778088a467054cb5281c89bb3038c06e8d62923b40a477a891d1bb13d664918f58a46310a42924e0d9dbe0ac470652238bfe184422f5221a4e21a649cb4249894609248d185e09573099c94b82ca956b4cec16b4ab395662ae455a521f8bc2479c04451ada35a36441398f5aa43b014c20f8088a437009c0a152159336465c19552078342496a89ec4a317f605c402881dd1846345c18585251e3b1afc8cb41cb83963c72772c15303913a862c1913c91333b347508ee51e2603b444c52038ba229fa8fec0e91d423b7478b8f1d029a08c448351f584e629f28f8c273169947be06f80e51abd47b696783ff0796133a8f0d33101a529c60238a70a393067c7cc4899834222628e1c5a50d22080c194491d82a65a949bc49199232174448e51c1883a4792705c2ab055e382a8dfc165028546de27a81468ec304043b051ad9b2254a479e51ab9d9a01ec7a847c382a64fdc1448739001e1f0c1ea51a5884213a40b28524a337160436586c90e0942de5028a40a13f011c07692a48e631b2c36685788e4b17f4306845c812311a43928731012136c66d8818d1f4d0c4e25183130d29404602580492021426684c90b7046241b284cc233046e4192848d099212208e4115909ea1234264848822f21754266116823b046e4262835c2fd060241aa5e8c4ef17a146663a4842925a5465615f918b847e08728b8c2bd27c5005e119833128da1e4c3ca873f0eba005c09950fd82960cc444790b9aada0cfa7a2d327006538a685c865b21f92d4e17a8b5290631fb40c988309b971afc2804dad973616125c4ce4d1f4606947a249a1831606346b447ed9b5a1fb24adcf331f4a067c71e4923924606a40ce81a71c3d248e409819b033238a2009c2ad002520563fa8923033238ba3facfab124639522dacdcb1dce06247df4553882600521f8c9a10b6a256a160c98322be34e42a988510582254c12b86c705c2270c2ce87f5132e5a54b4b855707e11fd62ce863b2b2a268a2a9cd3923f2457a1f8c9ad13721a7c1f842c18cfe457c0f5830f1a720b044c189c30e26214493187f52756154c4cb933d13591fd6160864308f2265cb4b855713722e244d6466f8c8611e44cb45ed890a17b4b00466187c200ca325c62b04aa1b04219864b0cc220543fa88432386) (q (ReplayFast.packedGroup 6 0x4f8c9b245ab82d6050a1f8c125292a009c06981b6850b24342c682970cba0a1414cd2c927c259f429242858cba4924486858d08520a5cb4f82cf0df21b2c411872f07764f842b881b3084a460c9a48917250a0c9c5689365131e07ac14c82850c2e10b441785ab100a18e43e7898107e21a8623b86428b57186c2d586a1243118e630d859d0c7220143e387cf102e210490c931f15a609643d0482f96825b5c5638bf516e220bc580498fa7ba3a6c056908d008622fa411c65d121a163414b82cf0df20efc0b88525010e1094780898f104615dc2458d1709460d1a411c0870dee1b2c41181b6931f1b2c9f180931cd2096c425913d0659208e1df9249068e128ca11465da49224342c682970df21b2c1de82d90cba4f8c95f82f30c6619ba32ec90d0b1a0a5cb4f82d905b60ee41de82d30852460c32e92c9258e46941ff81b7068615da32ec6390cba06dc7be881317ae251232ec2cf009e05940448425122e0c9c7fe8ad117ae263c30d865d10461f1c5b386a112e12d9e2d5804312e1263e4b6898f16cd2b46321847715a1497696492c72b5a0ffc018821c9c030a041498616921b0a5c486816b2abe12ec7008701059e48c4292808725924974397935526ca4f8c0498e9b09b6465c9ee536588c62ff29aac16b2abe070292ed3590376497297cc5fd0c1e0a8a8f6c16b23ae4f1c2884e01921a05acaaf83bd0e020b3c918852525920b640dd80d51be936de82e8e0103264462486c701059e0a5c97c890d25924b1c29291ed259e0ffc04184a3005600c41e482051d360a72486d2f90e020a5c9f7890d02de05949ac8db70ce20bcc96d866e921b1c0497c82970a4a109448693551b6e0dec37d53558e021494212890d122e4be414b93550e5e0eec19381c10df63ff48615355a7de4d549acc1b92666478441a913ea6ab06f498652f991520ef438082cf052e4fbc97c852502ca37d46db82f30cde18cc22f843d05b2034a97cc701077a0a5c212890d25f239fc78052f9852e1c0421293ef077a3c0414992f91be94c46a5a913e9e030bcc231866e9d3704e40594db7a4921b2cab08e7f27c61bd4486844d27c92fde32d800697af417488c81911e4d1a5e32d901c8ce31804988437b8bf658aa179c37b05e63b221bdd59d032606446be42f385e636ca1a5d0411d9a06546db42978d960a5c2c686f7059e0d2c25e84bb02d614940438389024a009c8eb85fd0c1a116405983b318810d2e14b858d059e1be437b849b0d9649245fb828f05360a1c14a95490c2e02cc222843b08aa10a448b8e9b24820e34202858d0aee065c1b283b5075e0d2c9a294b517ae03ac7af91fc869710142bb819702ca06d42929349284622e49c68697268a26441a5814326f603ec731909106f64e44780925a86f742449c8837a86972a3c30e895d069626e433889a2a68b559432d92dda0ba3fd40c18f269d374b2496e414b9d36052a803d09127224124803902920324d14467534784c2034a9a2d04920163d429a1c6f726831b2c99ec16528454b4e969932f9d9a36dc0c48fac97ef0a5c2c68bf70aee4bde9278bfc91333d7c44c4bf7852e16341da932f036e0e2497b84db04b60cb45fb93278c662ff2202c42108094bde16780d301364c9a141c28325ed4cee0e28642a66f4f44231532f852e16341d983891ffa4cba7b5c1831ed50a5e1c68296a66b05ac95553338fea20d482e530191521944b1f42978e020e241da88a927de0a5c14d9301292a06ec9d48df4a6034be40dd93a911524fbc6fa52f9859e05942928425121a39fc37d81bd0c1253540a042978e0222a49f783b507120b3c14b816b024a525401381bb01a237d67be913e852f1c0414b868525f10a5e38083b507664c0416783651a2e133c2928165265e0a5c0dd83cf11522ff422f92891efa204c6fa532fa35e4c9e96d8bfca60319dc97cc6fb27ce2ff2201c14f08054b9612d92e8a5bb1b2cad695f5236a471296dc63308bd4b4e93e8f26a51b077c103507f8b4201fc12180d101aa193c55c506f8852568a56ecadd2be9418e83190b305fe3ba2834c029013252ba7add069151a010c7ad906f066241fa546ca8f0cb62a341b5837514bd41a65a09527008641a483c525d81aa034426d80290441488654b8479153d2b7627088a895b72b6c23b8adca3bf11dc59651c985ea00ca546d48f1ed10cd67ba90e5066a426a10bc299042d2a2e5458477151946be30095cea35b12a493583e6a0d3010c76e906f281e41a2868c0070cb62d9a817d2672052401c94890411cae0c0468550118066308c1e64f0182a63c023b9c64308ee2f2c5358abd15e61dcc5e34f0182b23c027fec1650a4a021c98082049f7f39fc0de4eb9923e190c23e8ae11ed63c2c76d82fb1dfd247e48f8eb91d7e0bec760437ba4ce40441bd9036960f4bac5834f6b9dca477c9fb437b82aa0dea1e9cebd07a6406a5bdcb7b0c862a3c23b836b06ea29625bdc04310c321848374b67808641e23d0cb7f16ce2dec3d08b5894cf18743108a66951f5b0c6014a4b951e0b54525428982a60a22731c04b009201147314f2f806e00ec01a8d76814b08149e4928c80231d4c3aa873f109246b4a668011020202946d24ed1846e08c4768414b82963a640a78ebe8e571cac0ce81991ed51cae7e181a11e5d00566e8865b0e56005411d8fbe9efb) (ReplayFast.packedGroup 6 0x34c0b2921a98c705c429284251e01316e13580d297f737540c78ef097ef17f4306845897bf17f4306846096e32dc419346978d2e4102330cc390cc2404207ec0fd24cd25ae5fd933692cf504cb1d8f448fdf1fbc1ae48f592ce25aa3f7c7ef11ea45125b8cd3b06452d9e0c98dd495631d848624a1b8c1e2ac24d0c2b12129250e348868f24d924f60c58fa892771c0428e4939a90e06ea48ad19713360c92430d06306020bf483048318666004a417c9411fad045e3808116900b0bbc19447ed8096011c7a447db88ea2512320ce651e710a167cc865b0509045e08b851c88eb47843fa42859ee206647e442359c2a361c830823521750a0623a847b143509fe93e8eb3030a35f208bc27f050a164c60582cf096a12dc253811709662dc405686330aae0a042d0860f27de1eac32083bb0772376414f951703d652dc4024641aa061a0c30786910d960c9c052884b18a60ef416c96f516124f8c3208c5f18da333468e8d3502a603acb91951e85032dc4319827f050a129c25a86cb0502182c37a86950fb60ee4a03829e8fb70a1408b8b71089e129c25982810c9a10141e6859327de1f6c37a8e7f0d9612d434a8557015a09fc25b87ed21860ef40de930d037a0c8c4098f7d128a190c23b911b13d60ddc50f47ed98160a2c05283bf18aa01cc9f042818fb60a145b88117089e09fc2c98c0b096e1b2ca0a82170502097437d86870d760cac3e582850b26302c259935716e2155c08b844f015a09fc16784b7077e05bc32e874928e640443a7c74f296a2fdc547837724311f6e142811716e2113c056859318160b3c25984a7096a1b2c37b86f90d2a505410b825d0fb605c49e785250e9201cc80847db850a164c60584b326ae097408b8281089e02b413f82cf096e0efc0b793e10e9201cc964901115a20c8c3a7d21900862184868429990264a5a13fc2850b260ebc1c483b5181612cc25a8117052a4d5c14d8287051e12dc253849b16e21114227827f0b42181434180650f5637642e986fb01d6217c49e81530f86241c64f427f98164d5c36586170dea193437c8695080a39fc0de930d117206f40a588131efa25144cd900723fa060c7fb4117850a045c13f82990fb61d3c2c9866e8fb74b2425384b5234612cc31982d908ba56ac8da81e124711d3e13f82850b26045c96493e1096e1ce214cc27f050a164c14c81168e7320c43f689a12bf23a8a13fc2850b26045c1c4838120de09fa30dc2b31d510d7e6cc818f1d550a5e0c181851aee35e46b88d6f046e241a13fd2c9094e12d4afa86bb0d9649ac1ff41fda39a0a5c78b4117850a12cc25b861b03fa1ce41dc8b71022e0c9c34394170df5045e5b88633050a164c30d84b3022e3ff4b7041178c3646f40fe8b710c660a142c98c0b0e721f6c16c827f059e129c25a84b704de1d3c5b3835f2b5651dc129825d05a61b2c0dd883117be52d44e18117127620bc49c891512852d9e8de863305b21b2c7a986f5037620c495f881312891d3e39c82850b26186c8de81fd16e218cc25993ef04fe129c25a84b72dc218cc16c86ff0d9607ac7a986f503764afc3a74947ab0237ac0c78f0c8fb7097c92291d30d0e4f249234739850a164c37f81fd0966186c25387388e9f1fd451a88352d4e3eb48208ecd0316251a39cc6710fb61d3a13fc2850b26302c0fe861b096e0ef41dd829d06f61bec3438327040a077c99382a283fb0a1425985930c36129c25a84b70d961be439c83bd07722d9c2a58c5b06460c9c5c281fd05e209fc61c96590aed316e31986f70d963d4cb704739850a164c9f78c0b0dfe1bdc259861b094e12d425b849b0d964be4338829d0d2a501c05282f1077e485432e93e1036201cc93f87390c66313a605c08727d91ce684885930aba15c432e84051c661ce4418866e8e73052c6c88f2f24ce46e471892590fda360c39c912f1ffd186e1d983890c3524f60328c6318b60564483482fa2ca24f231cc183030a360230dcc0b050a2dc425985930dca4a841c09285059e0ed4319845d085a185421e91af03d64c047fe80d3105e06ec30d88131efa25144f8863926a5303e2fd860b0c0a456c150488f831e380a08dd267237203f60a58fff1cbe011c07e92590e721d1408d888f1a8d302e14284b3094e12d42c986cb0dee302c0438389076602948d787db17f92fd68ae8bf51821302e37b828509661b2c5b8863308ba0ecc25384b50c1a1a5430a86330b260a848ad81e127da081214bc14b1b223cbc8e692672372360c023829697eb5c2c6058183181d2dc61428b678b262ff2580d33b10692b1e28883112669263e5eb88350c8607143fa498d832636824c0d03d1b6606347d4490d92d627041b5898c916f272c4c8836b12e1208e82e865b2049205e7a69045034e3ea2402c9c32d4e272a3e7c19d03423cf23e3c8b7116919762cc872e895755941f8c65b25a50a962fe860f05490a5e07e92f2850b24342c68297059e1be437b86cb08520a1425e84ab097605ac90985252bea01cc04383f10cba04843e383bf0e5e06cc9a49365044654145fe80ad187204e23e3c319061a14442fe87a18c1e0a7a32ec125014a009c14e85aba7ba3a6a1f8c90d0b1a0a1425e82970dee1b2c1f88577249e55cc40c86010c2a11048f6943a87e324342c682d9077a0a140b584bb059e0fc409085ab036e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x467401580292ad2046c22b81fd2472045c00a8067059e467405b802b2ad203f408d845703fa48f401380692aba19742598029088a302c9f8849b27de080c23a8945106a04720fec6cb0ca24cc43419548823b204c81791fd030606447ed4069802a045c1678067233a009c9f880688237005408b82cf00ce4674015956901fa009c60593f126ae57d4034865d2aba4ccc4c78923128901a6034816f0286070207ec117059e02dc8ce80270052111460593f109360ed403480fd09660ebc1d9895b1152087c9f78e632122080c45c930d1efa052c803939123fa0a247fb40fd98164d5cafa8c0b26ae0ed41d9930d26b101a68df81b880cf045c00a93f10d96163437c82cf181602dc8ce802b0052025492795690aee019c9e9914500d250542d0869127de080c1958ad10b5231b2034c58d002a045c16780b70d961be4927857700ce4f4c8ce8095228a00acab480291816492422a84290406245cafa832b15a201a45eb88b7223101a600a81170b1a0b3c05b919d0d961be4927857700ce4f4c0148c0b040602549248455122e0cac9f883bd059a1dca033c2cf233a009c9f883b5237e06da00ac069115203f403380152db20474259930d282e164c60582cf096e01a432e811727de2dc41dc86fb0d0e0cac101802901a21ce43ed40fd80ce005408e84b3261a164c25b80690cba0be424d83af076622a49f781fd01fa046a08ed6d907b20c2c343868500ce128c68b82490d76005498680690cba101417982970239101638096d927f60f6418586870d0a019c2518d1704921aec00a930d00d21974167852502e20ca41d9930101aa4d621ecc4bb08c50c2eb6c806906150a5ea5a829686174f9c37d4069adb200542c68068852f3e6482e41cb9302072c6f381851fad072e0c3898c823b251441a8db682370a144a2407ba32e266c1944015adb2005425d84b708c50056b6c807b25922a3400a859308c50056b6c807b25922a3432686bb0b42065c03384a305f2126c08b8c0b0a4a4f840b8816508c6129c8d181cb08521dec5b883b31b2207f407e801522c23d7c78940fd8566196c30d407b8e021014b6c8445032e019c17c849b022e302c9f783d908c61c94253807b16e248541dd81710772364408d889f028603f4a5a8f6d246647f207ecad101f9046e365830b04061bdc0168143037501ee03396d907b21c9423184a727de101445c8f2f022e302c222819709360ed41d783b31b220a5c19486871336072c848811d0236052c719925b15a247f40c7807a852f1b2c101915b005a1bdc14b43d9884a14949f08165037610949f0811700ce5b649f78c0b0a4a05c45b883b31b2205940a483cf00ca12a42598405032e128c24d86cb0dee25ac8ad899b095652d46d4889912390d2e5fd9024852f1f140dd41cb89461b2c99e81ba80cf019c25d84b708c65b62033c1170e0216c4033829706960f6498681ca87b31c041d4cc0b0f95072e1d4873903950ea660593568397302c10481cb0d764cc492e41cb928a52d47cc81ca86975b6414b80670b621c0460586ff022e0ebc1d98391115209a49f78201261a22a4202849b06962514a5a8f991b510d2e4548405059e302c222849b0696505c2e98ad10752278c06a906901a10ea66b58d910236223c8fe434b896649ea14bc0670e025b64034d24f0aed019e2d8870118165b6424d8117032e019c03481650a4a1094104811d068e1ce475c88f4823b118c25a87252685023637b942280d316c40dd8067032e16c43808c0b0dfe5b6424d81170dee1ce414b84b5094e12cc3e5842918161b2c392869525a20efc91e808d039601a402683d911ea03ac3f78f5f2b5a010c5bd8ed2811b0aa40a586cb0dd252d496492c72b5a55a41ec926b1abe0d241a581c90ea61d543d98735075204740468d748697357c0a591b91ad2386c48f823b1c3d0a5e08b96d90e0216c40cb80670e72302c222849b08c6318c21292cf02962a348a18209296a072c47a80eb008607246e192bd1db9072e48f88f481fb251c1a540678b621c0416786ff2db2045c365839100ce0594292842508c61c9425a94230dee327a033c0fd07660ebc0cb85b10e025b6408b81cb1152019a0e5c5b1075e052c07e87010766364408b8365032e302cb6c849b00ce4b245468463096a129c8d182e125a210a492e8e31046a0aa400a8f731526270c7af862711e9019e0a58d911816111424d93ef080a0824a5a8da91ad607243aa875900ce3d540e540fd822e1bfc1c885b10e020b3c07e8c9e80f701ec4838df881fb0ecc2d887010d961bdc07e816524622fd49a284b5284503f62d887010766364408b83af032e302cb6c849b052e4b245468f2f08c612d425391a325a210a411a80fd0236186e31c874f1d6d03f66c8841b0cb603f4159c61b056606146b74a8da59e4b1a14bc5b1075e052c38083b31b22045c0cb8c0b2db2111424d93ef080a08245688d6b25ba12cc14b85d302350a5e14b91fd0e9f063c6d245b18e02302c37f96d90936045c0b783b527c20eec1de923100e6109496482090fde16c43a78f5b11e916c6605816f27c201cc21287ef04124b242d8874f8e9e050a2d8d3e12592302c10485b11a8e190c90c8a8d23bd16c6321847716f616c26a3cfdb1e1a06246f549e39ece4a9a4e9c9d305aa278a69dc0d50531327e8c381bd0376) (ReplayFast.packedGroup 6 0x32aa008c165076a168400893d50bb21b9403286830c0a1834269891d09ca138425c87052c1a1ef439293a90ef63df46558d4b0122312a48ec6e507e518469288d988bff17fc308845c82cb059400886e520de1c1240ad15b2ab11fd640a8b1b0fe9208eb23855a8f7715cc0dd416580220594372870504fa1572124d3f10381059600886e50e0a1af412484e502ca1bec1409417123a469427284df076e12d4b454281896657fa124c0110dca1c141408573049217263508a1c850b492ca1a8a3884930ed41244281876a0a1400886e50e0a2b7435e87bb1cfe0ed42e484211efa20fc7948011076a1b9438286bd0f7639fc56e8f7d0502438a2e4d5330b921412140c03700221b941da87050d7a1eec73f81bf15ba28741d78f7d128a208c022828108ee2dc43918e289047395c0c18e448f77004437287050d7a1beca0b84b31c3a1726248855a826b040409a45539b0e332a29ed1d7292d10462489172802335e42a98011076a104438289470dc60e343dd84910d9a55cc29e91730c12138caf38ac70b911eee208849110464bc429e87bb2d8a4a244094823892245cc94b4553927641bc2a9424984921cac32d8288850b0a145b845539a2e0ed44118553131924ee00883b51a2e1c1437186c90af62f5c2ec935720fe24ea68bcd1720de345c00883b50e0a251c3648deb158e1afc2ec4deb8af6280c4a24d1780220ed468b8deb0d961af44a28475268937ae008857b17ad345e0088deb0d961af42de83b51a2d37ae1da870507164dfc68bd3451289144653185108aa706740cc8bd709ca3e22073c0e70aa516de31d85b694c719fc68b49a1a61226823f5c1530fd5295e5318a568e0f038c3834c9f8c4258ca09ac14d0269195e1158656992b026464f48f581ea23d250dc60514350d161c4834498f3059c63c47678c221d9a54aca9519292fa62b88be89b8718fc9924c6f805a31ba6dbc0392dc919b61ce866c9b53013ca744c878d7e321a63ac4a318e9125e36684969903128c6404da59db609cc6bf4d999cda388c0d38e369b0f34cc0ce8ca89277587c82d47c7aa921f1a008c3af00211bd602580451d15004600886f5123b0ed425c87050ca24f8c6bb46f580220ed4303c38d27e235da008c011127612f448e84b90e0a181c30286f5158d24761da86c9097a24745638d798b421764a72493b876a24ec008952d0376303e2b98704927700441c5937e923b138c6074011876a00442e4c27f0cdd00461da93e7002212e638283c58d7a57c2008c3c50912118c25c93fb1aee364413f922327ce111428a849b032e134c3719695071a117c21e8c6317ae138c27084e5251e17240a5893b296a247400881c8878b0ed41e281bb027635e26c1c3cd124535e69dc8bd6878b15cc382827f0dc619bc22f8463078a55c26bbc1b709ca06f26b8c6772bf935be2e186d29ad34a0c11a491d869652d448e4003800653326b1c331065e3d8a6afc2ad1b8934c634186810f8f1f1c8ce4d178d1a1a445634d09ac5e125a681d0531ff608cc80d4c9f858646ca631c5e30bb201fc121941d01a530266048c6317060e4c5a44c6398122b52408c295234201fc10147fb8eee20443fd4c0f871652540dd4c0dabb6433a5fdd3a913c52f5e89f865b21bd2dee2fd860305912dc682f865b204d2d9e7cf865b1f592c16778865b1e4d24f6582893d1d92061c759493d960a064449e4b059e1240f40c18fd695a3431c32d911a951b05640a68f7894073fcc792818320b5278e6ff8ff3030a416a4ebd18325c64902160c32305820c9a4d0d0bf044a0bbc192498faab20bdc0f3829e931b3f1c32d8ff493033c2477e82fb1db125ae0a98efc928f1b7c382493ba39a46aa0f2c05103ca1982491cc55072209a48e449199a12341c2884917ac7645b4092420996e2082247ec02903c6212a47dd18325c64512185c30b20b51ebe3d78b9c91eb534ca064861a1c221846ea48b59876520244fc55d0ac222662458542911f2dd41b48b0490d3480c53e474f93ae0db450140db8e9e036a433c19b1d2d0d7e1af8185030635c2430d0c520ca36e486a48318f4e096455947b38f66418a401c60b0bf60a8460795588fff039c07680e11ac51fbe48c847711f6174447e47db83c608723e7c43b0aed1f1e31982870c2d0ace1598f9c8f67218477382fb1d9d1dee40196f88ee75bec61a474f81d247ba32ec1890316379a320ceb7032a369231cc6330545189e12e82a08ba7340c85f82a08b630bfc87e424d81ee09322d4c65101a912ae23889a48953543461d9574894f061c0c18f0c88eb12f4563442981660a6caa4428f851e55d213fc27f0ffd10163208e6510ce34c21ecc7c7116a2684866430b9fe606647ca42979cf6061c72042898f9e3f8c0cc8f8c8493397c10f865b2522069c7d6421fa03e069c7cf41fda18a2d9c812411da17e0ca208dc14f1061045e301886881fb118c01583e880d310f404e4015802a24ea033d5f504410056033816b002a4b243808524802b019c0b580692abe045c00a93f101fa12dc2ec8df481fb16640e0872e80d3019c0b584b7097612f408b801527e2126c365858d0dee1be490982cf1816149491880b7233a4b2422292a317ee009c2889335061a266ca4282d1247a424456890e101da44c47cb90fb181a44e2033c70100ce005408b82cf016e)) (q (ReplayFast.packedGroup 6 0x21349258acc871f14ec1c78623180e2e040ea82eb072e2f2c405966717de21342b39163208e4b5c5408389220e064c0c88def1e224494a4385470d7355840df46238c462e0c311837105d61ae45e6861d12c62fc4b378bdb09061e2c60046238d72188c403cb570c3a4a7c426922524965aa45b5880728562d72403c567254217d62388b4e8bcb2fcc2f2438f8a7617d46038b810d720bac1cb8bcb1616202caa38bef15020e3c8d48471174517d629d8a53170614ec5298a5706e21ae45e68b0d0c3a4c7c4b1883b17e246345888bdb0d8217d440395c915d12c462b392a115d311c45d24a538c8e294c94f884d24964c7c5744a5396ae191e35c862385d60dc45f983970bcb1794a1f438f96160e3c569453b968e188c29d8b490c8e2c4494f884d24965b24589464786e21ac430e863b28c61a6c598453b96922c741b8861d0c761e0c6c7853b0c333a0c94f453b965207542b3853b0a8a4a84aa78601088210fc6468a99164645ac62a8a530c3256a2311c623169222f43238ed715c61874a2a4ed7917a2d5c9b9929e8c8f0dc435888bd165a191c3b4462396922c74b378ed7167116762ce862296b71a6c34c8b5a95c70ddc1b88ae29b87465c8d745e982f21cdc2f48530989b4b646268ace8e6f1b5441d917702f214c429785f70ce61cda3d2c121021919363d2864d1b853b76319821708b924de35c89369db3123497e47d781c21f5c9c943d7888210fc1eb80329da751cc63e4ecf8d3a5a723f0c1790fc217c4b1b4ec586da575238ec1790e393afe1c6969e9a3f1a0c68f4b3f97e620ea360c6c10d36120c98c959286bf0d7c59f461984ae07ac30c48018706200275bceb7030e062c7664eb79d6e06447d644a79fb6129c8204eb9a96235e2224c44919893a8ea8b8cb89b5f00a48f582cc9b3b09fc37287389aeb1a1ca114ab5846e2ad2183c30721d128a66ce8a291b5e060c6ba4dab8a9e54c259fcebf1b5606247d04af1967e2bc46da81911afd3a866a1818f1abd046e06f811a9d330abc15890969baf3f246eb81891de503268f580c89d173a2c88445db8a9a176a0bfc17f21793a5e7e98f030312378a745ce8b1fb53a4632d90b29d1743ac8648f8520f2010c3b040619fa643947bf910900c242826edcddb1dee06247e54e838c3a4dda214ce83085202da741c4570f8d38c692083908d6b1b343008609087655ea26bc6b507de135a5bace3116ea411a740c241242a0d1a73bc4a32c9539a633d868f2dde0192392c065079e1c925ecd0331d920bfc80146a78d4e2f62189d2f906260a726b9c037006a35ca68fc67b0d221a3c68f4239846e08e48754dbb8b06247a368cd730da236ea57dce99034e3a8a40ac8151d063e240d28fde902b205472081a71c592be657c850915f5381e70381a91d4538fe9218920959318cc9f28ac908b929ee53d8fa72086069c7a54e2b9c7e38ac7c381a51d0138ae0d381a91c552f7e03283cf17bd39467348e5f034e38ba3adc25b29591cce11b877e82ff45f483891f51bc503fe07f875b069a1ccc3a5817e941328248218a091f4e06a47284e3f9c7e3f740d58f369cdf415c0ce91229cd306a472f4e65834606a47d442cba9060b2a718cb751c61397e7428fe1034a3e2a722cff31f2a069c8924e27a2463e4c0d38fee990b109c5de4135a94a04d46424b77855608ac958485596ee067442a4b779fc2068c7214b7596ea39dc79d4b75833a06647c54b19833606647134ae786622f1253dd31b1d8928265048fdd03363a02504c19d034638fa4e0cc61064d148e29189c106f20dc452e49c194f60db45ba490d844a0f62447c90d111e24341b8837715cd25467b283be8a4727042918950914322845bb8a0907462c6271ac3b9064938ce4d685091365382e70590231ca240c47a5811b2025388e7118e909c633eac0d38f4e9c530ee487c4e238b06394a4c9c15b029a3e424aac48b249e58523d6c99312e60d9c4aa4721a3b21c843d64e1f87460e744ba494992ba58b44a4494d929e0e5c4a64e1d8d62386e359897c96b30da45ac4e1581025a82165d1290595384e750905c9c17382c07480dd1cdd382e81180df1ca1380e0ae8eec957f2afc2848ac0929325241cf89869bf3235c89d41fb83f60c9249dc62b127537d610d82ca948f0de45234aaf86de254a4b2c36f06ea2592548d1210b0641124afc95f15222aba453ca8d114e3d326f5d1130b0640f266dccdb20b5366612e803299b7160c89d47b980ca1ee44838cda9437183c2fe85a10b4a08948cb96231435331e7f08f11031237ba613ccc7030a309a6c3c0ad0cc135e623a937e9a2f345c7658db503123eaa6b0cd791abf357c15582af1ac1357e6af8d649af3350c0c48d4b9a960aac1578e349a9738f41568fb89a87382c77082ad1c25345e68b8eb5030a35fa68bc18f0306368a40ac1a903563ce2313c2f7102a189a665cfa9209e394c048904a902f205c66581a103323f7a665cf39033a3e225ebcbd7204a03946d94bd781d2038c6ea440b80ca105c2058d4a9637183490047c98dda1f221acc3590d2924be36c8d430dad188e9388623125e210a56ed22724521b5a49dc62314f9147e03283cf0f5633346168cab0a3e322248ec43d01a512ce30485fb08be505c259855a90cf187492940118766004225cd03720320cbc824416590ce) (q (ReplayFast.packedGroup 6 0xee408981b527e24f8c12d9157053e091c32183470f96021458792b70d2e160c0c18fd4822735dc0db813b09ea13bc27b873d068e1a5447d8247164229140f3884a80271f9413c856b036603d41dd83bd11f6190c009807586e60da452c88b1154e044c3d990bf00ea0bf4b5a4113822642fc6a5818b1a85044e08982af100741ac76a82fb1df1044e08982fd05f63822089ce390316383a009c4b30fca0eec1de80f511f606c40d98197100622c408990bf0026302485e401381da004c6048afd9cf23dfc08d90a094bb0abc7304803836206cc22b95970052081c3d9811310060b1c121865b1d15044e6048d3c80273bdc19a81130025296652c8a5c8fcb09e42b584b30e7206cc0d881d107760ef43828b870c862bf42dac37306d229643f2829d217e2a9c6b0959f0b6a0bf47064aa788ee2a9a52cc47714b12bf613c8739036207440d9856b0fc203b457e4b87a7a645141ae81170d0e1a4c14093b10a012bf63f08ddb046e35cc5c3828117220aa43f282c729063ec457e86d105fe106416b92ef1d392e466048e96970f3a5c08b9417059a30225b4c47715311b4636882731f612d8e0c58ebc96a3077447e4b339b762bf2587cead1d3a3c1c76085832239200e163880304b656c49a44803858e03d4acb92e31b5d1eee83a8f08894f3adc25344b384f209f4587870109661bfc2ad87ba896709e413e8b0f09661eee13c86bd0ae606ec0de94951cfe09fa259c279161e1bfc38088330aba2ccc1d987bb027a525440186bd0ae61bec30581bd248239fc33f84b3091259ccaf748038aba1af42b986fb072206f424486050d7a1b2c73f88030d2a12fca0b4b3384f21af42b98b0f037652547df87389653428c88282b11cf52c9e20c871a96473f2c77b818320552c7670881831c752c4e17f8a7d0b4e3c12587c3b504f215cc58788330e021bfc1de86bd0df6182c8a285d90c862b4423b8af595c62bd2588c6a527a646b2587c6ff077a0ed413c88330bb215cc35e86fb0c1645145448ad095fb3c1c17f907295e73a448754749a62a1d22575d11509aa3e0a53ad47f1cd526fe7ec8f0b031237a249bc4c31049240eaac947688ff03dc23f941491ff062478448efa0aa394c1578abe802739d47ba8013213520960b392aa8fc3559c774471f88aa1322362cb2508de2cb2243c477178509e624382790c8b11dc5dc44878c8a121a334c47708f22e1a13cca4908ee121c37f8af30cd2292413c8487179a1b143f08b568d8b0e0c9e995d28cd329242c082790a5215d4243851d0bd22bcc6a786c50cd22f345d58b570d621c7a334c3832c7a3c842d6c115175509e657984870cd216b441285571d7e2f3448188ff16ae29acb1a8279178d2096ae98a488cd32bcc5e08a49090e20942a788410bd2160428e866917552106095849922e520962f98a488bd314245d545ad890e0e0ca0985ad23064f4c1038a751a5626fa2d6caf3090e0e0cb1e8a490b0214742f48575175214242d645e9890e0e0c8b795d2890f18f423b8af3090e17a45dc44878c7a11dc24345e988ee18f2243cbcb15d6121c31e931f107645dc1bb869d104a2f042f48b56904b4c7c42087dd11de17ccb608baa8be711e45c7448797d24c7c41d91770c3a2f0424388250be624dc5964aebad0218f23e4c39b0f925a1a3f0c3690fc12ba65c08a8115a62d1c5b48c02924b121c4924a8986ee0da45c04a4786e2291a542c61d0e6d1c7e172871e92bf257c1bb8371151129d69b78ae88fc30b943f0438f94c20e3c5754a6186e60da41bb8a6094db0ecc8664a678306385a529c0b52d6202da527d0251f8e06146ea4a4da06656cc77e4a498c861c0c31e4951837652546ce478b8d621e2a31ec6430e0218f2460c5671da5202e9c0935f14c91b6e32788ae8c7b0d448b6864306a21b6cadd9183101623044a88a49086618f452692c114e9293658783731509292657a837314d925461bc83770c3a293c9158a489183190c36d95bb101623045f28bb915ba2f9a460c8c1180e58d442692252d522f2a460c61d286a258c41d91492c6a2f32405cbdd17e22f04460929e8db7190c1a8918303aa2ba436d92430e72245c0b489508db707548c1965918ca1b6c4058a528db70d940ea965918ca293436d8a67179a258c2388ba68db71ac4243863b23fe1b6c4269225241e5aa45c84ae9816a02dc9f8802700fa45d253acafd06e629d252bc64f0599294e5d88471172929365e0847117312306426924b17de4c7c57f480b97ca2f9c5dc922d172d201e1b6965084f7188416a825504f50d46321870306a11e2e3598b348e3b40e46f181851fa5191e1318df48c4706f40dd952d117628a21c7c36906da29321a8c6430e020e3c5f3838f17ca0e3c1a88b6517c60dc44609434871f0e3c603838f06a2190c5c18371179a188c30e896317e1188e602966f0c4621045ed95af05d62d22311d59317b50e3e1c78b81071e188c5e5929f109a489438e8bee8c47190c1c78bcb0ace11c4a378ba28c331a645f5438f8c86201c1b886190c8e2cb21a8c643071e1e2c5f38be50c3a0d445b1922b16a10d461b8835115ba188c599435186e22c9c5d883970d6605e41a8478b97ce2f945b283712cde2f3c34d96651669188e1cb86b30c450e3e1c7864286a3187431d877725aa213433283508c470bac1b885e48a77) (ReplayFast.packedGroup 6 0x314009827e818b16bc00984b3018a24f4382860702564a6c017802d004e0214041807d01660d4c8ce4607a7a65a7c52943538f1208141a940c58b5e12cc13c80c50c0e1c12062c5af002609e40cb83af0e3a0e349f881bd036e13d4a4a956509de2934321823715221bd4062471d8b5e1f92062ce23055e0314370c5830dbb3c7c0c18fec818b413c7649055018a00dcabb45b19e3e43d484385b11f2117fe20c840d226517461988b1e8007011c3a987570e7e000c38c4353a7ba0d4a2d7c2790ad6004c2cd851326fe280a21ccf1903063fa21c7ce53202a3d34819811b2049025e20d909e80c33d345ec90331d9243f48224013887201840098097123e06f204bc27900c2025c3728013077e06f40dd93f1027616ba04bc0610026025c21c838f0766171607b88fa871f0e3c1d7873d11f50e3e1df8381071d16ce02580451cb63a1ca498e8e883f07343ab87190092011c92f8f6087a7114422583c3083e471420042bb857635ec0c28eb08577063c0c18d9e83d307a46b681851d4d07a60c781831b29025e0308013057610e404b82d90ba1025e13c8097087204ec15d8061002616bc0f48295077d0f365b18f9e83d309e400980610576025c027813d027610e42d7949509661c142c9858104f2065c0de83bf01de024cab08315050e56642278551196217440f483cd0846318a1e6c2350b660aa4277826f079a17140e690d70eae1c6402483d328163edc0c18ede87a7324c0c18c58879b0aa422284ef04de472c1e6940b0bfe40247fd83d3160517fe16b92b10f0201243af87c11ff2406400c900e879b32d46678caf197e524c95841e9850e0c5404991d10bfe07a41e645ffaac2024c07782c5281634c434584fa8ba34f8c0de45b588322c822d9c0ed01d6408c75e8ffb07a640a446890208b5f0ebc39e8347037a091c049884b04b64f8a21cc09700c2004c21c45598cb637c2277c7eb21822c8a236c04905560cbc5bb8a9908da2a5a21cd4951a2d0fb68f185b308ba020494543dd844a088c014807f01a50aee030801305760e3e9f881bc857b2a9c81d42bb80c20e4404b949500262bc2124d03b057a3f52096c38f1512291a04bc0130376018603083b503a623ec030859704f212cc00983b50e0a1b8436e80970ab2113c229812d0d920ef41dd84d3049204f40d78643057616842d786bf07ba263c458948d0d2a137c90c807518123c0c88190ff28a644021eec12d2b2e00a4103921909de0c1a15dc04f0d920aec0fc80ad131e22c4a4686530c2e097421c42bb857613bc90c42498b2e09e42598013076a1c1437086dd00c2025c2ac81d3049202b422781c107ba455c06943dd8b2e190c1ee921906d2121a1eec5d900260ed41de8ad0812f1b2424493d32b064dbc0148027012a025c8c181f905ee1c7215dc5d915a101862cb83b5077a0eec009827928e6018409e83ed0ab216d4a099183248645144b3835d251a182c1358c87057617641288cd907ba045a2dac0610b2e06bca4a83b5077a0eec00989bf0c8616d468745b98bfe22fa1f6c597076a0a06259870502274f4c5fe40618966165c38283b503a209e40308559170e004c2cb81d107760184902855909661c141da83bd0c860fb498a82812772224c10485b9022629621f6c2790c8613f44df83ed0b7317fc68745b3923a11721f6d17f2762045a030c01303820ed40e980612486316c8a240618966165c38286e100260ed49e981d3077a0704030917f2aa24d1a030c0610966165c3828013076a4f4ca508357917e17fc4df406184f2004c1dd83bd076a12cc2cb87050dc24f4c24486dd032e13f427f83ed0d0e1ab435f835d166651ec01685d9166e45fcaa88253044a2e440308b950c76199c428884d08ce458c2d9836915be0d5c57f45b396fe16cc2dc85d115552e568838b8306d22c325c8c4b318112cde13c8013091213fc35f84b30b2e1c141da93d3077a176445f85ff15a12cce13c848909fe1afcb3984fc8d2f2d9c933818b0d2d2c8e818815502b23b1a590c413083644b2589d0bf23d20ae2587d0391fa6060c7814adb9faa37940c48f06954f58247ea44398066310c21c4a69a43e3d0a009c2790ad6004c90c4a599bb63a5c56d83311d3a3cc40c48d888fcb12cc38247e39a5a32e238ed5510c2e1a5435f86528027004c38e47cb86621f8a38ec2790ad62ff21e6c03318860f32277c37306d2297a15ec1851bc900fe0ad925e802709e42b584b300261b94382401380265284a4a82790ad612cc27781b70e0a1b2437093d3135658f494d812b077e01f401382d301a60b6432194810e4a0af4216803f0bff0da41b98a58807f1c743e585ff007e121e23b8b56807f1b1c12b81790fca121c31d803e8bff17fc52f491fa7e20b649f147e582f2121c1cb8b368f973e8c2c18fd48bff05e423b8a6889ef1c942ff91d689df45ec90241138f66376c7d886d116263a2a009c2790ad612cc3f2844f08ae004c38286dd09de0da41b98113077e03dc47d8a590516247c0c381911d560bec752411384f215ac25987050d920ee427b811327e24f8c8c193e52186455c1238b7f068e021495b8eb70ba22de227bd5171bb113be13c856b09661c143648ea30f960efc59180f711f645c42b58d77036e04f427784f70c861a54aac8b328f973a8c13c856b09661c1436484d3032e)))) (q (q (ReplayFast.packedGroup 6 0x1574a5084b508ae0f5c0968ea3282a1a54aa492e303ce01fc03693cf0cc10f5e0b88013015e306495285cd106a129a12ec019075e0ee400987050d961af437c93a904ba24f468f9495255e475c409802d004e1314a5484a907ae4a5a254c013025a20ba1ebc0af0b550976009855d04ba525427a94050b9a17642538b010d2d0976244850104ba108ca7d425d80264ea4244845308ae0f5c12e873d23390f5e01392af07ad097624485011026115c00980ad095239a42539465282a19fc12e810d07fa20d2254d2af1ace00b4082869529521e82126c73d01650066126801111a21be412683910766004c9d493490d7a1b2c14d829504de122424d84a91a3e0314aa4844d0992525440985010792110c2229099099e35bc2da93910d72229c2e8898d12822a447098e23008a0062267c38f1282133a254c39127524d2414d82950912134c3de844f08a602bc3e393910b4239a4a8c85d9292a16d411a88130a021b4c6ec88351ba2107ea7c841e849b004c48f84e309ca145c28a88d10d961be49d483bf0952093447f893d097a12ec5fb92aa923f234436586bd0df20efc48f9495127a39a423f855c923f004c9d484890a0224742ae88ff2b1211fa48ec013120e20be6f5882e920f20e444748ff8026204c2ae847f0b4223f641a923719992346009857a91770f9c53a45d3855e0aac2e9415782ae054c0ad8f2282af41640ab8ecc916b1cf405b48619bc23f440c48efe909752549bf929b010a11b23acc25f25c50cd63ac83351efe0ccc85047df89121f7c98984fc907311dc0f042bb857624c2400ca7705aa2b0a3b9c773196514f629e86948c37186c99747eb8cfa1a2c342868f091256fa3f2c18f1bf91eee83d90cd04e637b23c4ce9f03063cd23b1c02923d513ce27984ed23ae189a355c0f70d551906320818b031a36023acc33506620cbc7ae46b9807600e484046ab88fe55ea26ed29b025601f4ada438f89ba0e3a226c44d2b211a9627193348cf342746b18f788c473c940ca8dfe82ab05540ac896a82ab40cc0aa8ec88ba73a8472345d19ce24354870926920c9137686d8e230b063e44857811b21e9133e3b18fce8967439c7e7818d1bbd11ce7a68d8d030a3ce2236c49109fa13fc35f8838884b1a4c280441da23641dc8868a0516990f9e1558a5c87cb439457e90bc87af39a426686792a910d5e0ae81551e0d09e613c90bc85233f140c28dd2850f4b0c85f88fc850309bc159828103d2090c2e9428180920aac1978b7708e62a6213ccf690f663ba487e90b28437183435a41e195c62d6457a413d916a0efa009c01304f200042598705014e2ff201bcff103063c8a000c279002658440098279176a15bc2488593000213fc27e86bf006e4a6c0428838806f075410d800104f2004ca24856f0d721ce2000c21b002609e42c987030ade0754a248bb50b021b340cb804f027a525458d92010e72180430a8609087e110445d86b52bce50ec019808101b20b7439e81dd03c22bdc2778e150d56424434b85b5291a073473187530eae1d643948719017600dc000920d284a3c5210dc01304f215bc0ea81bb04f204f438180130ade3b4c1c883b303aa0a0412d9201037a18241eb88bb0592086c6e1428183aa0ebc2c9949509de09e438180130ade3b4c1c8826f076651245da8623240206f43008615087e110445d80d305423644159835f01020cb41f28f2f08da07a60f48da6818b0a1c14d86168027031400983b503aa0a04902409790c22b2c0bf90e71f0244640a78331012d044624a82f50219024678490c5220a39ec88991191fae00dc0ab804501be0abc9d1841d262d01d64c6818b1609004e06284b30f020ed4382801304f2044414884e309ba200403a86c906ad01d63c084b30e0a004c06282911002044413c81b319de0ed41de83bb03a2134c0cb85270c864864212807522163f5c73d8091221d0a460888013018a12cc3c083b50e0a0eec0e982790fca1744244851527a63afc8a386a5016e180c26783e7052200c4a9982070d0e48fc2dc95630f7622fa2e8c78109661c1406283b5002609e43f2811103a2149c2108d710dce18bc5fe43578a2a1a9458884ce822303142598781076a0ef41dd8705002609e42698357036606c44008643243201d4784911321ce43148828f81006e055c0888419046e03b42e8435784f2004c3c084b30e0a03140e983b50fca1f7c37387890c0618bc05b914506ad1f96009878109661c1406283b5077a0eec0d788010c86486403a91168fbf19dc33e84fe8f97379c47f8fd68f833c945dd913a8f03075406247639e7239047e3811b1f751c563578b428b5f307c27d4019a5621c5c38a82af0ec61efc72e80191d110d4e729904f20961f7c06f890685ef0cbc55140c58026031417b81cb127a525448f81b685ef0ecc062c013018a072c06285af002612cc13c835305ee251c0b594b10e0a04943648105239e25423afcfdf0c0f41140c28dec85ef0d4ca4a80c51b2216bc00984b304f21c141d786c90dbe0e0c30384891a3e131c4a89585149e06dc11b82f709e65614453864315221d7c2c18fa91b66413c7a680350f951d7e7f6871d9bf6061482a42f78912525425891d70a024aac52282f723c601f40f3941f01a5181e3648279149e190c303865b1c25181e94d8083010a1784a5196b286a7) (q (ReplayFast.packedGroup 6 0xcb4409844d249e4a6c09588d7010600b42fc89e7020e382c6a581851abd11360099296871f006401286ff077e0e445fa82b3071e57ec5fe438f945215b4009838f0576113492788d70c8619643538abf15f25874243444d8f4e10b694b839915650e3e2b68014865b035cb5880d480eb0064012856d0d9a004c40c86ff0dee1be41df836507220cb49d480c500ea11ac21687cf00fe0b3c2799495089a204c10e838e89e7004cab287a7117e0b9494b8ab31062195432c839902ea3264a75432d877e2064366827f1af2025422091af09e60cb426d44f384fe52548d7801301ae131e85f847590260e3a04ac8190d9a55cc2a0867d2b7d009600c801308ea4c1c263870522de009407a936f016618c401480952739009623a8019004a131c382916f09e613dc2dc85178fc2196c6a344f780264c1c44944f388ea138e0099153260e178a270d2f11939133e17f8db6898f0ed423a44bfa9a2529c0c194f10c8512d627193d088eb0064009857d004a1c146ce83cd09221b941c684112c290f368b78bfc85230a441e6818703223aa21facd03046e3b4411881831f5d0a4680e83f51dd105c62c195eb1ddd041e7ac88d70522382a012c0190e0a00941da8d2b2409009638284b508ea525400c8013077e0e3437286e30dbe293c012812b2536009c083807d0a824a2430a8609059a12fa012ca4f00260d0ca4a86cd091655cc30484410afa00940b884c7097e34249819288897f035c25ec81313ba0b544f344b580321c142a7924f108112a60e28b8888eb00642258704889b00a401696af0165112e22486ef071a45bc09595c725350f6603f808329950e3e1ec838f13c91126529924f09b9110e2ae8d870ab50f261e48a0a887b004400a43d781f2082a124c2491b62064c0c38d9e879305e45154357a4921c7a168c0f502d9006600980190aed0b2e01696208527004c07b85a10bb223f207bc29301ee1cc4abd87cf1c010a6e62b8cb30306324211cc5d902df196c30d40fb8832160c4418722812339a42ad844880eb0a6c39880c50f9e55ea021cc230066519433f810c8033004c00c83b5260e454c1de83bb0086138c27084e5193a05bc07a80f111a21bfc37c92c725e201d49598223120e1f8419a8d6116d22a7a03ac125097a12ec27b8bfc808700641dd83bd0026454c1da88d10dfe1be404880750b7e13d407892c7002605848a993070bc25254009813f2566088c0168205053a04b43f08fb11ac2196c0218a8a80eb02440099153260e01d49b580f12b3620a413381670592025c2f18356812f1d6ca414075812201d416891e70b42004c35e86cb260e134c2358a57058e099c13182cb025a310c6e5925507fa03ec0038239012e196c1264097a40a059c9558937098a025a168c01322a64c1c16885e3265642fc1abc29d049a04b432d87e085a3059c092802d0bc6087499540758d7a004c98391530bc2134c9598ef504463884483833515e60f240ec80d907ae01d46b987e115b60d5c24d82d087af1fac09292b90a010f26710814902ce01d46b987e115b6126c07682d19ac210645b4871a8123004c8a9930718f203d49d485bf01221574059802b1f82178c6b480748123004c07a882900de16fc04893a904ba03d498382d116a20872168d153260e178cad6428196a217e2048c6bd0d96024212ec46b059a099cacb409180264c1c8a985e1275231e49598ef5044601d4244850123c6100494584c90062241c19a80911cd200ac1369414812302b44a18edd1d16549c3218477165501d62ad881500ea0242126c6411d150066009801903cf1bfc2bd417189c63ae2030c64300c22a42082c9e714760e841cd89f481b74abc013824c8033004c00c855b01b6072c13f875f06ca0ebca4a958508e6205c19889f713ea27a450089fb0d462a1206dc0190ab6004c06d83af07660e44137829505361c1436586f9275204142249549018a004422686b91b7a0554ab293a92132045c221939107921e9c37a85ff25620e6494b41179b7a0554ab29099088a018427a83530dc2190a030c81700c216c42c18642820b5254095929b26fe205c01680830bf2133a06dc0190ab624f49bf891c8033122400c80db075e072c39c855d255e359c08287050e4a2fe206dc0190912004c06d83b303961ce42ae84c109861c1436586bd0df21c949558bf923ae020c03e811702e20b7c0f38a450de1079ea4b82d082e3130408b84c323ae240a06dc0190912004c06d81cb04fe0e44a4a87050d961af437c81e717be11d40b8850083cf205c94b41719a3e4b6c23191af23c64c3c25840db877e00440098019077e0e4438286f90d9615740b8949509ea0d7c15d82b31cd213bc11b825d0502036c159841903cd0a0635e86cb0c66122425f8bf90fa2189a0f3c63304de3cbc22e91af065a398c6b092b082e3004c00c83bf07221c1437c86bd0d96157424485010e4a05c40f3825d8c664b941508617065a10f4aa680d683cf36442778a2905660d7c38286bd0912140439286cb072218cc00988132692079c22582831ad6196c30d9255050235844f241e787224d2440984890a0218cc009845d235e5b3485f932b106a186a0b8c7250c66122426184f280331224269801300320ebc12e84e309c2139428a88d10d961be49d4881302e224f425e84bb0d4a2ecc665417182e2) (ReplayFast.packedGroup 6 0x93670a80b722de15ea11ac00726fa02ae0088383000d004600880f9000e460c47d80ab29c5055e07a88fa806f0dcc4f940118e0a004407c80070d9e0e0401b8a5309ba12bc26186f90dee0d64a0a4037800e1c1413480f900220e0437486cf00264ea41a483b5075e0ecc37c86f7057204f4229844f085201fc100821d049a38542e582350c8620d421e8157004a12e401b424d8022004c07c80070d9e4ea4382838104d20ed41d783b30df20ae409e844f085201fc1008cb1043a01f42299391102610f40a284ef1412134c2b684f51c2a156c73182351172126c9b0413d8aba02dc2b6807d028a0a6201bc025209a412472b85d70f6e0e9a012c583006d004600880f9000e009447d80ab810201b403e80ab01ea1cf409e4025802203e4003918329c5004607c800700264ea43828269076a0ebc37c86f707660ae40088025292a093403f807d043a05149d785dd2689093600380f90e0a004c1da83af0df21bdc1d98011004a52541c086cf2752467497189d7004e1154a9281471576045a012c01327520ae4134802500fe0874009824c804b1b3c1c092e313ae115455d802509ba298c8694025887a0092008c3b3000e03e400993a90e0a1be415c8381075e0ed413480b7016a01fc03e8027043a04fc23a8011059d09e63438a6284b715ec208857c849b10f423a40f981f2092634880070c1e490207cc01301f21722111c22306620cbc6c28f2d030a3cfa111c2230666371480681851f71063e46b856d0ab504a609481e9065e365a094d2c302dd03e607c80070252059c09282f5076a0d72094c0f9292a001c00981292486204c5df8920825303e4a4a80070d9e04a437b83b304924d8c33f92ab043e196c9db818e849303e4a4a881300260cb20c7c28920922d9c0d38f50825358e400340f98026063c983800704b6504c921821d260a454c367918306ba4514100868705ea180c30592f52bda03e430881290492178c2e5824d10d20dcc52540f981f20b7a12dc3b5031f001c009873904fe0e041c1870514520ecc1d786f905660d7c21e82bb031e09949b192870cfe1a4c17a825b0c86071412e84cd0ab658140a38af908ee16b457d425d84fe114431a425b8e1622bc2ae418f9452004c0c78d3703d20cbc127c2ab1545063e514818f290607a42e982f6831f093c0d1819d1aba063c702424f9c0e49cc0d482af1b263e6c13982ff1479092619a8a870da228fa10fc72b043e3d02111cf471b160614799417f93fe1acc51d41378096011c3c487ec825335843084107a9ce304465c819518a103de1bb837913a1036e37b8704807b156401e40c59c2a0fc2030d02d06664032012d56507ea018200cc1791415001e0098019000e0314a4a802507ae036c695916f0256009c94b86f11025036e00c8007018a009407b801307ae112406d8249292a1c142b68bfd249e4a6c09588d700fa009c068881281ef001c00980c507ae0094a4a801905b203dc2258d050e0a204c2b686f9052503de00382dd05b20064062802500260f5c06d9495049203dc0958027019e204c46b87e70e0a45bc94b40f780260f5ca4a924f1a75036ea50937f01b6072c16e895481b705aca5081cb10321ad409440c5800e0ef400c86cd000e004c01280c50e7224f437f856d0df2241c75180f708fe55d2062c019000e009439c893d018a2dccaba40c58032001c01282d90e0a45bc08340258766001e00c8013000e009416880c51356493c06d40c5804a001c00c86cd00261cf406293f1016e4674971802725760ebc49e916f025a3a8ca0a86370df2190c25489dd147628e49658520818b001c0128019002604dc2b683a9275211ac1d786ff018a0a4209bc00700320ebc1e68704818b041c9278907161e031415e82af157e190a083c0130f4e22fc2168369161d031658e8e4c812b3cc40cf8e3a80eb0f3c03282cf096a4bc2012c00700321b341dd83af004a26ac9578169039615346b384c1012a1bdc955807529b634b497c824f19a50256003802507760ebc0e589ab026e006203ac2cb255604b43f14025875e0eec39c40078032004c012856d00ea4c1c8a9800718f203d49d485bf076a1bfc37b86f904ba0254acb812d005600a41ff820128f21784062409581ea16fc00993a918f2454c2b693070d9a0a04083853709c642444838095042e1694102410780264ea414086cd068620641ff86b5042e17342f08907018b3bd404ace8b0cb6184413c40078032009403a86cd000e0ed437f86f7012a04b406292f7240903160099153260e178c28b409580264c1c62080950026454c98385e3120e145a04ac9372409001e00c8025002601d48a9856d260e1b341a1881907fe0ed437f86f70df2031409687cb292a2094902816704160254262924f1982049403680f11c2a18040bf92c7000e3424111833507ce4882062c0130ce20a7404a875b0f964dacac3895f217e358203ac019004a15b4366801300ea14dc08393a927220efc37f86f9072209bc06282950b46168403285d9080e00ec6b4840b04b65254a508813106a286c66683e31a3a056420f425b8b4217642058065079e35a401d93910536005427785b3256212fc5849444820f006403a85350a6e00942b686cd0dfe1bdc37c83bf07220e3c08384db04b62b243ad85610542130c2fe853c820f5284a4a83910026))) (q (ReplayFast.packedGroup 6 0xdb41bc8a0c800b0ed40024025836a4cb2008c07300e24e92002c3b3004a00142d085d9000e0e241c58065079e183430785a3075e1c1400881b50ae615c4203864300d201fc1138c0b01220fac18f801f2a5a16cc04e849b016e11140218dd880d3521c8e14011800e0e2c38283af004a0014008856d09ca4cb40484043838e1ee4a7c40258766001c002838b0712009438285730ae20ebc0348065079e18342fe82f9036e02449f8831f08ba1ef402140698b42176403283cf0f56017c34186910b4a302c28e82030442470c25b94ff198a33d45468d2f1906246468d8cdf0666233a012c0050b421764003838b00ca00ec1d787052a0e10f45808d0d1aaa347414480fa802354ec1c486910b4a0ca4a9e8202800b0ed40028007071601a2002c007004a0c441c58005000e128c00840058766001c012831f062e0e2c11a82f9000a1c142b99487008706dc9f88042800b0ecc0038025063e0c5c002838b046a128c99687050df21bdc563807527e2204c166864313ce436c54882af1c4501d6003932d05f2010a034c6cb0e09010e52795850ebe205c239814f0ec23ea46d08fb304e6005a012c3b304921b2c012800517fa023412486cb004a08d400380690ae600145fe93f1036e190c25195650df21bdc166934115220d5c021406980d2009412486cb000a01d4046c6f9282901d60038069004a08d412493f1071604f2034c3b304921b2c012823500d211149f88005000e128cab283af0df2293422a823700ea0554321843d022e1b8418784ed06a501d60028235004a4fc4124800700d21be416683af0f9e15dc2a095730d262f4428e84c7065101a61248235004a4fc4002800706fe0a3c37c82cd0f4e10b46de40438dc223ba012c3af0766001c1c5827f00d209242b8855b0aba15cc3658005046a1be437b82b3008606dc01282c9019a4a74003832905e2079492a816e8087001c2518042804b0d7c51486e9032e0be40db814b004a07a411182ab17421ed41d540258d96128c85f802507ba0ca4afa869305de0f4c2668c0b043901a6003838b04fe01d42ad8069091215da034c007071609fc1d780750ab6157411a80050e0a0ecc37c86f700d2013436584a30d2a0bbc1788c390c2e114421e84cc80eb001c11a838b000a09fc38283af07661be437b806906be0acc11b86cb09460be429a85370ada1a548ad86171cee0bbc6b5814b00ea0b24046924f0a3a364415d84190cb6186c9ff813723c902362b0843d04ba133203aca291a6e07a4111824e80d30acc1af86cb09460b3403a855d0ab601a4046804f17a21f448db869505de1982046c35f1452204c09489d305de047411140758d9628a425185350ada1a5473b82ef102604a2012d0bf100a4b0a00ec4a31ae9001611a801d25c601f430993f1000a001c1c584a30e0a06dc2b9808c803b0ecc00e8613000e0e2c25180250622004600880db0d290096003838b003a001412485710ab615742b982350566596430a86130c06128c37b8025008606dc04c892307c21172021d423276e05ba012c6f70ae215742ad86150c26180c00384a30d2a12b422e401d800a092430a86130c06001c1bf823504fe0c5c18895850dee0074a9684b108c22ff200ec6430c2a180c0db8c9508be088c36240058c16184c3018007071608d4251800525c6579c03e801d0622009400886950dee0922012c6150c26180c22c825b0dee12c4aab401d846a0014971807d00da184c301860b2a92001c1c584a3003a0924012882b00860bc409f4025800e0e2c00282350c16184c30195e7003a114c124807525c601b49f896ed2a92204c01283af00871bdc0b84025a5c6001c1c584a30d2651940c786431c2a009432d8042804b009482c41718c26128c194869503be14d4611855a80eb08d4971807d00da020430586030c26552430a800709461494aaa92131b06473a021c1712045007611a800525c601f430980070946007402186f72d11010e11a80070716184c3058603000a552497195e70c2a11641bf96ed003a01d4036807f01024fc440983af0dee010c177892304da0f0c49640438c16184c30186152bce1164971806d2a92128c34a8329078e077c0218c430c86235c370905480eb01b4978807507c2248a00ec6030c16184c12d95e6800b0ecc003837f000a0924309932d06220c5c1c5823509461bdc34a80112b0a007464a8223102e27fa00ec613265a001c25186950022293c409801d058e088c4e9401d8c26001c251869500221854305860300a2078c00e849704ce310c2bb401d83c6184c00384a30d2a475c3ed9699010e020c91c951b003a0ffa11cc1851b8d00161d9800706fe08d41248a2905f20acc1d7835f046e08e404c8c95052207a402482ab065e10f415d84ef17421e4c3cd87650422001420c87168473001c12486f70566184c25182990fa246dc09f808504710a6600382350716092413f83af06be1bdc15986130946204c14c826304ce0b1c028843d0576063c61184cd0d2a248c1e183df04734b1c11c42999452274c09481e304450a4e25b851c85230364068424d804e051a124c00707161c1211ac389000d03e62f48bb88157308c26540118a6a424a003c24900221bfc055801101f208d4003815794a64f4c26e4007800e03e40558011046a055c2e28013049a129c140c65b0521) (q (ReplayFast.packedGroup 6 0x48fc08694b71a5253e429141298c1e17f414f8065079e0a92086d3390c8503fe045800d000a01941e785a10bb252dc6868ccd16aa0ebc69a8d1d02b21eac0758065007603fc6448cab033a496c0228857036a312a07fc047240d022e045800d01fe07e42d085d9023a04a207fc6e5011703fc045813710be003434786910b4216942ec8129023a4be407a8625193a043422185710e09047634885a5023a081a09bc0ff077e003404580ff2a3a04d642f850d0816019401d85a102520a64a6d824704de485407d94b718da34346668d3519f2054c0758b768253183c34885fd06560a7c00394b71a1a34a4672875104e2252a07fc00d011610f4382408b8252003434885a5026a022c0fc83bb0279022e09a951d025239a40068065079e183434885fd0ac2156c9858529077618941938943000e022c13694b718da34d468e80ff195504d6094800d0d22169409a81f9026e04f61938007040e01aa09bc13503f254740948e69001a019434882990656001c13694b71aaa4e3c6364135801a04a4a8e8e6901f6156c38294b70ae235546668cab1a6a06740c74129aa3a00340028643296e0ed4a7c8ccc801b164c006411f80ca012467c949319a1047614c8326822f019401d82ba801b1c0c00640e7835e4cb2006c5970019007eb3f822f296e01940738c2c801b007c006858901b6547408b40c78772031a08bd4b71ab502a6a5b851e803f003409e8589022e54b400f94950aa2024c05483b91b5102a600f8093292a1a442d2811d064a02a4101807f016d02a6a4a8691064a0554148952d0936040c0af824f0b02019401d83cf0b4216942d180a903fe047ca8e842b296e08842038d5518be08bc269871a823f5254348832503fe057c08180a904de0554148952d0936093c2c08065079e16842d285a303d254742158b55080e134c1108c5f038e04a43b9411d82061a0c347860f0bfa16842d19509053e02dc040840109f6590a08bc589027a0034127858100ca00ec341868f0c1e1a4434485fd0b42169433d805f023a13fc0a0811f0bb24e141dc83252376045c1178709026e1cfc2a8929b010a4a5409a411f801a04f42c481410c1e17f414f9509023e5474a5b8ccd195632245198d1c823f183c2fe829f029607fc2c4868f0d0613fc02f858100ca0f3c2d085a303d254745aa8137015a02bc610811f0bbe556a0a5c5a5040a0f642a8952082831a3c34184ff0d2219ecaf0860f247e16842d193f10ef606e420394a513b624fc5128a07008605e464b413d801a1a0c34786910b4a19ec73480fb0b1257842af8445027a0b4c9c2832b0772314c165413d81f6093c032869105220504193951d1ad204f20a0c291049e0194b87951d030204f6a5b8d55199a31b415c8caa818f1a4404ec32b00d7314c4b8400d828205bc0358d150766183c00f860d013a525418f82f902aa54b424d824f0b02019401d83cf0d1217f414882a1027a5474669932d032e033406381cd0eaa1d5c3ae87970e32467c025800d29ae5c1c3e6960303ee0cfc2d3828d2e4501ae0a085892a3a0ecc035851f029652da0b7c1410e4a1624306868f1cd2150c2af414182820ecc2c486830d1e16842d1816f2a5a007ca4a855101260e240de80b72a76020420084fa82df1624a8e81bb2752183c0dd86050b421fd41668835288a279a09bc68f0d0613fc08e86910cf657841278065007616842d19561026e06e43fa849b080e31fca52871b142e32f46234141876616242c086830d1e1a4433d83af02825784a8e816f16fa0ca40b993a90f0252dca5c885c82e72df409e869106520a44124824f0b02019401d87190eae4ea40cb8781039a08d20b7c5a5037a05bc0528811010633da0b7c2910c1e1a44194813d1c6209bc0b98045001a05bc61e8c2f186e1cec61941738492093c032803b0e321d5c0f281cf046905061d781730b121a3c34184ff1cd2181430786910b4219ecaf0810d1286157ca8e8315028202b40dd82cd106a12f468642f785ee349a18cc05f00ca00ec67e83351a2208dc31442f780ca356c6148db919c108ee30785fd05425bcc53e422f85ee08ec1178ce885ef34741168cf885a312dc34885a529420c949c295a103f21c942b042cb8b4225b44b789732966552a054d2f903fe543404480a9184105060cb81410ef50af6138827518250296341868f0d12169433d965701490aee07592168573127c3e142358d220ca4734823512d10a9665694cf2e0229f20efc2a503be0192157c0651836335c8f88d28853703ac65980e518210a662d293a0852303ac0768cb2851f5c64a4342898a8a151ca80426d9a4634a44758c5c827b04f4b78823119a90476550811c84bb01941e7860d0d12347cadc8e9a82ab05544078cc284b7012c0228c44849f104c032424986fa33b211ac065079e5302113c19f039907a667e8c91030e32ca0f2ccc929de31a20f1c37116b6482a0efccad197230446dc8ccc838f019401d92b1250208dc64d4171976633120b7cc33186a060c617415582ba056c65b414b9992329c0c28c28826b332409a8ca6827b5bc467d4137997607e42af412998be019401d80eb0e36354208eccc302a231c208bc049008e31ca07dcea32a2e322c0c58c5081b734b43f18c11031a322a048c5810ad60d42046c319077d01d6011806f024d01a61398db68087) (ReplayFast.packedGroup 6 0x28ea064c5810c7a54b45ba800d09461b340648685276e555a064c13d0b9e150c094863b0dd6214440480c90ce22e7c77d40c9825218ec375884d24960324021874f020e4a644ec413daa5a2dd41c4836502c90416a9685cf253604ac4d58085010601f401680270bc2307494487f5147618ec63e8105077e0b4c0ab41058c2a0d941d9813d14ae04120c0ce15276e0a2206dc55f01b606040a58001190217620c0c55f18ca16041a88701139a387431d8173939605cc33a810c82e726240b7c4711345036e06d814b934611c44cb4105820a05fc3bb40fbaac2047206dc55f01b6158c0b8814b1425036e06d8701139a387431d86eb109a03ec925810da4161a6c4d640db8b9e157c2c48701021a05bc63087390656036c0f58a392d4e28d20b7c10d06ca0e240b78171823a4ea468b416f9476059609480c99472593440540b5aac202d405b82c7005203220abca39117a207a0aaca0b072e27fa0a5c4711439050656a8399170504f6142884c826b0e741d28aac82531ac4513410d8b9e157c086873918f6558406d8a3b02fe18ec08388bd2416207c41d82d32292199c08283bf116222d2086c10d023f036c68b410d86ca043208ec11d10aa3eac0d48e54823b21548234117941628e4511848113cd043651d817f0c7628e445e8768820f287c2388a1481ff0e544ca40fb933203ec4d740dbaac2036a07dc84d24964a6425540db8fea0514ae38146818f053411340a98c921f22052c1832db9005e0a68016813b5984487401f810a007a045c64f0c8d01ae3bc9265249901960ad88da80c741a495940178342005a02fc40f14e101560a9836280772dec4d4401f810e4662008c62b0c59003600f8055001a54746ac8011077a017c0068d0700c6492401d94b680bf004400681f48077019420b8011001a00ec34186050b421c1454783bb076a346c69786fb1a4a217c67f837700be320c63f840280c7004400686830c0a147427081f52be21c1200fc00d1a9a1a2468f801100ca00eca8e8d59003e4814a9682f900be320c0238e030776346a02ac00d00ca0f3ca8e8d5900aa2fdc032800d00c630940358447001a1a2468f80111946481403283cf132e0634692831f29ba2e72035c00d1a9a1a2468f806518ce127c2238b9280c71a240068d1f002223d400f4011801a01941e78bf7001a547466280110c86355c031846f00d6268a031c00d00c63562035c00d000a2eca031c5a10f5d00460088055801a16346ab4011803e00342d085d91ab21a2468f8065079e2fdc3d8806300aa168ca5b840100220204042808707660974052823a80c71a240068d1f2a59015600686830d1e14043ea8be0803f16842ec8689001a347c0328d4d1ab254d4633401182e2003602a801f001a0044302860f0b420eec1de83b5250e1fbc09e401f801a01540318053009e1a0c3478bff2422007a031c055001a0044039869100c620fc4398007000a0c9c07f813480c7003402a801100a60144026804f0b42018c002810d0ef606dcb88888480c721cc0064055801a014c2c4868f0d062ffc0278593003f5294488400d80d607e402a8063015204dc045809d003e00342d287251156031c1018207010e4c1c09086430b461c94341868f0b4230fc20081af09f6529433440c78152018c035801f03f20154a8e813705ed018e031809d80aa007c00686830d1e0a4c41f84211a021412045c01f0c1a1a3c2a14063803e53d4006864280ab01541de805500c601ac0fc86910b4a0eec193820718a654745848d0d1a5233946368cab04e2062c4a9406b803e00340454063876a01560358063020e015434880c7170a0272063c3b900a901ae02a85a5270a018c348832b01f601aa031c3b300ab183c2fe951d0152031c1518107053604740948c17055e0af453e8141057a01946728c6d185a1d44118805502a6419c1e88062818f02a400f800d0d061814063811d03f20fca063c0a92a3a007c30785fd053e04a49f880eb01f652dc6948c6d195605943a896dc8153003400f86e501171a0c30283f2803f022c1de80c701525474045800d00ca0f3c34887ab01b6007c0fc95a102960b44192815502ae077cb5d822f023e045ca5b94f8803f036c06380a92a3a022c0068065079e16940a582d102aa05bc63b93850e4a158424d85c1003e30fa0b7c2d30d220c94a5b88210595052e1dc808a81b7003400380a901161a442d280db270a38d2063c00d011602a406383b91709031e07f80c680d70ee403540ff8d2216940038107270a0caa054c3b30117022c07f81f9001a1b9405481370e4a2ff209bc16701ea4dbc9e98cea8153003404580ff2a3a1b940fc85a5026e20fc0b584b71a0202040438ceb0406305c06d8b55015104de6ec810d00ca52dc6868d5529f22d540ad886b1e5503fea8e8137011603fc0b3800d0e0a0eec0b780f5029620a4149416f8bfa181430786910b4a0a8c392855d0ae24c1ca64820305920c9409e8007296d052e07f800d0c0a54741dd8705011601941e787ab026e059c30785a10b4a168c07a8c790c4a20a40d98407059a096c112842b27b6094409e94b7151e001c17c81ff02820de418c8d2282831684434413d8b421694112879d1a3904de1da80ff8116003407f8293186215b438240ff81fe0efca8e80ff0116183c2fe9509053e04a4006860f0d22))))) (q (q (q (ReplayFast.packedGroup 6 0x9d40ca877e86a7193c8f1413d825a04f218ac22723b908fe11f83148003162c2c3800085a70b4c31e40bd874602f43d14345854a166a1a1c0051fe50cb61ce836b10b2240441d884d22cd0abe97482af01ad0c6630e946082370c64196818d1f863ccc71e811b1f71063e028818f066a22920c7c8bb07760f9206dc18f01b50cb66e78d8b1aca046c6e243199bba06347e64315a17e239a17bce1d1e1e26d2169c013070a0d42168c53b26a10b2e1308d98827b04f43d642bd9d9638640cd8eb48183038423480c0807728bc4ca803b16dd0aee2c382a485730ae44b08ebb13290ae66e6897507362562020c04113d50acea438326855f026c09442a58e06000200cc1770031083e5968bc9041e2af2150caeb222100760bb817914190036006801c853700342144299801a3132149c00d0a21085e0068216850700341414291801a456a146c00d15710a260068f7a850b00343b34281801a2fe2136c00d0b1d097600685bc84b70034adf4253801a31ba128c00d2bf5093e0068d9a849300349174247801a2b3a11dc00d2a9108d6006955684630034a46422f801a4d6a113c00d0fa1081e006942883ef00349f241e5801a4502094c00d0c2d041600686948003000408281290a8e26e2094c701020a272c08280010aa204a40f481e5025107a60ef84d083cb1a6c905883b22ee5a32094c9b10c3a48ac4ce411f9b9a260a08bd20912f104163808104808327b44f789e900822782082c0010a8e041408b8bee820b041408b81e50002154408f8129109a48940f49677179504a65e58129168d047e08b81f9147104160f28177022e00042a88105023d07a6b348b5e82531accb12411fa93e4cfc5d6411783ca00042a381e9022e047c0fc8a2a822f00042a881e503d207dc08b861d245604a43898b2c83ef07dc0fcd16d0025045e426924b022d07de30e922b143907a60f280010a8e15440f188c303c6482c41d914926a22ce20f2cc070002151c5f880010aa207a40f28013147507960f2920b107645dc8b6958f0c3a07945b081f586e21cda0f4c55103ca482c41d917702ee4cfc0f441f1873e572a0f4c1e5241620ec8bb949f175d079634d8bda83c705dc43341df8d66260a0e7c147028a009c03e80d0823f047c59c41c78d322de20c7c37106f2297a07bd2e7002500de07b803713bd03de00980f6830316042b5863c806300ac018843f183905960bb89bb16d905560d18f76821b0de4086413d92ca253c1b5894a821b0dc44ea40db97020db454040018e0204344e5810d01b600042a285810c7a004c5f78ba3180e2d1c218861f0d6604f45c08179072e464a09ec8c726424b646018ad304a60552086c701027a00042a2810d1371055e91589a2821b043409ec701027a000406d85450b0218f4009861d17322fc459c8bc1085e055c08fcb6b023e0dc459f4157a6424b644638ac304a62fb40aac3a1229d04f638080db0c3a04f45d2922b171d04f6009861d22da047c41d9177025205e4abf86632c8a48ac3cf8b2c82532e0c9158b56823f50d4975837116f1036e00080db139615144dc8701021b265c03589cc81b700042a2870101b62fbc51c8177180e2e8c2188531020b1fdc4299351168d036e000854501b628ac00080db0e0215140828bf0820f0dc4336839d286a197c3329628820b2ce430c889a81b7036c3808a13147648b450e40db8e0205dc433817701b61a6460040dba41620ec8bb949f179900ee0bb8a0e8003000401d87011399000601d80012a5a157c06d85671da6041c24884ff13961ab408241079da638744e58105821a20ec8a4877701f726441cb898281b70004a96803b0c76157c2c480db0922212c27f86ad128a03ec333884d249604344e540fb8dd2387c990894881b7157c4a289cb021a20ec63e91491c3e055a064c0d10fe900ee000952d0b1206ec01d80010b1254b43808106807700042c4803b2a5a06ea01dc0010b1254b42af803b10962dd451c8a2313fe032442d932102a900ee00085892a5a2dd451c803b0abd032651189ff1736216a01dc12918fa045c41d914902aa1dda000c0010e022734000803b1396043441d9149038e00f68fc89908077000438089cd0abe00044e588bd130659041cb889b132231944a2400180021c04b2240018abe03242c48581023e036c6328001190203ec01d9693007a04145a383971701041608283970bea2d5a082c13d06e2041209ed4351076452431d818080770b641c48345242a00ea07dc55f1902157c37480fa822f078ca1a40fb89221b3490081650ca618041c4813c81b7045c07d80da83031c543754117823e045c2af849101b605942a1956105b218249a44117822e071c51c86e902fe18ec96f8172823f18f408f818f1472289c0c081cf13ba0de49c0883b22924a7c50e40b5816e55d403f80b4839f0e2445893a901b506063c5863b03021baa0c7c117031e071e1bf82ed08120c9c12392452826080a0c7c78b03022e6c3bb4181909a492c51c8173917a482a0b2d6ab01b71ce430d83b301b500f60f883b30079055e31d8777070e386a09ec00d0e72129c355828081b7196c15940c98abe036c2c4813d01921c042c4855f139a387431d8c7d02e504f6a9684fd084611b2064c70101b616242af818118fa0322082c37914a103262c0863d020a54b4064810796ea) (ReplayFast.packedGroup 6 0x20243ee9225022a12142f684a50a5a339c17082e905ce10d421b92ad247e2e6c4698aa31682097c00d8a550ed6327c40e87870baa085208ac52b089a28ac22480a10c760ad4375885101621604089838315860e942298a7704be26e49ba8007022a3c42229d1f326ba2f0215ac44d0892028408986b31672028435786b30b020e0c2298b4308aa18bc15a445381421acc5cd8cf10fee49bc596444d88a645b4050863b0026209c22680b088ab190c242863b01622f5467386c488a707e44dc444d890a028467389828897188c88b41138e060e0c089444987064ca2221c53b2c69063e056818e8863045400980191fb23ad41b4952d240a2dd450542bd97f6280c08782bc885f38cc321442d9f4a062c76144298072380a032c58300c90e1e1c39034807b1c044e68703007a10a44e5842d118207a60f489b8885b2514214870313961a6c44d8982807b1c0c38089cd007a10a44cb89cb03be512426889b8807b272c38089cd08524a6441d9149007910a628989ac884b160c5b844218b12103e2cb859306890d3e175834e8043008420742bb80420aea15ac02105690d160108344883f008463a400180420002165c02105950a9601082a48063008401844178042259a1f7c021138102ae01080aa87cf008466c429980420a621c7c021115d0d860108c8e86b3008463e431b8042323218cc0212525048e010812285a70084640420f804231ea0f6c0210a0506fe0108c54837300849ed41a580420c6a0c7c021189d046e0108c48816700846214089804230ea03ac0210e1901ce010836080e3008461c406f8042308a036c021183900ce010803280c30084044405380a6402c030405394d23d1a028c5832245013e01084c102424612026c75927f5008e37f88a90e022f2c011804d0c3a2af4596840b16ad0136009837f25ce26841078a6b06f24292011c013266257cc3568bc91796167c990861d165a2ee45ab82eb285e1b0441d8bab22ee52fc5e092a117f9008648280210e061a82010c04d00a60084059802310e601bc036807100e60144321804f0c7a21fc43d888911164a7c97692fb109a2204925854524161a6c43e404f8166008c0288643009a0084027818f00ea046c43f418f80460144321804d0042013c08d887a80eb479c439802300a2190c0108053009a063c44488850c3a0fbc976847110f215442a3807506b249dc0c58fea831f0144321804d0042013c08dc1d5037d014623b89048043008443981f903d9008643981b9000a0b4c038806d06320b7c4398021233a06940f6802300a2013402781b70776063c604811a863307b4028804d058e0ef4b2c42d390e607b400983890372069432182d30e0a45bc47442d3837206940598574834b21cc0f6801300460144026804f0ae20b4c1da83bd07761bfc8b682c7031e24d4059887306e2069446f88dd06322362169d65903d906e62c080b310e607b42c482d28167008c44380b303aa0134059856b009e06e20f6c023110d02ce01188872cb201bc439806d03b2004c1f3838b071e45b42b9804d00460144010804f077a0eec163842f03da4f4c059811b083e11dc55441ed80de21cc03681d900260f9c1c5807303d90f9e037806d03b2303c1c7c06f00da51cc0ec402380de01b40cb802303b20134027881286430f9c2bc41ed80ea149c20b8326834b1a644944023834a008c026804f085106962c8802380da008c0378873032e0764029804f064213f421681c51216069447c402380460c84026804f1ca2109479d832100a601340d58740834b0c84029804d009e07b41c784d51d1a06947f540238046014c027832109fa23b423888f68047013c0268421004610c421fcf3b1c8606ac72f443190e605dc0ba88de804701b4439806f009e01343fa8023004245b48c18597024a4674727442180a6013c19084fd009a151c21092ed11ed10862a384210643065c026804f0fea01b40378320885f01bc036804f03b2065c02683bd031d10b6029804f20a23d3c82b88f124ad10ae82b87e51e4110a62c48404884b014c027911f1f161354891442180a6013c7ca913709aa44ea20fc8cb115a0e4c46c441780a6013c343842480f301e44e4440f89463154082440b86e25a44a174409a24a42c415590de880737b46ea82ab1b8d0aee2c582ba816348643818971002627c40588aff1616078c8a842b58db64ab20b9c65113f902c690c80b112e21c0c585817310760ad48a840b181621024586840310762c1c585854d228e25c400989f10e06190c00383b517a51026204883b160e1c3a204c9710812190c00392a10de510268a8840392e20ad60099149056a27c21fac1c502ea0da47d583b51fb10fce996881287e303c410543eba03e39b40cd8fc287cf1bfc2bd854d289659c4695800507cb190c1f1c477134506667c18199207d0af63fa932d0579064e7d58fd90322064c75a8da3265a4ea43fa43dfa5ea4db435e8226862b0c54275930c87b34cb409f83d785e20c9a1e9c41928010f463a69154879f0c4408243cd8e6a1d5477243c3802625721d5c4a325510ea614e837b0eb50e9e222956087332b5cacd43958f8a137c082438f91e638ba1c3c58321ed0df60bc872d19e219ac33987f7279617dc2f787a886c70e5c359918086bf0e5c592435990fa242444040bf8e521d9448d80be86af)) (q (ReplayFast.packedGroup 6 0xc92116c24b19e503fe70f80fe845305dc0c94223a65a4bfa0ffc267051a092416641db84de520a0e0cd4b1f8506d683a906d0602439a0d9cf2505fa43e20d3c1d50e090646210870480a30144823416bad2a1c120b4c99106de272a0b3d24f1371055e2a883e4815b155c4e580ad139a26444a9862b06de055c4d989631345055e0ab89452be6257432589a282af095c1b7817b23220d6c1aa87f70cca21143a140afa32220ec8bb835a815b254c2a589b9015a18ac0ab40ad8aae272a055c39705d61acc2f2406f89463b6431984a325c201bc13082cb024202aa037c63325c20a7c15181ff015a02bc037812282cb42a486782ad1d0905660c88b0e82a30e34b2a414f802e0a5a01bc013006d037636583de818f0374063400d8d1a003200fc081003d050614e841c826b4f8c1f64003829a000a097c02704a504960b088c881fb0424a4b40d98cf20362073c3a5073e2d22072c67f1165038e1ae82f525e902ee4018d3c813304d40a0409189461b3410383ee811b4cb41eb92f480330f2400c817516d5017e55789ca8087010c4ef40479f063f640d39106804b04fc0a2849502120a0200bc0172752005c9f880250712004a012c017004a011c8928017004a011c02f8ff2808f06cc023405f802e0094009805f05f2011c0d98f95077a0eec21a404780264fc4ab08633008d017e9f895610c662714023c93d27c60b640469674806b136c9f14025a752005a00ec1650039005e04880351f5203f400b801303960c5c7e78159063e3ecc1198da101c60be40cb8025067e1e5c3ab81cd0b020d0a012c0350396005c009809101fa0c5c7e78fdf06623ce40128ff2806b005c0d980ba802f024407e8017008e3eec0928fc70456368407280f104164cb479c803501ce00ac0138099281a126c9b582c90b0226342dd8fe90b32017c7f64125877a005a023c0f1025e03c41058da10f324cb479c80f102ce082c2c08151131a2ef464284231fca3fa422383c109aa105424d8398802f024407e932d1e7236847d481cb024a0be418f83171f663f3c0238133149e09cc00b8fde82670afc8c7412f857e033c095c0292329011e04880fd0396049418b8fcf063e3ecc17c8da1194a4cb47dd812f1fda0a4c0ed8f39066608cc7d480e3029a011c095840d08263fa47f284e7259d04be79c8fbb066636847d480e3029a011c0ed8233083204ae0e089330552463c7e34125812236847d480e3039603f401a80e70056009c957812502563f3c042816b09363fb4097932d1e7205340238583164e017c26983ff1fd104be1168233046e3eec7d9886f1f8d039e04880e6822708dc7e740e78de2034470a898c81773fcc048c0bb076a03f4048932d036a278a048c0bb076a205c22481010c0e024438e8151075e56140898ae71b661cfc3a980e7039a0ecc5eb40e78b0200146ff4091812202ec1da80fd075e5614073809101760ed407e84490c0e0ecc5eb8a4f04f205ac08088172b0a2b9c3b087470e8a0be43c28013024a04bc15482c305ae09bc71894830e061134321847b27ad04be013926128b9044e04880bb076a03f422480472b0a053c08088170c0e2b9c073873f07a5039e1198237089a21bc52740bb81fa072c07881670176039c0898013024a06541058703004e16441de80cf025e0ea4530911682270be405d8091025e0afc11f40bb8776072a048c091077603f405d809101ce044c17c83bd025f12cc21683cd031a2ac488240d981b2429a089c3b50121036633c8f89066643b2048c0bb01fa072c11c83172b0a024419786068123036411c80fd0176072c18f844d062e56141198311184e0be404884492a5a044c200871d02ba0cfc3c987950eca1d7411493870766293c13984028227521c07e4091825e06ec00280910226060206cc0fd0176072c18b9585063e113411982f9265a205c2248223086e0ec205dc0fd292a0fdc11c88170892040405d814902d25614111822d178a1d1c3cd83412b0902ee07e949507ee112408082390092205c0e580132536049422a80d901e6293c11583af2b0a053c111813310ee1d1439f80bb07b61c7425d845288ab009c00980d087ef03f400980f102ce065410581250b220ed438183bd004e033c5bd934b025a445a1d8c0fd1bda061482280e71f120634882831721da053c18f907b04660be4080819507ee0ec41c4833f0f761e4c52d873f02ea04ca11cc2392029114e82581851be5113680181851b7d11266c681851e9910b62168d8c886f0404198814f21722b9a21ad0df0ec243e2216c18d1f010fde078820b25122e341fb401d803a28b20cac0f102ce45b4092802705ea4d8c067410f82ee05d41d18b1681fb09fc07e83b50f9619740c68d7c81fb3acc6d0810f013e06543e583b504fd024e04980fc879b36346ea8da11bda1d846ef40c1881a030208cc3cd0231103e1788324880313ac117438584e6225a19dc19d12890ba60cb87d30026126c7c742e78b2a3272061d30722a6058406192f4832310b40c381911d5d0b8624484ff0a0a145420042b59716132212fc1df249908566a089788423103c8ed41ef83de056c0a684d8838308443b588cc822b07040dd80f101a5044e210838480371c0c08985e70142006c381833a80371124050844d0c76044c361838301622f5415a86eb10a2213c426926323e6) (q (ReplayFast.packedGroup 6 0x1c0c32186ff12a61bbc4d680a705ee26ccb1a84790906213c4cb9697016202844c140a78032052c00d854f0821022e00d801904de260c045894507464d44428884d23e6458c0b789972d2e18bc2a78cdd0706268c373935d0cfe4ab44ae408b8116006400d80a70295022e00c81df13061b0c00d8529136658d4427808b2d2e059c05889ad0906028654d89c2811700640a5401b8142022c00d801901f5028600c8d3881171bfc00c89cd0036006404589b9003202841c68991132e4f4c4d68983105a1a7c4e140a1814233c43fb926f0032268a050c585109a458c00c89ad19ba265c05696948033028405980bb0032006c0458b9906fa2d3a00cc0b300321c0c3218a11017602cc05080bf01620e2c381864322da037c68c815108f22d3c5928b93156e1acc1758213274e061c3fe8b970ade02dc0dd952d02b1037e05f80b122da02cc050863b0e06190c23c8b4f164a201c53240bb817e02c405080b322da02ea045c703011502ee381864308f20d7c5a740b3817e02c4b4b801b01421c0c32184770165028637f8c010dfe2d2405f80b101765a5c0508bf12d2a155c5ed8485170605e41c5869f2b1e1fe406f86ed1d8a2a0a06fc6ff01422e0c17586c70fe61fe435b86ed180a203456a915705b2113c33840bb8dfe1c0c3b740198e06006405f80bb016100660cb80bf01620e2c38186ff0036006406f81371fb2064c1de84e107763f247f08fef1fa202640ae82a90c8611dc23e8ab506da2d5a09bc1970e06079a06fc6ff0e06065c00d8019017e02c41c593d30642190c7f08479174a0e745a740bf8e06190c17c8013000e037c00d80191fe61b947ec836908f202fc9e98b4e81bf1c0c17c800701be0e0c10740df8e060be400380130c8636ac50882f9000e190c1fa8479169d02fe009801901623f641b48b5d08622daa05bc0bf03aa1c141da80b7002602fc06f916f27a604564d189cd135a077c8c489b881bf02dc009814a817f075405f80b7002619ba05fc0b7002657cc4ae801f017e1af41e286ff0ae622a4af9801f03aa0ef4015802905c2513c2ad93e71cfe243205fc5732be6045205bc3bb076a007c0ea81d103a602dc36585732be622a435e80bf05c200ac08a40bf894608d419386930a0a1d2427f40bbad2e2ff205bc1a703aa190c05b84770c865a5c2f940b783aa45b432195e508ee268c059cbc116ae0d8c596408b88f2190a01cc2ef03f5007e04581af077a007c01c81b103aa0ed41dd823f058e2574009916d155a065c05d827d016e02fc05940bb847e2ab44ae8013032e037c05d870481bf08fc0598397158a05e405fcfbd065e3f42059ca9d02f202cc72140bb87de176ca9640b59a963edc1588e3681673ef47e48fd9045602d2045c1af077a007c16380390362074411f895d00260ed41dd800c803f0ed40d883bd03a6007c85f808b11524c2411289a116a209a405894950dfe0a7405d408b803e42fc01c81b103aa0ef40e881d30116089410e824101660ae4009823306461a3434980bf001a103ca1b83132186321c8bc823a817f42fc1918a41017e2812059d1452c76182c1358c870285022e85f8b5104d20a7485b401f807206bc0d881d5077a07440e98197003e01845de8c19047a02ccaf9808b00260c8ca9683bd116202fc17c949b24861c149ec93d30982050406f834d0f4d037e7da8e431a163f2205fc1370e09022e10c823d1162490c04580bf22c208ca05fc0b1292a1ecc1838271296a423a059c1af1162490c01c81b1077a0744a438143001a009c058959701661bfc05dc13d060d02ce0098a050115007e0d788b1077a490c01c81b103aa07441dd801f002602c4a4a948315c20c1c1a68990811725344ab401f810e256c00687050d922454a4d864f01161afc1fd81ff003e011605984fa80730eec01c8013076a0744022800c816b037c05f836d0efa195a022c1af077a011401c81b1016a3f84009916d083e0b1c0b280b7955a05e456140b5836244941da803909f201140d781b1077a02d405b90bd1f8606346e740b7858e02dc93a8abc816f02dc6a582ad1abe063473c40b79f7242840c68dc4816b0ed401c80130d0e1afca1b86bd0d020a141da803900260c9c02281af077a0b1c0ea8705026e194c10b40458072004c1da80b7008a3c74a1b4045816e00e400983b503620114a96832706461a4c05d4045816e0ed401c8013035e06c40ea848901760c94177804509d202d46808322816b004c12480b5134251e445485fb27b21c1205ad331116205ac05a404583a2074c0d880b7076a00e4009848901760c941258bbd077a06bc17c8e85219e43bc83e91272246011406f84288497122404385152cda266a05dc23d217e465c1f3801f2cd900e601c83bb016f0ed40d881d121de441c05b80b1001b003415940b785f20bf4a4a8f108073092c1dd83b5035e06c41de81d31d0a433c8779107008a037c05b88b1217e41f414e90c300720bec5a882870162089489394371c0651e42749122816f074c0e883bd036206bc1da824b04a6441c1dd90cf04c237bc05b80bb04ea54b40b380ad224909d6160832700be457a05dc0b1292a520c05d4261a20e09d44a94253a2da460c48b8b1311f62a92125c1af03620ef4163816512b909267ef8ded031a441211fce991cce0aac739423984d600ca119c241047a) (ReplayFast.packedGroup 6 0x31c16a87010c86188413781070d7601e41b6815d04cd01e61a4898302d201e2083c7010c860f8c07b80c70e02190c310836d020e057620591de820f03dc1a480c704aa0b54310826f03ce099c1c9864d069d03de06387010c8611dc4d18b5722da03dc009816481ef190c23b89a301ee001c45440f78c42268c11a8b2d17920de436c877503e102ae2518314807f26cc01f8a49007e004c083858101ee54fc0029187015503de01f8ac1015608cc083803f01ee2fa45398bb90c962f72083c03f0c8a0d4201fca2704661874083815d17ce00fc34c8be0820f1914321823306ee0de4058810714e505763228a30820f041c0ea8a27038626cc1198bb90e022f9c0ae8ac1264220dc5b2415d944e26cc119815d02d5041e08381c11771041e210870113661604524810717ba26cc1c48a270afe08a2083c1a107121604083863325c20644513823300de2f3c34d946f0aca2f9c44d8b34838311c45cb41a18b1a51ba083c64313661c045f382330c3a0b64560863f1492289c083816ba5ce2d92055c23317ce05ac5b2837101562cd20b5c01304660684426924b02d506865f386a926422b020b5d2eb17c102fe1f580bf1f3e0fac05f81a91c9103768128f6f03424332020c7010c8601044c181c5044a01040b58a5501ba07e41bf8013038107e615186bb03f20de4124824509ae07ea0e2c225008205ac5f481c194aa260c0f389ff06f2071441e81c0844b01040b58a55054614244c181e716620de40e0883b22ee089459c86c50dee4a82112d6a9165907e637b911482d71a1c92240dd8d7a0052020c6f703f21a1c92280dd044a0d941bf83b512761b64421846706b21a1c920936305461aec35e86ad021a047402082e30d3a05aa112c68706b907e634386ad0d760a8c06e8be90dee07e40459125044a4ab491f895d2d3242c4204832f1c5108961b2837f01620b8c34e86d7124a26e206ec6f7047607e434382a326c6089409881c501ba0e7c0e840dd8cee3e2c06e90468557043492042a38d7a1a1c9228a7305460aac9c1884308ce498c35d86bd166a2f8c1568ac1264202c43c38be0855b537c5f042ab8d7a26ca151c6bd04650a7617887a4852f005c145827e8527166400a80ac851b15142a8858114920754075410d84ca4ba2021c10d0085082e4a2820b137e0fbc096428b832e4cb4202419983323f620c8c5670635006600c819082d300640b442878032208a01bc019006d09e600c82b480bf006402f401d80320072021c019008509d600c889e81b7006406d413d803204f20c0c019030109c600c895e83c300640f0426b803238c2096c0190259099e00c8ae884c7006445b42618032223a129c019076d092e00c9646849300645a2424580322cea11dc019139508e600c8a80846b00645e5423380322f92112c0191471087600c8b80842f00644c2421380322692108c0190ab507fe00c89ce83f7006459741e780322d1a0e8c01915a5073600c8c06836b00641c8415b803215820a7c0190ab9044e089811d16ea065c0ad814f0946027401286bd00fa16a437d415b823a065c9d4815b177e03520adc019248604f416c83a88227044c883414f823a065c9d48b75265a1ce40ad80f30de238fc01380ff23ba053a0adc11d032e4ea45ba932d0e72154c1df92bb004e0424068835d177e03fc2518315029f0d14028864282273f640ce903e8203006441c40eb803215742af85130549031e38080c18c8611dc55e408f836a2602035c51b0a32022201fc6d510764524b1a93511669000e2108ff28003006400181d10b2216342b480010ad6158c2c080171ca641547d48419007e3d3427a904f08d228640358a1e807f006400185910002163482a84191f52074426985810202143a001c01903a2163400084d30b02000c1b28187029e3fb40708419007d000e00c856b0002005c0e8858d0ad2158c2c0800309ea4cb406084390bfe1b740638e411d6611a4250849d1432287c510808f22b1031e00c81831c2e11a450c8a1f124e1f5a001c01909a600042c681d101d616044c980c70006056c7f640c7802e3ce47168f81039a0ecc3a98f6f1f121ca42a440038832264c07580170b02079c7208fd7018e0ecc1d7800302263f1a0f3c0eb0b02056e5778a368183005c26984f5265a10e4206815b03063c7c0608e1682b710347f68e410183056c28580c10fd1074600c8001002e00642c880010ad610140e9932d03a1074e72984051c824cb453341d19cca36f2035c4690fae01ac51041c1a70229520d8cfef1e4206246fe41ad848a4f220d5c53906c101b6094826704c601b20d3c2cb25c5068e1348239248102d605a81c0832705ec8a6883b2416198c332934d0a5d02ee05d8f431c9606ac816417f800e071481f416f805a009c036416b924a28aa0b2c5c902ca1c0c51c416582ca1a6451a416582ca1c0451d89ff02d64c845cd964082d71c040bf89450c3a28ec31d8a79016105964a287011476282c1b8966513fd05761b881ac82b33dc415d8f6e82ab158c10841518dae1b6433186650bd614cc1aa41419c9e164413f4137847e059206fce51087d02fe0d1819d1c6d02ee712819f02a902ce1458245194102b600c87048143040c05040a789460f3a050c395290d022e00c855d02ae156a00dd1c1204d006637f8019139a022c361801b0032)))) (q (q (ReplayFast.packedGroup 6 0x524c7da400b80ae065c00580590026025c0e4811903221d5424f873521e2238c8414065809207cc0d780a3019a141c02a8057032e034c96780dd00c2035c154800b00b2016c017810b080e171c010801315260464ac6818f04de127c17f9483210501860f9824102c6590c017810b080e171c010834680ab01240f980a301a6032c066819700ae134c278813b09f203dc06e805518320fe4010806480ab015c0cb81f301a601240d780a3019604ec07b80dd0a0e035c162805500c201ea06ecca901ba34fa03dc2bf077d015602a90f880c307cc09d80f709a6065c005805700b2016c095806107f601ec032c01300c904ae1548087043208f4945829b1a2e2a4c08c958d093e3704139908281ef478c10c921c81af01240f981af01460afc02590d9063a035a06ec49f1ed5035e1a2801b0c85034e0f981af01a6012c82880490262028c8e382bf16e1034e0f981af0096414402480a3057e032c069824316e1034e60a8b708147034c9f181f3035e012485f83dd1152035c2e180a30026345c4f1952d22da521c260815305a62bb449588e106fa244a051d3e301a601241ee88a9217e065c004805700b207243aa884901ba368c7f08fb50146054c1398269232a3f2206ec05700b207243aa88490ea61d2c005800902fa0d240a98def20fa037468980f681af012c7f5911f1bee06140b4834902a5034e02480d701e604ac06940d783e601240d7804b20a2411c9f18db5204e1b4c85f88a9200a054c1399183112222741d08a54809307cc0a8801f0092405c0a881f302d6035c69080d482d701240a893e31b92012c856805700b2065c7de90a9030a066c0e483490eaa21240a988a923c61554855406580ae01740324151809207cc02b816b032e06bc7de9017033e054417c81a082a301240cf81f302d642a40d790171f7a004c0a8816883430294a438ee2833f05acaf98049003242c20b5c1f302d6012480b90a9275237247de81850675066e0c2816882d705acacd41918016015c5708eb52b1a3eaa0c7c00b00ae40d477f838721ee43c424f949882d7009c97a416980ae01640ce83d123a905769f88df6803f007c07892f5004e033a0acc94510ea0e8c43141539146054c462839b11a9054e45183a107262392034c05700b201746da902724f201a48024151869202f2098c13b0375047e30a965e812b2e2458c8094820f1fe4423892e8123024444681ab113103ee00980bc81cf47dc0a840e1949202f605e89b281bb061c13b872080ab44ec20c905b067a03a47928153002e3fcc02a804b009244dc85880db03923dac0528755054e126c3e082f903662124845957d222e520c22282952b4e37fa06dcff3033a449202ac23720b63c947f980552249026e014809b0506080205ec0bb017a2732063c63325c2063c01940bd847603ec3588777109a492c97589c2817701e44d14053a306014a05cc5810159027e11a80798e021a82029c0530c86003403c40538e0200344a982390c3a290c541805301b61e0c52f4053801a2a0c2c0805314de254c521809f00262924146837f0632295453f89a12475027e006805314de254c11c816503c620045358471249e2992029c00d04721874a15883b2292014c0b280790c861c04541935114a901e623b8a6a80a7003411c861d12a6290c009916d14be102c52a400d813e003416a895c801b014c04f8079001a0ee400c90cd023e2732029c09f00f202ec1b2809f00f218841bf89cd12ba260c11d81df016218ec767400d8172059404f807904de02b42c081d5017a504c46083bf1eca462c4ae823b1372031c428884f109a47cc37e924b22d202c44e6825510e221b44c1862103be0e843fd82b7103a572c070820d1392106c18c803f001a07bc02940c7a58a273205ec09f00f202ee4e689830476452c4c840b980f2006403c80b9032e027c05e836501ce041c1dc80bb01e624840b440bb84de0d940cb81590162031ca0980dd275a02ec17d813082b309bc7b28365032e0f642024131a0023d5c0cf8e58820f01e405c90cc81cf02f41b280790172065c04f8621077a0eec85a80ad0b32075c4e6823b10da21c40b488fb219624840ef83750ffe380c3fd40dd86ca4cb456c80b106ea08ea05ec079017229b40cb90bd077a463c81c8e7903363f4a05cc1971736039c56a409f80f202e40b2810701ce0b5406e80790172059408380e705aa027c09880f704aa0b541bc81e7017a08d2098c0790172059408380e7039a0de400c9104820f02e40b2807915aa07441688aa2817301e405c82d5026102e603c8107017204c656a81d115462b34359883b2292589455e4107802601e41bf8c0901bb02b42108a6c817309bc03c80b9015a108406e8c092209037600982ed28265b1c8628b2916963d9411689b68173004c137916d01b5027e03c809f030202b204fc079013e0004056409f82ca037403c803f020e027c0e68b4906f20e7c09880ad1efe10842c8828f1279027e03c8165007e041c12a80dd04de36b45cd88510ee247cc15b809f077a3d940a280b9015a1084202409f85aa00fc0b280ad084216440fe809f04f60de41b981e7016204c404e815881bb01e400281810002059401f83b3020e0b5406e410795aa110c0e840dd857600042c880dd2a76559207bd0cf0766441a063c37506ce087203cc0f70692) (q (ReplayFast.packedGroup 6 0x12c0a5899112a6095c0b3823b00be268c5db89c28097012c921895c80970aa40228049801a254a022c037015a01ac00c82d912ba0b7416d8045017a264415c823b091218749a780b10246052a022c037015a01ac00c82d90772504c20b8045248a4b9c8c5802b091a19fc34391fb00ea52543f8850101b2261c4be897f162a25da022c1ed008900de1dc8036808b58ec1de8044806f006401b4045a30645149f48265036e3d940a14037806e02f4b1d80730096011405e94130286462c06c8048809700dc05e804315b202c4a0982d9275a023a022c037017a010c022404992f625f410b897f0e22261a022c083017a2b640589413040a023a021d63b2c7a049ca9f92e71ec900de05c8643007a15ac1de8344805f00bc058929b011d00ce1dc808e805f0ee419183250d1a50dc12e952d077a205c01781b702c900be00b91611522190a013c211050e094c0d280bc804302dc05e4009a2a64c1c1da802102c254b40ec81b901e20024892844b1d2a3fcc0d4894480430ed48a98009015a13847228df911521af42494009850e08441ac80bd04a619f43458685040e056c21d816f00620ef400480f5004226fc09683bb0121008616586388013094c349867d0d161a14103816d064e0a1c144821102b610ec0048359052605bc018930722a60ef401780210c66009a017c0bd08ae069c09483ff006604f48ce8763005d00ce458829f217e00bc0f08271047e49d2017c2a1008e0cd44fc4027887600c48a983e908b900860b68359004d00261ac868b0d0a19f4144843b0d260ef407893a9001205b4010832706f6009e09e802680130d6434593a901e21a1433e8289260e05b417383f10d2618cc2288f2f0012033c0148203065204f40da8027808e082a004c69305520d6405e80f103b2052498383bd02da0fc4acd802910c200246eb81b1040603b411b841906524ac40da8a0480431a2c03681e48037094c0cb821109320a1c0a38b74801f4cb41b2800f003610845ba8027004200dc8b68042804f2dd41b280f31c7e010c16c918e80434ea4338837b04ea07dc31982ae8037003c1b293a90395003e1f88597002d002e39c80bc801301240058d3700920b141548045001604cc9d481f30012016c025932d039e003c88f8d3321de433c6f78f1109e213e41ab8033220e41f41488096801f002c0f9932d00920b1409993a9001e4bd409f808300fa034468b806311520562007c00b03e64cb402482c305520114007850702664ea4004802f005a009c084810b01a2566c920807f1a2e08841a288a90d7e228400d8583070e466c6da80690e6600840ed4045801e141c024800b02664ea40f9805902c64aeca2c932d1a6e00bc016802702120b0ca44959b248222a435f91b1068a1c9c02284251141011669990cf1bde3f848238051025e0e141d5907c8067015c02c805d04e6133a007c00f0092002c09993a903e6002402d804b265a34dc1548033063a43746fe8045211209cc0d8877e808b07cc025805b0012012400593a90266003c69b82a900660c749968f2121ba37f41ab91151aa60b1411e9483013609bcacd842b0efd00ce99690d91e3637dc7f581890efe09bc13994832109003e024800b02664ea40f9804b09464cb469b82a9001e352418a9134801f128c17c81f30012015c02d831d21ba3c846fe8357222a00cc00782f1061e0c2497a8069211209cc3834033a6da3fbc82b8e6f0149003e2748d530461002e02481f300ae012c0cb81af0146034c005800f05f2128c019948700aa0c7427884f91aa60414053804480ab028c0f9804b00ae065c0698049035e002c00782f90066128c6a4913501420c44022c30d00f500ce019831d1fd6029478d40339fde0294790400f8016035c02481f30146034c154819700ae016402d801303922a4c1379483001e00cc18e8fef21123c840528301054e44541d790f68067012c7f5911f1e3642140b482a71a8a0ebc879400f8026002c02481f301a6012c081800f1a923fac88f913502d21f14136834901f9003e0f987d30936057c02480a30552065c02c80d301ae016c0098a9304de520c02b81c90eaa1efc00580cb001e017418e80f7211244ac13983d5074e37f2005c1f30146034c02b805d0016521c26995f3006602e417440338092028c066850703e6002c08194870066035c06982a9032e015c02c805d00b60be402280551b6e2a4c7da818720ed015602281f30016521c02480a3019a141c0818033057e09bc9f88a04808b07cc005948705f2011427c84f10092028c0668507020600cc06b82a900ae016402e80a719c636dc139838927e230aa022c0490146033428381f30016040ca43803301ae0aa402b805900ba012c8428db704e609bc0ae4033a32e077435f83fd0089002e02481f3035e028c066804b001631ac78d8055094601948cb81dd0b8e089c1fe803300c20f2c148807a80cb0be406b80a30552015c02c805d1db636dc13793f11b4901560058f111d6a035c05180d30552065c02c805b00262a4c0b4826f06920d340da8f0a8017035c05180d30552065c02b805900b6012c0058feb223e02940c1816905f22a4c1a48d4504de06d2005c04903e606bc05182bf01a60334162819700ae015496791c701ba01840328143010a020c8d383ff0b8e0f2c03d800b05f20a440528ff71fce) (ReplayFast.packedGroup 6 0x9c0188314804b00240b2811d004a009c017881a804b00b401284890012009c996801b02ca0994920811d006e19fc27484cd23f60d4c0a78451071d00b60048027265a006c0b2802d02e2022a016c00902ca0af4019894922490096004801b02ca084406d905a8013009c02c8027006200240b080c3260e454c001802503720ef49968165028a04fc016810928ce0884163813712ba0264663402589460092018c6cf0036466c4a08ca8804f010c00583bd260e00c40138003009a006c0b283bb01be03c41f88c9d064e0c8c8fd80e5029e0f840638208804f009c01881650016037c07883f1193a04443ef938b0345009e01980432486059408980df004e2482021c3b5001500c600d816500120844185401b806222640048165003614fa018c0310016010c0188165039e0472021c35900a6000a018c04b088200c43668165260e0ef400491532b360d64446800303560a140df804f08da2a54a3384f9265a010c0168221023e026493a8def1e222af44d181890169013e220959b26da037c0b2404b8882013c0258165059e1cbc064404b8c2a012c029ca950159013e36683590156000a021d32d0c2a051c09f91dd04960214021804b8006083c08d918304d5010e21d84a3287209e201bcb530555009e078816500fa05142be80de803b5adc97a401387120e04001400b96ea06ec0b240078e020012001c00b02ca009c00180370006002c9d48013003a0aec0138165102652546de81651cca074a001c0270026002c0b280030096345a001c0130006001401380130016059415d82968007009c00581650006010ca4a8199012a004c9d480070395010e01380030026002c0b2893d084205fc32140078842001a013c02700060ed47ec80130016059488380470352525473e93a9137d009e2c8801d800e004a001c043004e075c1de813d06ca1644001801d0436013a00ec671009d000e009800b000605940ba8177003a0ddc572404f884214fa021c04306ca004c02781cb05760404130404f80860d94009800b02ca4ea401382bb051624f2013c02704c1010e0058165006e002c0b28043009752545ba40439a2e004a01cc11d02c900de9d4811c80570ed47d540278202004a010c0af2869004e4c880b100160594009823b004e008432140278072004e11d80b11322002c0b2836b263a20ec8bb918d004e004c32140278e02264405882e50016059413180ff04761a7430e931d259a20ec51781df2c4d0086196802b01622644005816510ca2574b0280bc80270d6c23b899e8017004c05880bd1322002c1b281b5004e00842b7856b0c8600ac11d89910d3a18743ec85b71a8219ac08b898a805711dc4d34021802602f40058021016206d44c88027008202b2013c3650096096413e823b0c3a4c743b6884312f22cf44bf400b806e009c009802b0016190c05e8021008300f41a24037804e004c05e856b0c8600ac005c041006e004c010800a806f004c11d80370026268c02180131399010e0588013132235042378013017a513c4bb40378026264401b80b08083004c4c880b1017a15cc2b78037806e269c10a8212806f00844c882e5032e01040ff83bf067a02a410b83970d6600dc19c83372ca640e485e814d04562a4a020c197008226f4219869d05ca16041df833d020e4c743c6883b060a45dc298926f0086053c81e90c501d23daa021c30303d60b944e3859d00ee25744a986332ce9010656e8d4112fd00e60aa80bc806700e43808033018100e692191870e024c84003804f128a10f41da803904fa00bc53d842f249e19ba01cd1870e024c84003838101164d8c33f80410766194444a94830162013c4a283af087a0ed436785770072088c40b403984b6205c7758bd9004a06749db898c8067014c1d983b9007245b41de87010552460c1ae914500663d9417a860b000e04fc4a286cf228a204c301824e807300ac009803900862b62029c2a900a6015402b821f032e0aa41da861101e2248202bc055032e01641548057017d01661da80e280af0aac06a867f00fa009202ac165009f45b4380864300260f8a01bc397006d0136247829c809757cc01a838907850116219837102f2039c9e5403980820a6201bc78f0f22458c42784650be251a201ac0b70ae6002a017d66126c5009e0098262801722a4380802f037606f400595f3078a1af409d827d27c617ec0138489006a0dec04485150b5e190c09a80eb008900d6013802f00160f142fd81bd2be64f8c13e8035077e03cc01582df0e72004c0e58039009e03aa01ac701005e06f400595f3004e1b2c13e83c50bf618249f186bd006e08bc1868739006900de3808013006b022c01a4027805e06eca96802f00160f1430485fb037a57cc9f187010e72009c01ac45f00a9002e01781bd006600dc00593e31cfe1a1c07781bb115203ec193832b02c60ee47409301006a4b8a01bc939005d00ce02092b4805f044c0b2402b806e1c040258be90116012ca09963b00ae01c420b802b006e010402c83c707c2091c02180b1005e013491f81ad006500be380807d2a220ee40174059ad5a04e202bc055006d012e025814a80ab1c04337404b806e02f42b983b92be6593c1e287010096015401780b327cd015601b80bd0ae6012c3808026809702f42b9883302ae17649884045877a336a01bc037008a))) (q (ReplayFast.packedGroup 5 0x59400a8bfd000a0274927864308ee03e453d9307249e00cc00184a30ae2059436686f7077604141038e2b05de0c8c9b5825104050066006864308ee008c004401183aa0022007c0c50695003605d800f017a0044006400f801e02b42b580b70081003e006800f132200468c193210091003e056803d001a055400c81650476273431d839d0022003c4ae84a3005a254c0a5848909963b64090801305b2031a007c00d139a0e742c2885123e608ec31d8011015a00f40aa80190c3a1e0c12c8365005a254c4d1814b264601ba006c0030066273411d80b1001a4c7441d914904bd003611d80b106ea000c8c189528017003c005809f006600242b48643090e5b540b2800d02f6064c010836506e2052c4ae863302e5003e00587010aee0022006c17b00360082005c033001e2f04005847701c1002e00795f3001a002c53b400f801e57cc0068079001629aa007c09f006600fc30e800f0179006e1b88aae801f003ca308045038d003e5ab8bc70d3207d2005c01300690026005800f265a002400d801d275200aa00ec009001600940b2801d035259aa00ec0090016165c74a401b80121c04007802500160594210912503523a5400e8164801f0594007801f008d003e005816501be03c400d93a9004e141c01283651c7e00bc0c6800e805f000c1b28991017a0d3427e938b077a0eec19296cd181900ae2cb8e4e801f062c0078d7e804f002c00481650b32389c99680270012002c2cc802502ca06c49d48e930352448a013c0090016166401281650e02448c0d48e93003b007407f40258016059401280df004e06540048701084200ac07f91248057037c2108016804f059401280df27520024380800b03ae070c7f0802b1c7e10840a080fe804b002c012805900050096005801b265a45b4251802700121c041de816526da4bd408482270d7e00941d68329232e0b1c04c8fe0804f002c00e8003003e00961dd808c803f0ed4005401d803e099400e401b80361b3c36686cb02ca34cc654810f0075006e36789910d9a1b2c0b28d3319520e7401d400b82ca154c01c816500164cb4013800880174ea400d800b0012000c012800302aa128c15292ff04fe1c0408a402d847607a44d6400b80360024005834509d200da013c4210615006e00d8003021a4da4005401b8016006c9d4827f017a4c8440d40258036128c0b283150615006e21080098012059408e801b0012009a00dc025006200bc01680090036190c66d80bd0c86000c108822f22c20142017c6850d0e009400184a30036059401780bd050203fc0459124805f00240b2811d004f4ea4013932d1a2d00b601280030946) (q (ReplayFast.packedGroup 3 0x592003c005000606040de4005800a000a000c003000200162c880108003001c0058003084224f413f8009000200140b28013233a093440940058006108413f80051279001e0018421127a001c13f400b8006075c001842100160bcc1d9800e801701f403f80810006108407a9235127a001c0b28009000205144094007800606040034003815a000c0054007837a001600993f080072ff49f586430032000c003800c800711dc00184990916006429a857117fa10ec0b2801501f2001453d800d265a24f2002c165024a0ef4715959b26d64ea422f802901262dec231845b010e109c03340038066000c00680190ae2) (ReplayFast.packedGroup 0 0x340018421002e0014000800707e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37893 : (runProg 6 (evenMask 217) (s37893,get4 s37893 0) p37893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h40 h46 h47 h56 h60 h64 h77 h78 h91 h95 h96 h103 h114 h124 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7402 u95 95),(R u1 Z4 1)⟩,⟨Z911,(R Z4964 u91 91),Z911,Z911⟩,⟨(R Z1814 u103 103),(R (R (R Z5861 u60 60) u114 114) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2740 117),(R Z6879 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4092,(R Z7542 u46 46),(R u68 Z170 68)⟩,⟨Z1105,(R (R Z5190 u60 60) u124 124),Z1105,Z1105⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨(R u121 Z2935 121),(R Z7004 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4542 u60 60) u103 103) u124 124),(R Z7734 u95 95),(R u1 Z398 1)⟩,⟨Z1305,(R Z5397 u114 114),Z1305,Z1305⟩,⟨Z2239,(R Z6458 u95 95),Z2239,Z2239⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7126,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z625,(R (R Z4806 u78 78) u91 91),Z625,Z625⟩,⟨(R u96 Z1528 96),(R (R Z5584 u60 60) u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2454,Z6746,Z2454,Z2454⟩,⟨Z3547,(R Z7253 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3827,Z7426,(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R Z5011 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1853 68),Z6002,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6904,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z248,(R Z4194 u91 91),(R Z7588 u95 95),Z248⟩,⟨Z1125,(R (R Z5216 u91 91) u114 114),Z1125,Z1125⟩,⟨Z2152,(R Z6274 u77 77),Z2152,Z2152⟩,⟨(R u57 Z2955 57),Z7051,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z476,(R (R Z4664 u60 60) u124 124),(R (R Z7787 u46 46) u95 95),Z476⟩,⟨Z1334,(R Z5430 u91 91),Z1334,Z1334⟩,⟨(R Z2291 u124 124),Z6542,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3373,(R Z7164 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z711,(R (R Z4854 u78 78) u103 103),Z711,Z711⟩,⟨Z1571,(R (R Z5699 u60 60) u124 124),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6775 u46 46) u77 77),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,(R Z7296 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,Z7451,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z5059,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),(R Z6066 u95 95),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R (R Z6928 u46 46) u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z303,(R (R Z4304 u60 60) u124 124),Z7645,Z303⟩,⟨Z1165,(R (R Z5282 u60 60) u124 124),Z1165,Z1165⟩,⟨Z2180,Z6322,Z2180,Z2180⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7072,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z541,(R Z4744 u78 78),Z541,Z541⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R (R Z5496 u60 60) u91 91) u114 114) u124 124),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2346 u77 77),Z6622,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3424,Z7190,Z3424,Z3424⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R Z4887 u78 78),(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,⟨(R u1 Z1663 1),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,(R Z6803 u47 47),Z2648,Z2648⟩,⟨Z3635,(R Z7333 u77 77),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3990 u78 78) u91 91),Z7501,(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z5113,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨(R u57 Z2916 57),Z6961,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z4399 u114 114),(R Z7683 u46 46),(R u40 (R u4 Z341 4) 40)⟩,⟨Z1235,(R Z5326 u91 91),Z1235,Z1235⟩,⟨Z2220,(R Z6390 u47 47),Z2220,Z2220⟩,⟨(R u128 Z3198 128),(R Z7098 u95 95),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4783 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1498 u77 77),Z5550,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2400 u78 78),Z6718,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3493,Z7222,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z845 65),Z4921,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R (R (R Z5804 u60 60) u114 114) u124 124),Z1743,Z1743⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6836 u47 47),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3719,(R (R (R Z7367 u47 47) u77 77) u95 95),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3778,Z7411,(R u1 Z8 1)⟩,⟨(R Z916 u114 114),Z4972,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z6887,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4116,(R Z7558 u47 47),(R u68 Z174 68)⟩,⟨Z1113,Z5194,Z1113,Z1113⟩,⟨(R u121 Z2112 121),Z6226,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2939 121),(R Z7012 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4578 u60 60) u124 124),(R Z7739 u95 95),(R u65 Z427 65)⟩,⟨Z1315,(R (R Z5409 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2243,(R Z6480 u46 46),Z2243,Z2243⟩,⟨Z3325,(R Z7133 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z657,(R Z4814 u78 78),Z657,Z657⟩,⟨(R u96 Z1537 96),(R Z5655 u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2483 128),Z6754,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3566,(R (R Z7261 u46 46) u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7432,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z5029,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),(R Z6018 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z6908 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z257,Z4199,(R (R Z7602 u47 47) u95 95),Z257⟩,⟨Z1129,Z5228,Z1129,Z1129⟩,⟨Z2164,(R (R Z6284 u47 47) u77 77),Z2164,Z2164⟩,⟨(R u121 Z2982 121),(R Z7056 u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z490,(R (R (R Z4684 u60 60) u114 114) u124 124),Z7801,Z490⟩,⟨Z1338,(R (R Z5456 u91 91) u103 103),Z1338,Z1338⟩,⟨Z2295,Z6562,Z2295,Z2295⟩,⟨Z3382,(R Z7170 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z719,(R (R Z4862 u78 78) u114 114),Z719,Z719⟩,⟨(R Z1577 u32 32),(R Z5709 u103 103),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2581,Z6781,Z2581,Z2581⟩,⟨Z3596,(R (R Z7303 u46 46) u77 77),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3880,(R Z7459 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5077 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),(R Z6086 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z310,(R (R Z4326 u91 91) u103 103),Z7650,Z310⟩,⟨(R Z1177 u95 95),(R (R Z5295 u60 60) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2184,(R Z6338 u47 47),Z2184,Z2184⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,(R Z4750 u78 78),Z546,Z546⟩,⟨Z1447,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1447,Z1447⟩,⟨Z2377,(R Z6644 u47 47),Z2377,Z2377⟩,⟨Z3430,Z7195,Z3430,Z3430⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4895 u60 60) u78 78) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1698 65),(R (R (R Z5744 u60 60) u103 103) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z6815 u47 47),Z2660,Z2660⟩,⟨Z3642,(R (R Z7340 u47 47) u77 77),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4010 u78 78),Z7510,(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R Z5140 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 Z1984 40),(R Z6158 u47 47),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u57 Z2920 57),Z6969,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4472 u103 103),(R Z7694 u47 47),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R (R Z5337 u60 60) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2224,Z6406,Z2224,Z2224⟩,⟨Z3211,Z7108,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),(R Z4789 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1506,Z5559,Z1506,Z1506⟩,⟨Z2433,Z6733,Z2433,Z2433⟩,⟨Z3503,Z7228,Z3503,Z3503⟩⟩,⟨⟨Z859,(R Z4937 u91 91),Z859,Z859⟩,⟨(R Z1762 u114 114),(R (R Z5820 u60 60) u124 124),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2724 53),(R Z6845 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,(R (R Z7379 u46 46) u77 77),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,Z7416,(R u1 Z12 1)⟩,⟨Z938,(R Z4991 u103 103),Z938,Z938⟩,⟨(R u4 Z1828 4),Z5970,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z6891,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4123,Z7567,(R u1 Z186 1)⟩,⟨Z1117,Z5206,Z1117,Z1117⟩,⟨(R u121 Z2121 121),(R Z6246 u77 77),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R Z7027 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z446,(R (R Z4612 u60 60) u124 124),(R Z7751 u47 47),Z446⟩,⟨Z1320,(R (R Z5420 u91 91) u103 103),Z1320,Z1320⟩,⟨(R Z2268 u60 60),Z6494,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3337,(R (R Z7142 u47 47) u95 95),Z3337,Z3337⟩⟩,⟨⟨Z664,(R (R (R Z4823 u60 60) u78 78) u124 124),Z664,Z664⟩,⟨(R Z1551 u78 78),(R Z5661 u103 103),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u128 Z2490 128),Z6762,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3575,(R Z7283 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,Z7439,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R (R Z5039 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z6034,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2788 117),Z6915,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4242 u60 60) u124 124),(R (R Z7627 u46 46) u47 47),(R Z275 u78 78)⟩,⟨Z1146,Z5234,Z1146,Z1146⟩,⟨Z2171,Z6298,Z2171,Z2171⟩,⟨(R u57 Z3011 57),(R Z7063 u77 77),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z512,(R (R Z4699 u60 60) u124 124),(R Z7813 u46 46),Z512⟩,⟨Z1347,(R (R (R Z5470 u60 60) u91 91) u124 124),Z1347,Z1347⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6589 u47 47) u95 95),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3390,(R Z7178 u77 77),Z3390,Z3390⟩⟩,⟨⟨Z738,(R Z4867 u78 78),Z738,Z738⟩,⟨(R u96 Z1646 96),(R Z5717 u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2623,Z6788,Z2623,Z2623⟩,⟨Z3603,(R Z7310 u77 77),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3884,(R Z7471 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,(R Z5088 u91 91),Z1018,Z1018⟩,⟨Z1967,Z6110,Z1967,Z1967⟩,⟨(R u117 Z2847 117),Z6941,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z329 u103 103),(R (R (R Z4358 u60 60) u91 91) u124 124),(R Z7658 u95 95),(R Z329 u103 103)⟩,⟨(R Z1181 u95 95),Z5306,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2188,Z6350,Z2188,Z2188⟩,⟨Z3158,Z7084,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z555 4),(R Z4761 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1470,(R Z5533 u103 103),Z1470,Z1470⟩,⟨Z2385,(R Z6678 u47 47),Z2385,Z2385⟩,⟨Z3462,Z7200,Z3462,Z3462⟩⟩,⟨⟨(R u96 Z790 96),Z4905,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1726,(R (R Z5765 u60 60) u124 124),Z1726,Z1726⟩,⟨(R u56 Z2667 56),Z6821,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3651,(R (R Z7350 u47 47) u77 77),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4039 u60 60) u78 78) u124 124),(R Z7522 u95 95),(R u68 Z162 68)⟩,⟨Z1087,(R Z5159 u114 114),Z1087,Z1087⟩,⟨(R u56 (R u40 Z2033 40) 56),Z6174,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u57 Z2927 57),(R Z6978 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4490 u114 114),(R Z7709 u47 47),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R Z5365 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z6422,Z2230,Z2230⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7114 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1510,(R Z5566 u114 114),Z1510,Z1510⟩,⟨Z2443,Z6737,Z2443,Z2443⟩,⟨Z3531,(R Z7235 u47 47),Z3531,Z3531⟩⟩,⟨⟨Z882,(R (R Z4949 u60 60) u124 124),Z882,Z882⟩,⟨Z1787,(R (R Z5836 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R Z6854 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,(R Z7390 u77 77),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,Z7421,(R u1 Z17 1)⟩,⟨Z950,(R Z5004 u103 103),Z950,Z950⟩,⟨(R u40 (R u4 Z1836 4) 40),Z5986,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨Z2753,(R Z6898 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4178 u60 60) u124 124),Z7576,(R u65 Z213 65)⟩,⟨Z1121,(R (R Z5211 u91 91) u103 103),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R (R Z6257 u77 77) u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),Z7038,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z462,(R Z4652 u114 114),(R Z7764 u46 46),Z462⟩,⟨Z1328,(R Z5424 u91 91),Z1328,Z1328⟩,⟨Z2279,Z6514,Z2279,Z2279⟩,⟨Z3353,(R Z7154 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z706,(R Z4847 u78 78),Z706,Z706⟩,⟨Z1567,(R (R Z5684 u60 60) u124 124),Z1567,Z1567⟩,⟨(R u128 Z2499 128),(R Z6768 u77 77),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3585,(R Z7290 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R Z7444 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5054 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z6050,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6921 u77 77),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z281,Z4274,(R Z7640 u47 47),Z281⟩,⟨Z1154,(R Z5261 u103 103),Z1154,Z1154⟩,⟨Z2176,Z6310,Z2176,Z2176⟩,⟨(R u57 Z3015 57),Z7068,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z519,(R Z4734 u78 78),(R Z7828 u46 46),Z519⟩,⟨Z1364,(R (R (R Z5485 u60 60) u91 91) u124 124),Z1364,Z1364⟩,⟨Z2326,Z6610,Z2326,Z2326⟩,⟨Z3417,(R (R Z7184 u46 46) u77 77),Z3417,Z3417⟩⟩,⟨⟨(R Z753 u77 77),(R (R (R Z4880 u60 60) u78 78) u124 124),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5722 u60 60) u103 103) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2639,Z6794,Z2639,Z2639⟩,⟨Z3613,(R (R Z7323 u77 77) u95 95),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3978 u78 78),Z7481,(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z5104 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1971 u104 104),Z6124,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 (R u40 Z2875 40) 56),(R Z6950 u95 95),(R u56 (R u40 Z2875 40) 56),(R u56 (R u40 Z2875 40) 56)⟩⟩,⟨⟨Z334,(R Z4380 u103 103),(R Z7670 u47 47),Z334⟩,⟨(R u96 Z1210 96),(R Z5313 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2212 u47 47),Z6370,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7091 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4769 u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1478,(R Z5540 u103 103),Z1478,Z1478⟩,⟨(R Z2396 u78 78),(R Z6694 u46 46),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3472,(R Z7212 u47 47),Z3472,Z3472⟩⟩,⟨⟨(R Z806 u78 78),Z4911,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1736,(R (R Z5786 u60 60) u124 124),Z1736,Z1736⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z6827,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,⟨Z3691,(R (R Z7359 u47 47) u77 77),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4076,Z7529,(R u68 Z166 68)⟩,⟨Z1098,(R (R Z5175 u60 60) u124 124),Z1098,Z1098⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6194,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u121 Z2931 121),(R Z6992 u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4528 u103 103),(R (R Z7727 u46 46) u47 47),(R u68 Z377 68)⟩,⟨Z1288,(R (R Z5379 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2235,Z6442,Z2235,Z2235⟩,⟨(R u128 Z3245 128),(R Z7119 u95 95),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z609,(R (R (R Z4802 u78 78) u91 91) u103 103),Z609,Z609⟩,⟨Z1520,(R (R (R Z5574 u60 60) u114 114) u124 124),Z1520,Z1520⟩,⟨Z2450,Z6741,Z2450,Z2450⟩,⟨Z3539,(R Z7244 u46 46),Z3539,Z3539⟩⟩,⟨⟨Z890,(R Z4957 u91 91),Z890,Z890⟩,⟨Z1793,(R (R Z5850 u60 60) u124 124),Z1793,Z1793⟩,⟨(R u53 Z2736 53),Z6867,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3741,Z7398,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7407 u46 46),(R u1 Z5 1)⟩,⟨(R Z913 u114 114),Z4967,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1815,(R (R Z5866 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2741 117),(R Z6881 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4095,(R Z7543 u47 47),(R u68 Z171 68)⟩,⟨Z1107,(R (R Z5191 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u57 Z2086 57),(R Z6218 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),(R (R Z7005 u46 46) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4543 u60 60) u103 103) u124 124),(R Z7736 u95 95),(R u65 Z415 65)⟩,⟨Z1310,(R (R Z5400 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2240,Z6462,Z2240,Z2240⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7128 u95 95),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z653,(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),Z653,Z653⟩,⟨(R u96 Z1530 96),(R (R Z5585 u60 60) u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u40 Z2472 40),Z6749,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3548,(R Z7254 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,Z7429,(R u65 Z25 65)⟩,⟨(R Z968 u91 91),(R (R Z5018 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1854 68),Z6010,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z6905,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z249,(R Z4195 u91 91),(R Z7593 u46 46),Z249⟩,⟨Z1126,(R (R (R Z5219 u60 60) u91 91) u124 124),Z1126,Z1126⟩,⟨(R Z2159 u46 46),(R (R Z6278 u46 46) u77 77),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7053 u77 77),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z482,(R (R (R Z4681 u60 60) u114 114) u124 124),(R (R Z7788 u47 47) u95 95),Z482⟩,⟨Z1335,(R (R Z5443 u91 91) u103 103),Z1335,Z1335⟩,⟨(R Z2292 u124 124),Z6550,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩,⟨⟨Z713,(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124),Z713,Z713⟩,⟨Z1572,(R (R Z5705 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6776 u47 47) u77 77),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,(R Z7297 u77 77),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R Z7456 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5070 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1919 u103 103),Z6070,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2818 53),(R (R Z6929 u47 47) u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z304,(R Z4314 u91 91),Z7647,Z304⟩,⟨Z1167,(R (R Z5289 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2181,Z6330,Z2181,Z2181⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7073 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4746 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5500 u60 60) u91 91) u124 124),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2347 u77 77),Z6634,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3425,Z7191,Z3425,Z3425⟩⟩,⟨⟨Z758,(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5731 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6804,Z2649,Z2649⟩,⟨Z3637,(R (R Z7334 u77 77) u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3991 u78 78) u91 91),Z7502,(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),Z5114,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1976 u104 104),Z6142,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2917 57),Z6964,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4410 u60 60) u124 124),(R Z7685 u47 47),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5329 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2221,(R Z6392 u47 47),Z2221,Z2221⟩,⟨(R u128 Z3199 128),(R Z7104 u47 47),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4784 u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1499 u77 77) u95 95),Z5551,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨Z2428,Z6719,Z2428,Z2428⟩,⟨Z3495,(R Z7223 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z849 65),(R Z4922 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,(R (R Z5808 u60 60) u124 124),Z1749,Z1749⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z6839 u95 95),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,⟨Z3725,(R (R Z7368 u77 77) u95 95),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3780,Z7412,(R u1 Z9 1)⟩,⟨Z917,(R (R Z4976 u60 60) u124 124),Z917,Z917⟩,⟨(R u4 Z1822 4),Z5958,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z6888,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z175,Z4118,(R (R Z7561 u46 46) u47 47),Z175⟩,⟨Z1114,(R Z5197 u103 103),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z6234 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2940 121),(R Z7018 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4596,(R Z7744 u46 46),(R u65 Z428 65)⟩,⟨Z1316,(R (R Z5415 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2264,(R Z6482 u47 47),Z2264,Z2264⟩,⟨Z3331,(R Z7134 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z658,(R Z4818 u78 78),Z658,Z658⟩,⟨(R u96 Z1539 96),(R (R Z5657 u103 103) u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2484,(R Z6755 u95 95),Z2484,Z2484⟩,⟨Z3568,(R (R Z7262 u47 47) u95 95),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7434,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R Z5033 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1865 u104 104),(R Z6020 u47 47),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2762 53),Z6912,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z258,Z4206,(R Z7609 u47 47),Z258⟩,⟨Z1134,(R Z5229 u114 114),Z1134,Z1134⟩,⟨Z2166,(R Z6286 u77 77),Z2166,Z2166⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z7057 u77 77),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4691 u114 114),(R Z7809 u47 47),(R Z491 u78 78)⟩,⟨Z1339,(R (R (R Z5458 u91 91) u103 103) u114 114),Z1339,Z1339⟩,⟨Z2313,(R Z6570 u95 95),Z2313,Z2313⟩,⟨Z3384,(R Z7173 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z722,(R Z4863 u78 78),Z722,Z722⟩,⟨(R Z1578 u32 32),(R (R (R Z5714 u60 60) u103 103) u124 124),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2582,Z6782,Z2582,Z2582⟩,⟨Z3599,(R (R Z7304 u47 47) u77 77),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3881,(R Z7464 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5085 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1955,Z6094,Z1955,Z1955⟩,⟨(R u53 Z2822 53),Z6935,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z315,(R (R Z4328 u91 91) u103 103),(R Z7655 u95 95),Z315⟩,⟨Z1178,Z5297,Z1178,Z1178⟩,⟨Z2185,(R Z6340 u47 47),Z2185,Z2185⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7079 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4752 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1449,(R Z5521 u103 103),Z1449,Z1449⟩,⟨Z2379,Z6646,Z2379,Z2379⟩,⟨Z3441,Z7197,Z3441,Z3441⟩⟩,⟨⟨Z780,(R (R (R Z4901 u60 60) u78 78) u124 124),Z780,Z780⟩,⟨(R u65 Z1700 65),(R (R (R Z5750 u60 60) u103 103) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z6818,Z2661,Z2661⟩,⟨Z3644,(R Z7343 u77 77),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4023 u78 78),(R Z7513 u95 95),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5145 u60 60) u103 103) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1990,(R Z6160 u47 47),Z1990,Z1990⟩,⟨(R u57 Z2921 57),Z6972,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4478,Z7695,(R u40 (R u4 Z352 4) 40)⟩,⟨(R u57 Z1248 57),Z5338,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z6410,Z2225,Z2225⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7109 u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4792 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1507,(R (R Z5563 u60 60) u124 124),Z1507,Z1507⟩,⟨Z2434,Z6734,Z2434,Z2434⟩,⟨Z3505,(R Z7229 u95 95),Z3505,Z3505⟩⟩,⟨⟨Z864,(R Z4941 u103 103),Z864,Z864⟩,⟨(R Z1763 u114 114),(R (R (R Z5825 u60 60) u114 114) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2725 53),Z6846,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3730,(R (R Z7380 u47 47) u77 77),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,Z7418,(R u1 Z13 1)⟩,⟨Z940,(R (R Z4999 u60 60) u124 124),Z940,Z940⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5974,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2750 117),(R Z6892 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4126,Z7568,(R u65 Z202 65)⟩,⟨Z1118,Z5207,Z1118,Z1118⟩,⟨(R u121 Z2123 121),(R Z6248 u77 77),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7028 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z452,(R Z4627 u114 114),(R Z7759 u46 46),Z452⟩,⟨Z1322,(R Z5421 u91 91),Z1322,Z1322⟩,⟨Z2269,(R Z6498 u95 95),Z2269,Z2269⟩,⟨Z3341,(R Z7143 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z666,(R Z4824 u78 78),Z666,Z666⟩,⟨Z1564,(R (R Z5669 u60 60) u124 124),Z1564,Z1564⟩,⟨(R u128 Z2492 128),(R Z6764 u77 77),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3581,(R Z7284 u47 47),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7440 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z5041,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),(R Z6038 u77 77),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),(R Z6917 u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4251,Z7633,(R Z276 u78 78)⟩,⟨Z1151,(R Z5247 u103 103),Z1151,Z1151⟩,⟨Z2173,Z6302,Z2173,Z2173⟩,⟨(R u57 Z3012 57),(R (R Z7064 u46 46) u77 77),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z514,(R (R Z4722 u60 60) u124 124),(R Z7823 u46 46),Z514⟩,⟨Z1349,(R Z5473 u91 91),Z1349,Z1349⟩,⟨(R Z2320 u46 46),(R (R Z6592 u47 47) u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3412,(R (R Z7179 u77 77) u95 95),Z3412,Z3412⟩⟩,⟨⟨Z740,(R (R (R Z4873 u60 60) u78 78) u124 124),Z740,Z740⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5718 u103 103),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2634,(R Z6789 u46 46),Z2634,Z2634⟩,⟨Z3606,(R (R Z7316 u46 46) u77 77),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3885,Z7472,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z5091 u91 91) u103 103),Z1023,Z1023⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6942 u46 46),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4359 u60 60) u91 91) u124 124),Z7662,(R Z330 u103 103)⟩,⟨Z1182,(R (R Z5310 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2189,Z6354,Z2189,Z2189⟩,⟨(R (R Z3179 u46 46) u64 64),Z7085,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1471,(R Z5535 u103 103),Z1471,Z1471⟩,⟨Z2386,(R Z6680 u47 47),Z2386,Z2386⟩,⟨Z3469,Z7204,Z3469,Z3469⟩⟩,⟨⟨(R u96 Z792 96),(R Z4906 u91 91),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1729,(R (R Z5771 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u56 Z2673 56),Z6824,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3674,(R (R Z7353 u77 77) u95 95),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4040 u60 60) u78 78) u124 124),Z7526,(R u68 Z163 68)⟩,⟨Z1088,(R (R Z5162 u60 60) u124 124),Z1088,Z1088⟩,⟨(R u40 Z2035 40),Z6182,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u57 Z2928 57),(R Z6979 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4502 u60 60) u124 124),(R Z7715 u47 47),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5370 u60 60) u103 103) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6430,Z2232,Z2232⟩,⟨(R Z3237 u47 47),(R Z7115 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z595,(R Z4797 u78 78),Z595,Z595⟩,⟨Z1517,(R (R Z5569 u60 60) u124 124),Z1517,Z1517⟩,⟨Z2446,Z6738,Z2446,Z2446⟩,⟨Z3534,Z7236,Z3534,Z3534⟩⟩,⟨⟨Z885,Z4950,Z885,Z885⟩,⟨Z1788,(R (R (R Z5840 u60 60) u114 114) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R Z6859 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3737,(R (R (R Z7392 u46 46) u47 47) u77 77),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z7423,(R u1 Z18 1)⟩,⟨Z956,(R Z5005 u103 103),Z956,Z956⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5990,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6899,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u65 Z214 65),Z4182,Z7578,(R u65 Z214 65)⟩,⟨Z1122,(R Z5212 u91 91),Z1122,Z1122⟩,⟨Z2136,(R (R Z6258 u77 77) u95 95),Z2136,Z2136⟩,⟨(R u57 Z2952 57),Z7042,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z464,Z4655,(R Z7766 u47 47),Z464⟩,⟨Z1329,(R (R Z5425 u91 91) u114 114),Z1329,Z1329⟩,⟨Z2281,(R Z6518 u46 46),Z2281,Z2281⟩,⟨Z3355,(R Z7155 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z707,(R Z4848 u78 78),Z707,Z707⟩,⟨Z1568,(R (R Z5690 u60 60) u124 124),Z1568,Z1568⟩,⟨(R Z2502 u104 104),(R Z6769 u77 77),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3586,(R Z7293 u77 77),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,Z7448,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5055 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),Z6054,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6922 u77 77),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z290,(R (R Z4301 u60 60) u124 124),Z7641,Z290⟩,⟨Z1155,(R Z5263 u103 103),Z1155,Z1155⟩,⟨Z2177,(R Z6314 u95 95),Z2177,Z2177⟩,⟨(R u121 Z3036 121),Z7069,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z526,(R (R Z4736 u78 78) u91 91),(R (R Z7843 u46 46) u47 47),Z526⟩,⟨Z1367,(R Z5486 u91 91),Z1367,Z1367⟩,⟨Z2342,(R Z6614 u46 46),Z2342,Z2342⟩,⟨Z3418,(R (R Z7185 u47 47) u77 77),Z3418,Z3418⟩⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R Z4881 u78 78),(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5723 u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2645,Z6796,Z2645,Z2645⟩,⟨Z3620,(R (R Z7328 u46 46) u77 77),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3986 u78 78),(R (R Z7483 u46 46) u47 47),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),Z5107,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1972 u104 104),Z6126,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 (R u40 Z2878 40) 56),Z6952,(R u56 (R u40 Z2878 40) 56),(R u56 (R u40 Z2878 40) 56)⟩⟩,⟨⟨(R u4 Z335 4),Z4382,(R Z7678 u46 46),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),(R (R Z5316 u91 91) u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2215 u47 47),Z6374,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3183 u46 46),(R Z7092 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4773 u78 78) u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1495 u95 95),(R Z5545 u114 114),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2397 u78 78),(R Z6702 u47 47),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3488,Z7213,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z814 1),Z4912,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,(R (R Z5787 u60 60) u124 124),Z1738,Z1738⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6829,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3696,(R Z7360 u77 77),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4080 u103 103),(R (R Z7535 u46 46) u95 95),(R u68 Z167 68)⟩,⟨Z1100,Z5176,Z1100,Z1100⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6198 u95 95),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u121 Z2932 121),(R Z6997 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,(R (R Z4532 u103 103) u114 114),(R Z7728 u46 46),Z387⟩,⟨Z1299,(R (R Z5387 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2236,Z6450,Z2236,Z2236⟩,⟨(R Z3263 u95 95),Z7123,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z615,(R (R Z4803 u78 78) u91 91),Z615,Z615⟩,⟨(R Z1522 u32 32),(R Z5575 u114 114),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R Z2451 u103 103),Z6743,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3540,(R Z7245 u47 47),Z3540,Z3540⟩⟩,⟨⟨Z892,(R Z4958 u91 91),Z892,Z892⟩,⟨Z1799,(R (R Z5851 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u117 Z2737 117),(R Z6874 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3756,Z7399,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R Z7408 u47 47),(R u1 Z6 1)⟩,⟨(R Z914 u114 114),(R Z4968 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1816 u103 103),(R (R Z5867 u60 60) u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2742 117),(R Z6885 u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4104,(R Z7549 u47 47),(R u68 Z172 68)⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z6222 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),(R (R Z7006 u47 47) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4544 u60 60) u103 103) u124 124),(R (R Z7737 u46 46) u95 95),(R u65 Z421 65)⟩,⟨Z1311,Z5401,Z1311,Z1311⟩,⟨Z2241,Z6474,Z2241,Z2241⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7129,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z654,(R (R Z4811 u78 78) u91 91),Z654,Z654⟩,⟨Z1533,Z5586,Z1533,Z1533⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6751,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3550,Z7255,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7430 u46 46),(R u65 Z27 65)⟩,⟨(R Z969 u91 91),Z5021,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1859 68),(R Z6014 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z6906,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z250,(R Z4196 u91 91),(R Z7594 u47 47),Z250⟩,⟨Z1127,(R Z5220 u91 91),Z1127,Z1127⟩,⟨(R Z2161 u46 46),(R (R Z6280 u46 46) u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2978 121),(R Z7054 u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4682 u60 60) u114 114) u124 124),(R (R (R Z7791 u46 46) u47 47) u95 95),(R Z487 u78 78)⟩,⟨Z1336,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1336,Z1336⟩,⟨(R Z2293 u124 124),(R Z6554 u46 46),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3376,(R (R Z7167 u46 46) u47 47),Z3376,Z3376⟩⟩,⟨⟨Z716,(R (R Z4857 u78 78) u103 103),Z716,Z716⟩,⟨Z1573,(R (R Z5706 u60 60) u124 124),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6777 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,(R (R Z7298 u77 77) u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3878,(R (R Z7457 u46 46) u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z5072,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u53 Z2819 53),(R Z6930 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z306,(R Z4315 u91 91),(R Z7648 u46 46),Z306⟩,⟨Z1174,Z5291,Z1174,Z1174⟩,⟨Z2182,(R Z6334 u46 46),Z2182,Z2182⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7074,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4748 u60 60) u78 78) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1431 96),(R Z5501 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2375,(R Z6638 u46 46),Z2375,Z2375⟩,⟨Z3427,Z7192,Z3427,Z3427⟩⟩,⟨⟨Z762,(R (R Z4892 u78 78) u114 114),Z762,Z762⟩,⟨(R u65 Z1692 65),(R (R (R Z5735 u60 60) u103 103) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z6809 u95 95),Z2658,Z2658⟩,⟨Z3639,(R Z7338 u77 77),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4002 u78 78),(R Z7508 u46 46),(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),(R (R Z5135 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u40 Z1978 40),Z6150,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u57 Z2918 57),(R Z6967 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4419,(R Z7688 u95 95),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5332,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,Z6394,Z2222,Z2222⟩,⟨(R u128 Z3200 128),Z7105,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4785 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,(R (R Z5556 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2430,(R Z6722 u95 95),Z2430,Z2430⟩,⟨Z3498,(R Z7224 u47 47),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),Z4930,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R (R Z5814 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u53 Z2721 53),Z6843,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,(R (R Z7373 u46 46) u77 77),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3784,(R Z7414 u95 95),(R u1 Z10 1)⟩,⟨Z922,Z4977,Z922,Z922⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5962,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2747 117),Z6889,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4120,(R Z7562 u46 46),(R u1 Z176 1)⟩,⟨Z1115,Z5201,Z1115,Z1115⟩,⟨(R u121 Z2117 121),(R Z6238 u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2941 121),(R Z7019 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4609 u60 60) u124 124),(R Z7745 u47 47),(R Z436 u77 77)⟩,⟨Z1317,(R (R Z5416 u60 60) u124 124),Z1317,Z1317⟩,⟨(R Z2266 u60 60),Z6486,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3333,Z7135,Z3333,Z3333⟩⟩,⟨⟨Z660,(R Z4819 u78 78),Z660,Z660⟩,⟨(R u96 Z1541 96),(R Z5658 u103 103),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2486 128),(R Z6760 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3570,(R Z7263 u95 95),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R Z7435 u95 95),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z5034,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R Z6913 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z264,(R Z4212 u103 103),(R Z7615 u47 47),Z264⟩,⟨Z1135,(R (R Z5232 u60 60) u124 124),Z1135,Z1135⟩,⟨Z2167,Z6294,Z2167,Z2167⟩,⟨Z2999,(R Z7058 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4697 u60 60) u124 124),Z7810,(R Z492 u78 78)⟩,⟨Z1340,(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124),Z1340,Z1340⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6582 u95 95),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3385,(R Z7175 u77 77),Z3385,Z3385⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4865 u60 60) u78 78) u124 124),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u96 Z1644 96),(R Z5715 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2585,Z6783,Z2585,Z2585⟩,⟨Z3601,(R Z7305 u77 77),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3882,Z7466,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z5086,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z6102,Z1957,Z1957⟩,⟨(R u117 Z2843 117),Z6936,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z321,(R Z4330 u91 91),(R (R Z7656 u46 46) u95 95),Z321⟩,⟨(R Z1179 u95 95),(R (R (R Z5300 u60 60) u114 114) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2186,Z6342,Z2186,Z2186⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7080,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4753 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1450,Z5525,Z1450,Z1450⟩,⟨Z2380,(R Z6674 u46 46),Z2380,Z2380⟩,⟨Z3443,(R Z7198 u46 46),Z3443,Z3443⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4902 u60 60) u78 78) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1706,(R (R (R Z5751 u60 60) u103 103) u124 124),Z1706,Z1706⟩,⟨Z2665,Z6819,Z2665,Z2665⟩,⟨Z3645,(R (R Z7344 u77 77) u95 95),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4037 u60 60) u78 78) u124 124),(R Z7518 u46 46),(R u68 Z160 68)⟩,⟨Z1070,(R Z5146 u103 103),Z1070,Z1070⟩,⟨(R u40 Z2031 40),Z6162,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u57 Z2922 57),(R Z6973 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4480,(R (R Z7701 u46 46) u95 95),(R u40 (R u4 Z353 4) 40)⟩,⟨(R u121 Z1268 121),Z5339,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R Z6414 u95 95),Z2226,Z2226⟩,⟨(R Z3233 u64 64),Z7110,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4793 u78 78) u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1508,Z5564,Z1508,Z1508⟩,⟨Z2439,Z6735,Z2439,Z2439⟩,⟨Z3527,Z7230,Z3527,Z3527⟩⟩,⟨⟨Z869,Z4943,Z869,Z869⟩,⟨Z1765,(R (R Z5829 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2726 53),(R (R Z6852 u46 46) u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,(R (R Z7388 u46 46) u77 77),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R Z7419 u46 46),(R u1 Z14 1)⟩,⟨Z941,Z5000,Z941,Z941⟩,⟨(R u4 Z1833 4),Z5978,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z6893,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4130 u91 91),(R Z7574 u46 46),(R u65 Z207 65)⟩,⟨Z1119,(R Z5208 u91 91),Z1119,Z1119⟩,⟨(R u121 Z2125 121),(R Z6250 u77 77),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z459,(R (R Z4638 u60 60) u124 124),(R Z7760 u47 47),Z459⟩,⟨Z1325,(R Z5422 u91 91),Z1325,Z1325⟩,⟨Z2270,Z6502,Z2270,Z2270⟩,⟨Z3351,Z7145,Z3351,Z3351⟩⟩,⟨⟨Z669,(R Z4825 u78 78),Z669,Z669⟩,⟨Z1565,Z5672,Z1565,Z1565⟩,⟨Z2493,(R Z6766 u77 77),Z2493,Z2493⟩,⟨Z3582,(R (R Z7287 u46 46) u47 47),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R Z7441 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5044 u60 60) u114 114) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1888 53),Z6042,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6919 u77 77),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4254 u91 91),(R Z7634 u95 95),(R Z279 u78 78)⟩,⟨Z1152,Z5251,Z1152,Z1152⟩,⟨Z2174,Z6304,Z2174,Z2174⟩,⟨(R u57 Z3013 57),(R (R Z7065 u47 47) u77 77),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z515,(R (R Z4724 u60 60) u124 124),(R Z7824 u47 47),Z515⟩,⟨Z1358,(R (R (R Z5478 u60 60) u91 91) u124 124),Z1358,Z1358⟩,⟨Z2322,(R Z6594 u95 95),Z2322,Z2322⟩,⟨Z3413,(R Z7181 u77 77),Z3413,Z3413⟩⟩,⟨⟨Z749,(R Z4875 u78 78),Z749,Z749⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5719 u103 103) u114 114),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2635,(R Z6790 u47 47),Z2635,Z2635⟩,⟨Z3609,(R (R Z7317 u47 47) u77 77),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3886,(R Z7479 u46 46),(R u4 Z143 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5099 u60 60) u91 91) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,Z6118,Z1969,Z1969⟩,⟨(R u56 (R u40 Z2869 40) 56),(R Z6943 u47 47),(R u56 (R u40 Z2869 40) 56),(R u56 (R u40 Z2869 40) 56)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4367 u91 91),(R Z7663 u46 46),(R Z332 u103 103)⟩,⟨(R u56 Z1186 56),(R (R Z5311 u60 60) u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2198,Z6358,Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7086 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4766 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,(R (R Z5536 u103 103) u114 114),Z1472,Z1472⟩,⟨Z2388,Z6682,Z2388,Z2388⟩,⟨Z3470,Z7205,Z3470,Z3470⟩⟩,⟨⟨(R u96 Z794 96),Z4907,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1734,(R (R (R Z5776 u60 60) u114 114) u124 124),Z1734,Z1734⟩,⟨(R u56 Z2679 56),(R Z6825 u46 46),(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3675,(R Z7357 u77 77),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4047 u78 78),(R Z7527 u46 46),(R u68 Z164 68)⟩,⟨Z1090,Z5163,Z1090,Z1090⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6186,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u57 Z2929 57),Z6982,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4506,(R Z7723 u46 46),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z5371 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z6434 u46 46),Z2233,Z2233⟩,⟨(R u128 Z3242 128),Z7116,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z602,(R (R Z4799 u78 78) u91 91),Z602,Z602⟩,⟨Z1518,Z5570,Z1518,Z1518⟩,⟨(R Z2448 u103 103),(R Z6739 u95 95),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3536,Z7238,Z3536,Z3536⟩⟩,⟨⟨Z887,(R Z4952 u91 91),Z887,Z887⟩,⟨Z1789,(R Z5841 u114 114),Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z6861,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3738,(R (R Z7393 u46 46) u77 77),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7424,(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R (R (R Z5009 u60 60) u103 103) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1838 4),(R Z5994 u95 95),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6901 u77 77),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z225 u77 77),Z4187,(R Z7584 u46 46),(R Z225 u77 77)⟩,⟨Z1123,(R Z5214 u91 91),Z1123,Z1123⟩,⟨Z2140,(R Z6262 u77 77),Z2140,Z2140⟩,⟨(R u57 Z2953 57),Z7043,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z466,Z4656,(R (R Z7773 u47 47) u95 95),Z466⟩,⟨Z1330,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1330,Z1330⟩,⟨(R Z2289 u124 124),Z6526,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3357,Z7156,Z3357,Z3357⟩⟩,⟨⟨Z708,(R (R Z4849 u78 78) u103 103),Z708,Z708⟩,⟨Z1569,(R (R (R Z5695 u60 60) u114 114) u124 124),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6770 u77 77) u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3587,(R Z7294 u77 77),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R Z7449 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z5057,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z6058,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R Z6923 u77 77) u95 95),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z301,(R (R Z4302 u60 60) u124 124),(R Z7643 u95 95),Z301⟩,⟨Z1158,(R (R (R Z5265 u60 60) u103 103) u124 124),Z1158,Z1158⟩,⟨Z2178,Z6318,Z2178,Z2178⟩,⟨(R u121 Z3037 121),Z7070,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z532,(R Z4737 u78 78),(R Z7844 u46 46),Z532⟩,⟨Z1394,(R (R (R Z5491 u60 60) u91 91) u124 124),Z1394,Z1394⟩,⟨(R Z2344 u77 77),(R Z6618 u47 47),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3420,(R Z7186 u77 77),Z3420,Z3420⟩⟩,⟨⟨(R (R Z755 u77 77) u95 95),(R Z4882 u78 78),(R (R Z755 u77 77) u95 95),(R (R Z755 u77 77) u95 95)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5726 u103 103) u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2646,Z6798,Z2646,Z2646⟩,⟨Z3632,(R (R Z7329 u47 47) u77 77),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3987 u78 78),(R Z7484 u46 46),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),Z5108,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1973 u104 104),Z6130,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z6955 u46 46),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4388,(R Z7679 u47 47),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R Z5320 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,Z6382,Z2216,Z2216⟩,⟨(R u128 Z3196 128),Z7093,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1496 u77 77) u95 95),(R (R Z5548 u60 60) u124 124),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R Z2398 u78 78),(R Z6715 u77 77),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3489,Z7217,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4918 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,(R (R Z5793 u60 60) u124 124),Z1739,Z1739⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6830 u95 95),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3710,(R (R Z7365 u77 77) u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4084,(R (R Z7536 u47 47) u95 95),(R u68 Z168 68)⟩,⟨Z1101,(R (R (R Z5180 u60 60) u114 114) u124 124),Z1101,Z1101⟩,⟨(R u56 (R u40 Z2050 40) 56),Z6202,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u121 Z2933 121),(R Z6998 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4536 u103 103),(R Z7730 u47 47),(R u1 Z389 1)⟩,⟨Z1300,Z5388,Z1300,Z1300⟩,⟨Z2237,Z6454,Z2237,Z2237⟩,⟨(R u128 Z3293 128),(R Z7124 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z620,(R (R Z4804 u78 78) u91 91),Z620,Z620⟩,⟨(R Z1526 u32 32),(R Z5576 u114 114),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2452 u103 103),(R Z6744 u46 46),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3545,Z7246,Z3545,Z3545⟩⟩,⟨⟨Z895,(R Z4959 u91 91),Z895,Z895⟩,⟨Z1805,(R (R (R Z5854 u60 60) u114 114) u124 124),Z1805,Z1805⟩,⟨(R u117 Z2738 117),(R Z6875 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3758,Z7400,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,Z7409,(R u1 Z7 1)⟩,⟨(R Z915 u114 114),Z4970,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1817 u103 103),(R (R Z5872 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2743 117),Z6886,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4112 u60 60) u124 124),(R Z7557 u46 46),(R u68 Z173 68)⟩,⟨Z1110,(R Z5193 u91 91),Z1110,Z1110⟩,⟨(R u57 Z2095 57),(R Z6224 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),Z7009,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4566 u114 114),(R (R Z7738 u47 47) u95 95),(R u65 Z422 65)⟩,⟨Z1313,(R (R (R Z5405 u60 60) u114 114) u124 124),Z1313,Z1313⟩,⟨Z2242,(R Z6478 u46 46),Z2242,Z2242⟩,⟨Z3321,Z7132,Z3321,Z3321⟩⟩,⟨⟨Z655,(R (R Z4812 u78 78) u91 91),Z655,Z655⟩,⟨Z1535,(R Z5654 u103 103),Z1535,Z1535⟩,⟨Z2481,Z6752,Z2481,Z2481⟩,⟨Z3563,(R Z7260 u95 95),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7431 u47 47),(R u65 Z28 65)⟩,⟨Z970,(R (R Z5026 u60 60) u124 124),Z970,Z970⟩,⟨(R u68 Z1860 68),(R Z6016 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z6907,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z254,Z4198,(R (R Z7601 u46 46) u95 95),Z254⟩,⟨Z1128,(R Z5224 u103 103),Z1128,Z1128⟩,⟨Z2163,(R (R Z6282 u47 47) u77 77),Z2163,Z2163⟩,⟨(R u121 Z2979 121),(R Z7055 u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4683 u60 60) u114 114) u124 124),(R (R Z7794 u47 47) u95 95),(R Z488 u78 78)⟩,⟨Z1337,(R (R Z5455 u91 91) u103 103),Z1337,Z1337⟩,⟨(R Z2294 u124 124),(R Z6558 u47 47),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3378,(R Z7168 u46 46),Z3378,Z3378⟩⟩,⟨⟨Z717,(R (R Z4858 u78 78) u103 103),Z717,Z717⟩,⟨(R Z1576 u32 32),Z5707,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2576,Z6780,Z2576,Z2576⟩,⟨Z3595,(R Z7302 u77 77),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3879,(R (R Z7458 u47 47) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z5074,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u40 Z1937 40),Z6082,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u53 Z2820 53),Z6933,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z309,(R Z4322 u91 91),(R Z7649 u47 47),Z309⟩,⟨(R Z1176 u95 95),(R Z5292 u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2183,(R Z6336 u46 46),Z2183,Z2183⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7077,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4749 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5506 u60 60) u91 91) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2376,(R Z6642 u47 47),Z2376,Z2376⟩,⟨Z3428,(R Z7193 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z771,(R (R Z4893 u78 78) u114 114),Z771,Z771⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5740 u60 60) u103 103) u114 114) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z6814 u46 46),Z2659,Z2659⟩,⟨Z3641,(R (R Z7339 u46 46) u77 77),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4008 u78 78) u103 103),(R Z7509 u47 47),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),Z5136,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u40 Z1981 40),(R Z6154 u46 46),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u57 Z2919 57),(R Z6968 u47 47),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4470 u103 103),(R Z7693 u46 46),(R u40 (R u4 Z347 4) 40)⟩,⟨(R u57 Z1244 57),Z5333,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2223,Z6402,Z2223,Z2223⟩,⟨Z3209,Z7107,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4788 u78 78) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1505,Z5557,Z1505,Z1505⟩,⟨Z2431,(R Z6732 u77 77),Z2431,Z2431⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4934 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u114 114),(R (R Z5815 u60 60) u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2722 53),(R Z6844 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3727,(R (R Z7374 u47 47) u77 77),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,Z7415,(R u1 Z11 1)⟩,⟨Z935,Z4978,Z935,Z935⟩,⟨(R u4 Z1827 4),(R Z5966 u77 77),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z6890,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4122,(R Z7564 u47 47),(R u1 Z180 1)⟩,⟨Z1116,(R (R Z5205 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u121 Z2119 121),(R Z6242 u77 77),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2942 121),Z7020,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,(R (R Z4610 u60 60) u124 124),(R Z7750 u46 46),Z440⟩,⟨Z1319,Z5417,Z1319,Z1319⟩,⟨(R Z2267 u60 60),Z6487,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3335,(R (R Z7141 u46 46) u95 95),Z3335,Z3335⟩⟩,⟨⟨Z663,(R (R Z4820 u78 78) u114 114),Z663,Z663⟩,⟨Z1544,(R (R (R Z5660 u60 60) u103 103) u124 124),Z1544,Z1544⟩,⟨Z2487,(R Z6761 u47 47),Z2487,Z2487⟩,⟨Z3574,(R Z7275 u47 47),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z7436,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z5035,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),Z6030,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2787 117),(R Z6914 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z270,Z4214,(R Z7623 u46 46),Z270⟩,⟨Z1137,Z5233,Z1137,Z1137⟩,⟨Z2169,Z6296,Z2169,Z2169⟩,⟨(R u57 Z3010 57),(R (R Z7059 u77 77) u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,(R (R Z4698 u60 60) u124 124),(R (R Z7812 u46 46) u47 47),Z493⟩,⟨Z1346,(R (R Z5462 u91 91) u103 103),Z1346,Z1346⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6586 u46 46) u95 95),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3386,(R Z7176 u77 77),Z3386,Z3386⟩⟩,⟨⟨Z736,(R Z4866 u78 78),Z736,Z736⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5716 u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2613,(R Z6784 u95 95),Z2613,Z2613⟩,⟨Z3602,(R Z7309 u77 77),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3883,(R Z7470 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z5087,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,(R Z6106 u77 77),Z1959,Z1959⟩,⟨(R u117 Z2845 117),(R Z6937 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z328,(R (R Z4346 u91 91) u114 114),(R (R Z7657 u47 47) u95 95),Z328⟩,⟨(R Z1180 u95 95),(R Z5302 u114 114),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2187,Z6344,Z2187,Z2187⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7083,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4754 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,(R (R Z5529 u60 60) u124 124),Z1469,Z1469⟩,⟨Z2382,(R Z6677 u47 47),Z2382,Z2382⟩,⟨Z3446,(R Z7199 u47 47),Z3446,Z3446⟩⟩,⟨⟨(R Z784 u32 32),(R Z4903 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1712,(R (R Z5758 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2666,(R Z6820 u95 95),Z2666,Z2666⟩,⟨Z3647,(R (R Z7349 u46 46) u77 77),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4038 u60 60) u78 78) u124 124),Z7520,(R u68 Z161 68)⟩,⟨Z1076,(R (R Z5154 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u40 Z2032 40),(R Z6170 u77 77),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u57 Z2926 57),Z6977,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4482,(R (R Z7702 u47 47) u95 95),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R (R Z5360 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,Z6418,Z2228,Z2228⟩,⟨(R (R Z3234 u47 47) u64 64),Z7113,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4794 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,Z5565,Z1509,Z1509⟩,⟨Z2440,Z6736,Z2440,Z2440⟩,⟨Z3530,(R Z7234 u46 46),Z3530,Z3530⟩⟩,⟨⟨Z879,Z4947,Z879,Z879⟩,⟨Z1782,(R (R Z5835 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R (R Z6853 u47 47) u95 95),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,(R (R Z7389 u47 47) u77 77),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R Z7420 u47 47),(R u1 Z15 1)⟩,⟨Z942,(R Z5003 u103 103),Z942,Z942⟩,⟨(R u4 Z1834 4),Z5982,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z6897 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4150,(R Z7575 u47 47),(R u65 Z208 65)⟩,⟨Z1120,(R Z5210 u91 91),Z1120,Z1120⟩,⟨(R u121 Z2126 121),(R Z6254 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R Z7034 u47 47),Z2946,Z2946⟩⟩,⟨⟨Z461,(R Z4651 u114 114),(R (R Z7763 u46 46) u47 47),Z461⟩,⟨Z1326,(R Z5423 u91 91),Z1326,Z1326⟩,⟨Z2272,Z6506,Z2272,Z2272⟩,⟨Z3352,Z7150,Z3352,Z3352⟩⟩,⟨⟨Z705,(R (R (R Z4846 u60 60) u78 78) u124 124),Z705,Z705⟩,⟨Z1566,(R (R Z5677 u60 60) u124 124),Z1566,Z1566⟩,⟨(R u128 Z2496 128),(R Z6767 u77 77),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3583,(R Z7288 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,Z7442,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5048 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1891 53),Z6046,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,(R Z6920 u77 77),Z2806,Z2806⟩⟩,⟨⟨(R Z280 u78 78),Z4266,(R Z7639 u46 46),(R Z280 u78 78)⟩,⟨Z1153,(R (R Z5255 u60 60) u124 124),Z1153,Z1153⟩,⟨Z2175,Z6306,Z2175,Z2175⟩,⟨(R u57 Z3014 57),(R Z7066 u77 77),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,(R (R Z4726 u60 60) u124 124),(R (R Z7827 u46 46) u47 47),Z517⟩,⟨Z1363,(R (R Z5482 u91 91) u114 114),Z1363,Z1363⟩,⟨Z2323,Z6602,Z2323,Z2323⟩,⟨Z3415,(R Z7183 u77 77),Z3415,Z3415⟩⟩,⟨⟨(R (R Z752 u77 77) u95 95),(R Z4876 u78 78),(R (R Z752 u77 77) u95 95),(R (R Z752 u77 77) u95 95)⟩,⟨(R u96 Z1649 96),(R Z5720 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2636,Z6791,Z2636,Z2636⟩,⟨Z3610,(R Z7320 u77 77),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3975 u78 78),(R Z7480 u47 47),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z5101 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1970,Z6122,Z1970,Z1970⟩,⟨(R u56 (R u40 Z2871 40) 56),Z6944,(R u56 (R u40 Z2871 40) 56),(R u56 (R u40 Z2871 40) 56)⟩⟩,⟨⟨(R Z333 u103 103),Z4374,Z7665,(R Z333 u103 103)⟩,⟨(R Z1203 u32 32),Z5312,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2210 u47 47),Z6362,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7087,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4767 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,(R (R (R Z5539 u60 60) u103 103) u124 124),Z1473,Z1473⟩,⟨Z2391,(R (R Z6690 u46 46) u47 47),Z2391,Z2391⟩,⟨Z3471,(R Z7206 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u96 Z804 96),Z4909,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1735,(R (R Z5780 u60 60) u124 124),Z1735,Z1735⟩,⟨(R Z2690 u60 60),(R Z6826 u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3689,(R (R Z7358 u46 46) u77 77),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4061 u91 91),(R Z7528 u47 47),(R u68 Z165 68)⟩,⟨Z1093,(R (R Z5169 u60 60) u124 124),Z1093,Z1093⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6190,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u121 Z2930 121),(R Z6983 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4520 u103 103),(R Z7724 u47 47),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),(R Z5376 u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2234,(R Z6438 u47 47),Z2234,Z2234⟩,⟨(R u128 Z3243 128),Z7118,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z603,(R (R Z4801 u78 78) u91 91),Z603,Z603⟩,⟨Z1519,Z5571,Z1519,Z1519⟩,⟨(R Z2449 u103 103),Z6740,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3538,(R Z7239 u95 95),Z3538,Z3538⟩⟩,⟨⟨Z888,(R Z4956 u91 91),Z888,Z888⟩,⟨Z1790,(R (R Z5844 u60 60) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2735 53),(R Z6866 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,(R (R Z7395 u47 47) u77 77),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R Z7425 u95 95),(R u65 Z22 65)⟩,⟨Z966,(R Z5010 u103 103),Z966,Z966⟩,⟨(R u68 Z1848 68),Z5998,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6902,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z228,Z4190,Z7586,Z228⟩,⟨Z1124,(R Z5215 u91 91),Z1124,Z1124⟩,⟨Z2151,(R Z6266 u77 77),Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z7046,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z469,(R (R Z4662 u60 60) u124 124),(R (R Z7779 u47 47) u95 95),Z469⟩,⟨Z1331,(R Z5429 u91 91),Z1331,Z1331⟩,⟨Z2290,Z6538,Z2290,Z2290⟩,⟨Z3359,(R Z7163 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z710,(R (R Z4851 u78 78) u103 103),Z710,Z710⟩,⟨Z1570,(R Z5696 u114 114),Z1570,Z1570⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6774 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3589,(R Z7295 u77 77),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R Z7450 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5058 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z6062,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z6927 u77 77),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z302,(R (R Z4303 u60 60) u124 124),Z7644,Z302⟩,⟨Z1161,(R (R Z5274 u60 60) u124 124),Z1161,Z1161⟩,⟨Z2179,Z6320,Z2179,Z2179⟩,⟨(R u121 Z3039 121),Z7071,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4742 u78 78),(R (R Z7849 u46 46) u47 47),(R Z540 u91 91)⟩,⟨(R Z1415 u32 32),(R Z5493 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2345 u77 77),(R Z6620 u47 47),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3422,Z7189,Z3422,Z3422⟩⟩,⟨⟨(R Z756 u95 95),(R (R (R Z4886 u60 60) u78 78) u124 124),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5727 u103 103),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2647,(R Z6802 u46 46),Z2647,Z2647⟩,⟨Z3633,(R Z7332 u77 77),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3988 u78 78),(R Z7486 u47 47),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R (R Z5112 u60 60) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u104 104),(R Z6134 u95 95),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2914 57),Z6957,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4392,(R (R Z7682 u46 46) u47 47),(R u4 Z340 4)⟩,⟨(R Z1231 u120 120),(R (R (R Z5324 u60 60) u91 91) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2219,(R Z6386 u46 46),Z2219,Z2219⟩,⟨(R u128 Z3197 128),Z7095,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4782 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1497 u77 77) u95 95),Z5549,(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨(R Z2399 u78 78),Z6716,(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3491,Z7220,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),Z4919,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,(R (R Z5799 u60 60) u124 124),Z1740,Z1740⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6835 u46 46),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3713,(R (R (R Z7366 u46 46) u77 77) u95 95),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4088,(R Z7537 u95 95),(R u68 Z169 68)⟩,⟨Z1103,(R (R Z5184 u60 60) u124 124),Z1103,Z1103⟩,⟨(R u40 Z2052 40),Z6206,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u121 Z2934 121),Z6999,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4541 u60 60) u103 103) u124 124),(R Z7733 u95 95),(R u1 Z392 1)⟩,⟨Z1302,(R (R Z5394 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2238,Z6456,Z2238,Z2238⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7125 u47 47),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z624,(R (R Z4805 u78 78) u91 91),Z624,Z624⟩,⟨(R u96 Z1527 96),(R (R Z5578 u60 60) u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2453 u103 103),(R Z6745 u47 47),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3546,(R Z7248 u95 95),Z3546,Z3546⟩⟩,⟨⟨Z901,(R (R (R Z4963 u60 60) u91 91) u124 124),Z901,Z901⟩,⟨(R Z1813 u103 103),(R (R (R Z5860 u60 60) u114 114) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2739 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3759,Z7401,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37893 ok37893)
