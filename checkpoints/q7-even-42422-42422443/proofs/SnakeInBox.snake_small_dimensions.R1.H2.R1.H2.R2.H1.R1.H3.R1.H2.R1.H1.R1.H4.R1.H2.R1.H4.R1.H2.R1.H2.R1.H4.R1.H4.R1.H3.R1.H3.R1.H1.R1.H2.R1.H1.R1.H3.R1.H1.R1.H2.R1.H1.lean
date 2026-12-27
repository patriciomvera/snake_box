import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s31605 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 104464745218086) (lf 90117)) (node (lf 1384489) (lf 1035945570965700694) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 136347495727150) (lf 7047159881) (lf 7047159881)) (node (lf 108807751456828358694338600) (lf 16846143582) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793767374980) (lf 3473779) (lf 122059750096976) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 12080037940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 123151745499190) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 6789122473134578204686) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 1089636) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 126458065109076) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1008918473428697164) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 104463537258516) (lf 2039929) (lf 2039929))) (node (node (lf 2214813711) (lf 102263507337270) (lf 2214813711) (lf 2214813711)) (node (lf 8523341879) (lf 9297996777246626889772) (lf 8523341879) (lf 8523341879)) (node (lf 140202833862863) (lf 123152013983834) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162383) (lf 103364428267546) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3473751) (lf 108863462883376) (lf 1335431)) (node (lf 12416524453) (lf 136348368306276) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 6493974566855176880140) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 13825065014) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 8265060181606887161914) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 8191147080333092323342) (lf 2007267) (lf 2007267))) (node (node (lf 954846693886673028) (lf 17046683653) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1116994424494424216) (lf 917594) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287332377) (lf 954876376740692046) (lf 53332287332377) (lf 53332287332377)) (node (lf 1024123) (lf 84672461881366) (lf 1024123) (lf 1024123))) (node (node (lf 6375530511) (lf 139646432886789) (lf 6375530511) (lf 6375530511)) (node (lf 104466222612640) (lf 9372062976718496792620) (lf 104466222612640) (lf 104466222612640)) (node (lf 12986944728738332016672) (lf 9372081019704308629600) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195173) (lf 101165807632416) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3342685) (lf 12348751928) (lf 1613957)) (node (lf 1417261) (lf 1144050653250650119) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1144013269855060020) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 8191183108030599725068) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 11543830572) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286629) (lf 123157785346106) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916739) (lf 963872582355566650) (lf 14295916739) (lf 14295916739)) (node (lf 8121131093) (lf 8560181040999756775438) (lf 8121131093) (lf 8121131093))) (node (node (lf 117657878806662) (lf 3624255493) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224227824150620029082) (lf 136354877866086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510305357) (lf 9372081009808703979598) (lf 6510305357) (lf 6510305357)) (node (lf 14093884496544902529086) (lf 8191183113528157863958) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2885984291) (lf 954875280114745420) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 918836583665713198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 1022405086275698708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 91270471270436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3359083) (lf 936853182003937342) (lf 598057)) (node (lf 130304812916909) (lf 139649520484396) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858267791) (lf 112157702848566) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 6789077437138304417806) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 13690830853) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 138552156323916) (lf 134702322458773) (lf 134702322458773)) (node (lf 134154714497172) (lf 8265069198701746569292) (lf 134154714497172) (lf 134154714497172)) (node (lf 8523817079) (lf 87970862596116) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 136348368306222) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 7600869300864496861228) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338135) (lf 1135023662652325972) (lf 6510338135) (lf 6510338135)) (node (lf 3416479) (lf 6125039693076896153626) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 116557292978260) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 116554273030190) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 15235055652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 8560181053094384680996) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3359055) (lf 11140792358) (lf 155655)) (node (lf 7046766631) (lf 6711623685) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 918833285130797108) (lf 14027399365) (lf 14027399365)) (node (lf 136355080093864) (lf 6493893502061884063756) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 2885787659) (lf 3375481) (lf 127558247841886) (lf 2885787659)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 138546787336246) (lf 62127843434569) (lf 62127843434569)) (node (lf 958563) (lf 8191075022739054264334) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 917509) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 139652204838996) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553951430) (lf 9371954907919625748556) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872496543863466164280) (lf 108861583835156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228128791) (lf 117653515976709) (lf 4228128791) (lf 4228128791)) (node (lf 12819341497) (lf 9371864818334892130348) (lf 12819341497) (lf 12819341497)) (node (lf 139653010940110) (lf 136347495727194) (lf 139653010940110) (lf 139653010940110)) (node (lf 3277077) (lf 107762474844186) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3227993) (lf 122057602613296) (lf 1597579)) (node (lf 15637881001) (lf 139646433263621) (lf 15637881001) (lf 15637881001)) (node (lf 5436448781) (lf 9298086853637220974644) (lf 5436448781) (lf 5436448781)) (node (lf 109412288176133264657432618) (lf 6789140486433576091660) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691405331) (lf 15033172022) (lf 3691405331) (lf 3691405331)) (node (lf 1008921229322190992) (lf 8265069188806141919290) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 7305739393590442262542) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 810742499852582956) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 15033204832) (lf 33539064422427) (lf 33539064422427)) (node (lf 103972048106303450790821912) (lf 9371909873022863589454) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2072827) (lf 7010483406417541988374) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613844508686) (lf 954865384510095418) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1597507) (lf 918833285130780718) (lf 1597507) (lf 1597507)) (node (lf 15101313184) (lf 1022401787203895308) (lf 15101313184) (lf 15101313184)) (node (lf 3162407) (lf 7674701306558673305632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3375461) (lf 104466221613116) (lf 581639)) (node (lf 33538393350157) (lf 102266124582956) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 9371981916323250487348) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 8560181039900245147660) (lf 7584194605) (lf 7584194605))) (node (node (lf 113259295359110) (lf 12080021509) (lf 113259295359110) (lf 113259295359110)) (node (lf 93091568025198314593337380) (lf 136351925076026) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 102262098313274) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 9530179598) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 112155286683653) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 16912449648) (lf 1548349) (lf 1548349)) (node (lf 8389353549) (lf 1008922871206723668) (lf 8389353549) (lf 8389353549)) (node (lf 140204310388927) (lf 103364159832086) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11476983971) (lf 112156897542149) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 102262098051118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 999881587292880918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 96768029491236) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384583) (lf 3539307) (lf 12751405118) (lf 1384583)) (node (lf 8707709976289488486564) (lf 13690830894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439695047) (lf 1008919572671742006) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 7305586271203111387150) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 13825531982) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 13825163342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9371873843126332932172) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 90169885884436) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959644179) (lf 139646432821253) (lf 3959644179) (lf 3959644179)) (node (lf 16980091053) (lf 9371756731943835041836) (lf 16980091053) (lf 16980091053)) (node (lf 52232909938767) (lf 1008923970718351446) (lf 52232909938767) (lf 52232909938767)) (node (lf 3383707) (lf 7010483408616565243930) (lf 3383707) (lf 3383707))) (node (node (lf 810742502202318980) (lf 116557158842452) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 1144030862041055278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 11812167728) (lf 1908841) (lf 1908841)) (node (lf 3195197) (lf 127554355527716) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 548883) (lf 3490127) (lf 7231952435987167510576) (lf 548883)) (node (lf 3825606697) (lf 123152013983751) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 1144013269854765108) (lf 6107537483) (lf 6107537483)) (node (lf 136355079848104) (lf 5682272791614206427148) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 11476770955) (lf 3473785) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 12080414772) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 138546787418166) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 90169483231246) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 16643981317) (lf 1220629) (lf 1220629)) (node (lf 94300641405253634983526424) (lf 126458199326806) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1108007568553853078) (lf 1135019264605716556) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 127553281785876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858209) (lf 8926298166) (lf 6375858209) (lf 6375858209)) (node (lf 12819308705) (lf 9298113870836938735660) (lf 12819308705) (lf 12819308705)) (node (lf 6510338137) (lf 138546787516506) (lf 6510338137) (lf 6510338137)) (node (lf 3227927) (lf 127553684439066) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 104465953177656) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 126452897808486) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 954862084565925940) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 90169349013516) (lf 1941675) (lf 1941675))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 16643981366) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 7896161328929044070458) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 101164599672846) (lf 2056403) (lf 2056403))) (node (node (lf 5838659603) (lf 954857687928700972) (lf 5838659603) (lf 5838659603)) (node (lf 94905178115550791936065562) (lf 138553498501216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087579) (lf 1135020364117262414) (lf 6376087579) (lf 6376087579)) (node (lf 139104664527037) (lf 87970996813846) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509830169) (lf 102261292744709) (lf 6509830169) (lf 6509830169)) (node (lf 14161584323) (lf 102258474139694) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022431474018287628) (lf 827491) (lf 827491)) (node (lf 3522861) (lf 108862389141536) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3539301) (lf 12617187388) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 117659287601196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465358) (lf 1008908577555300406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501005) (lf 127552744914956) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 442373) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 116561923440716) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385285) (lf 9298167921729048674362) (lf 5973385285) (lf 5973385285)) (node (lf 16980582645) (lf 675621313871790100) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893717) (lf 117653515911173) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810925) (lf 139654889193596) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389304397) (lf 1008922872280514644) (lf 8389304397) (lf 8389304397)) (node (lf 1148555360443678910) (lf 107762206408726) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 55528357437477) (lf 1135019265209892940) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284611965060) (lf 954875276826345518) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 108203214782563847118798886) (lf 1130525562596212762) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 101166076067876) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384581) (lf 3441009) (lf 114362363281476) (lf 1384581)) (node (lf 8707709976289488437388) (lf 737326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439662223) (lf 1008922871206674486) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735087) (lf 6493947546356924235790) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027071633) (lf 14228185172) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 13825343566) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 9371900864724097204300) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 96766955749396) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707979) (lf 98962086723589) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576148527) (lf 1035922479140749356) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087631) (lf 1144031961552732246) (lf 6376087631) (lf 6376087631)) (node (lf 3260681) (lf 90170288537626) (lf 3260681) (lf 3260681))) (node (node (lf 56628540203047) (lf 116557158940756) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 6711623726) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 16845865020) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 6936804525309719674918) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 103365904662576) (lf 1335429)) (node (lf 11879653543) (lf 126452763508836) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 8264979113515059462196) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 82472767504396) (lf 893003) (lf 893003))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 138550545711156) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 7600977394952135344186) (lf 114912858316945) (lf 114912858316945)) (node (lf 679987) (lf 8191102044336818536462) (lf 679987) (lf 679987))) (node (node (lf 10182981059645284720644) (lf 16912449541) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622745) (lf 139652339056726) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 9371981929517390020684) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708437688) (lf 6936669408524805292054) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228079631) (lf 136348368306230) (lf 4228079631) (lf 4228079631)) (node (lf 12685025441) (lf 1135001672419590188) (lf 12685025441) (lf 12685025441)) (node (lf 6510288977) (lf 1144052852273938522) (lf 6510288977) (lf 6510288977)) (node (lf 3522847) (lf 7674638256163890004000) (lf 3522847) (lf 3522847)))) (node (node (node (lf 565253) (lf 3490139) (lf 108863999754296) (lf 565253)) (node (lf 12550774955) (lf 1135033558995271782) (lf 12550774955) (lf 12550774955)) (node (lf 936861435992506508) (lf 1008905279020679220) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859787) (lf 7674638245168773726220) (lf 1859787) (lf 1859787))) (node (node (lf 3154255887) (lf 116557158711303) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 113262180548666) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 954865383100809274) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 8191210130727875624974) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83573018345606) (lf 1116987274514333740) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911276715) (lf 16643981412) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 9371954909019137376334) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105000063164) (lf 91269531746326) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 15100813457) (lf 1116994971095728186) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 6711328814) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 936826794463068174) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 127554087092256) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204805) (lf 3457383) (lf 8560172060188781084734) (lf 204805)) (node (lf 103915728511141) (lf 126455380754476) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945547) (lf 112156226453558) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484269) (lf 8559955861018387841038) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 12482723845) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 13691027532) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1135009369001066554) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 84672327663636) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 8926298158) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 94564040163372) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034767) (lf 1135023662652227668) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195139) (lf 999881586957287446) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 113258758275150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 112157702848558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 124805307891744) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 104464611000356) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646737) (lf 3539313) (lf 13288276038) (lf 1646737)) (node (lf 26941189316623) (lf 917550) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 117653784674358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 8191048001141289992206) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 1106010) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 117661971955796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1008918473160212556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 7010609506107596963860) (lf 16712130775) (lf 16712130775))) (node (node (lf 12483518602) (lf 98964972896308) (lf 12483518602) (lf 12483518602)) (node (lf 69823216705583) (lf 7822257251347178405932) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604055) (lf 9371954913417183887446) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 101165404979226) (lf 3244301) (lf 3244301))) (node (node (lf 1035920284480454790) (lf 1135023663390621780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 123152013983790) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 16845881406) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227973) (lf 7010609516003201613862) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 108862791794726) (lf 155653)) (node (lf 2751782949) (lf 117656670568534) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 126451354222638) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 15571116136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 3506547) (lf 127557308317776) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 102266661453876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 6711623734) (lf 53331750412365) (lf 53331750412365)) (node (lf 111225344864161882050265136) (lf 6936696425724523053070) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161191059) (lf 1106020) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 14227996756) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 8486511192379956658252) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528305946681) (lf 7674728321559367811092) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 4228128795) (lf 102263641554998) (lf 4228128795) (lf 4228128795)) (node (lf 8523341871) (lf 9371783753541599313964) (lf 8523341871) (lf 8523341871)) (node (lf 140202699579599) (lf 1135030259721961562) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178773) (lf 7674701303260138422298) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3490135) (lf 114361021104176) (lf 1597575)) (node (lf 15637749925) (lf 136347495727111) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 918833287546896436) (lf 44535388921869) (lf 44535388921869)) (node (lf 811083) (lf 7674566187574735667212) (lf 811083) (lf 811083))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 14227767350) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322191048) (lf 918836585276473402) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007251) (lf 8560081961807954444302) (lf 2007251) (lf 2007251))) (node (node (lf 7822230218758660702340) (lf 17046741118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 16643981402) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 954876378217087054) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 6493974572352735019030) (lf 1040507) (lf 1040507))) (node (node (lf 6375858199) (lf 139646903238710) (lf 6375858199) (lf 6375858199)) (node (lf 104466222547104) (lf 9372080991117006307372) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025113761) (lf 138546787516516) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 7010609512704666730528) (lf 3227941) (lf 3227941)))) (node (node (node (lf 122887) (lf 3318163) (lf 122058139484216) (lf 122887)) (node (lf 26941055131685) (lf 11543101484) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232238784583) (lf 8486511179185817124916) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194661) (lf 101164465455116) (lf 7584194661) (lf 7584194661))) (node (node (lf 79174434898054) (lf 376837) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538930286613) (lf 12483067962) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916691) (lf 9150548933142830039098) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 108861181181966) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 8925921326) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 138553901154406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402715) (lf 963886874530332756) (lf 8389402715) (lf 8389402715)) (node (lf 14093884496544902398014) (lf 101165136543766) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11208532131) (lf 963882476215304197) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 963872580610506798) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280612) (lf 1130493676355878932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 6789194542823244169252) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 114361960628286) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 12080021550) (lf 130304007577741) (lf 130304007577741)) (node (lf 131406606508239) (lf 1117004865827602486) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523751535) (lf 6936651389728249266190) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 13691297868) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 139651667968076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 927853680135880780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 138546786975749) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021037) (lf 7822230229749414133804) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701903) (lf 1144030862041284692) (lf 69825498701903) (lf 69825498701903)) (node (lf 3482023) (lf 6493974574551758274586) (lf 3482023) (lf 3482023))) (node (node (lf 6641602578041397330052) (lf 1008922873689800788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 1008922871206674478) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 936839988602601510) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 8560226089090658467876) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3408207) (lf 122056931524646) (lf 548871)) (node (lf 3288670245) (lf 8926396506) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 954862082686631988) (lf 15638012101) (lf 15638012101)) (node (lf 128108541313192) (lf 6936615359831718608908) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5033271307) (lf 3408249) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688749) (lf 117659824472116) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 139646433181750) (lf 62128917192783) (lf 62128917192783)) (node (lf 958515) (lf 87970459942926) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 1089648) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 14362034262) (lf 66524279119897) (lf 66524279119897)) (node (lf 999917328870719638) (lf 1035940071327170636) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872496543863466033208) (lf 114359142055956) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375612439) (lf 8926216246) (lf 6375612439) (lf 6375612439)) (node (lf 12819341489) (lf 9298086849239174463532) (lf 12819341489) (lf 12819341489)) (node (lf 1144037465621446862) (lf 138546787418202) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293461) (lf 114359544709146) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3277145) (lf 127555160834096) (lf 1335443)) (node (lf 3154485291) (lf 139646903238756) (lf 3154485291) (lf 3154485291)) (node (lf 5167947789) (lf 9371873829932193398836) (lf 5167947789) (lf 5167947789)) (node (lf 1958125) (lf 7231862344203410636812) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959840803) (lf 819254) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322158224) (lf 927843785336537146) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023635) (lf 7674674275065304383502) (lf 2023635) (lf 2023635))) (node (node (lf 1677910035) (lf 94566925910060) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665770) (lf 126458870415456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584074776) (lf 1008919572671840334) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089211) (lf 7231844335302459260950) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613844475918) (lf 963872583764852794) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4765294659) (lf 98962086723630) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 1022407284762116108) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309863) (lf 855771896036704288) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3391845) (lf 107764756545596) (lf 1171591)) (node (lf 33538124849165) (lf 112161729380396) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 9372080995515052818484) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501029) (lf 108861046964236) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 12080685108) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 138550948364346) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 1135009369000984634) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564565) (lf 122055320911886) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893719) (lf 112159112134702) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504365) (lf 17046683760) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510256205) (lf 1035944469373599828) (lf 6510256205) (lf 6510256205)) (node (lf 140204310257855) (lf 855766398478565398) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013854883) (lf 112159112331340) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 1116994970222805038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 16845553686) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 6936804524210208047140) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646727) (lf 3285391) (lf 122058542137406) (lf 1646727)) (node (lf 8707655931444491223180) (lf 13825065006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 1117005965339246646) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 8191029986742780477454) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 14227767301) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 123159127523406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 954875277229064268) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 91269397528596) (lf 8523800663) (lf 8523800663))) (node (node (lf 3959644171) (lf 139646903238702) (lf 3959644171) (lf 3959644171)) (node (lf 139100905971885) (lf 918828887084285996) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451415) (lf 117654455795798) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 7231844337501482516506) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 116554944118791) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 117653784674350) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 16845766704) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244349) (lf 8191147093527231856678) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 101166881374256) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 123154228707424) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 7527109350565335220276) (lf 6107553867) (lf 6107553867)) (node (lf 909421) (lf 5903633720499123699724) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 11215841098488869093392) (lf 126455917625396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 138546787516470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007667) (lf 7010510423617259749390) (lf 1007667) (lf 1007667))) (node (node (lf 10182836929063844724740) (lf 16644087928) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289750265880) (lf 14362214486) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076798001593970114710) (lf 1144026463994675276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 5903651740395191353366) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1812127759) (lf 126452763508790) (lf 1812127759) (lf 1812127759)) (node (lf 12819243169) (lf 9371900847131911159852) (lf 12819243169) (lf 12819243169)) (node (lf 6510338081) (lf 139646433362010) (lf 6510338081) (lf 6510338081)) (node (lf 3277079) (lf 90170691190816) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106501) (lf 3391835) (lf 8191237175415384080440) (lf 106501)) (node (lf 3154468875) (lf 1117019160351539302) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 9150539922645040398388) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 8560036924712169029644) (lf 1958115) (lf 1958115))) (node (node (lf 7527046280383705464964) (lf 9060073477) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 16912449590) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 954865381624414266) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 8191201123528620867598) (lf 1859795) (lf 1859795))) (node (node (lf 5838921751) (lf 954857684640038919) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124557991190806554) (lf 139653010145376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6107586635) (lf 1144027563506221134) (lf 6107586635) (lf 6107586635)) (node (lf 139105000128748) (lf 90170020102166) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6509830161) (lf 102263507681338) (lf 6509830161) (lf 6509830161)) (node (lf 13624729795) (lf 112155286749230) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1022439170599796748) (lf 843875) (lf 843875)) (node (lf 3359023) (lf 114359947362336) (lf 3359023) (lf 3359023)))) (node (node (node (lf 204807) (lf 3359079) (lf 122058407919676) (lf 204807)) (node (lf 97318390292645) (lf 11543461932) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 1135009369000722486) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389500973) (lf 5682263785514463297550) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 1089590) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 117661435084876) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385237) (lf 9371954898024021098554) (lf 5973385237) (lf 5973385237)) (node (lf 16712114389) (lf 82473304375316) (lf 16712114389) (lf 16712114389))) (node (node (lf 3825475609) (lf 117656670355502) (lf 3825475609) (lf 3825475609)) (node (lf 1423171021246464044) (lf 94561624244268) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1567305452923551820) (lf 9298167936022699835476) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 1148555360443547838) (lf 8560181045397803286550) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 55528894308389) (lf 1144026463994478597) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 112156226453550) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 10335576090) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211577) (lf 7010609514903689986084) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646725) (lf 3457393) (lf 13154058308) (lf 1646725)) (node (lf 26941189349415) (lf 15033172014) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532684431) (lf 116554944118838) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 6789095451536813932558) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 136353267253326) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 963882477154910284) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 7010591491709087449108) (lf 7986667575) (lf 7986667575))) (node (node (lf 102264984453258) (lf 98962086723591) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341815) (lf 1144008871808253996) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 1008923970986836054) (lf 8523604059) (lf 8523604059)) (node (lf 3293449) (lf 91269800181786) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 116555749425159) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 126450683035694) (lf 5436416071) (lf 5436416071)) (node (lf 66527500754985) (lf 138001460691006) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 7010591501604692099110) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 8191210149419573297200) (lf 1597573)) (node (lf 12416524455) (lf 7517011973) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 837768494254080052) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 5903651734897633214476) (lf 892971) (lf 892971))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 139650057355316) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 7822338323837052616762) (lf 123709085573321) (lf 123709085573321)) (node (lf 111830139851395718072385586) (lf 8560036925811680657422) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136283283) (lf 16912523388) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 15033172058) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 1144026463994773580) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121531563521933496) (lf 7010456384819777716246) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375563279) (lf 138546787041285) (lf 6375563279) (lf 6375563279)) (node (lf 12416589985) (lf 1144008871808548908) (lf 12416589985) (lf 12416589985)) (node (lf 6510288929) (lf 1035951066443448416) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 8191147090228696973344) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3539291) (lf 8191291218610912624696) (lf 1155205)) (node (lf 11611234443) (lf 138546787516421) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697804) (lf 1035926877187555380) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859755) (lf 8560081960708442816524) (lf 1859755) (lf 1859755))) (node (node (lf 43433863553039) (lf 136348368306183) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638579237) (lf 116560715481146) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107586627) (lf 9298113878533520130106) (lf 6107586627) (lf 6107586627)) (node (lf 2007157) (lf 8560145012202737745934) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 1135001673023848492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911276699) (lf 16912449636) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 9150621001731984375886) (lf 50033349713947) (lf 50033349713947)) (node (lf 1139548161054703804) (lf 8191147084731138834454) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 123156108083344) (lf 1135009369605242938) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042054213) (lf 7516635182) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 9530269710) (lf 1859779) (lf 1859779)) (node (lf 3506479) (lf 7231871364596804927524) (lf 3506479) (lf 3506479)))) (node (node (node (lf 335877) (lf 3506535) (lf 107764890763326) (lf 335877)) (node (lf 97318390243469) (lf 11543642156) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 1008918473160097846) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 81373390077966) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 12483338298) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 126457528238156) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 9298194943326812946490) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 6789122476433113088020) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780631) (lf 126452763508782) (lf 10805780631) (lf 10805780631)) (node (lf 12685107373) (lf 1008900880973807660) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701915) (lf 1144030862041186388) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227907) (lf 10067050518) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 1117005965339246599) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1117004865827602478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 15235022880) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326265) (lf 7674728330355460833316) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1384601) (lf 3359091) (lf 122059079008326) (lf 1384601)) (node (lf 34637904994319) (lf 16643981358) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1035945568885194806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139654017630414) (lf 84671925010446) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 14227816532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 112156897656908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783975) (lf 8191201126827155750932) (lf 17114783975) (lf 17114783975))) (node (node (lf 102264984453258) (lf 1116991671687872519) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 837764094731173932) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 9298194958719975735382) (lf 8523604047) (lf 8523604047)) (node (lf 3260685) (lf 7010609509406131847194) (lf 3260685) (lf 3260685))) (node (node (lf 1035920284480454790) (lf 1008923973201428566) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1135030259721961518) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 15235317828) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 103365233573926) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 114360350015526) (lf 548869)) (node (lf 3288670247) (lf 1135024762768031830) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 1117019159478976558) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915945) (lf 5903597691702104670220) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1006739467) (lf 3539315) (lf 14898937944) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 112162266251316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 126450683035702) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 7010483402019495477262) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 15435874309) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136297) (lf 136353669906516) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068439) (lf 1008918474234003532) (lf 135804653068439) (lf 135804653068439)) (node (lf 66527500640313) (lf 107762072190996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612443) (lf 112155286749189) (lf 6375612443) (lf 6375612443)) (node (lf 17114325179) (lf 918828888023990316) (lf 17114325179) (lf 17114325179)) (node (lf 123160269340878) (lf 1144037459110920282) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195157) (lf 8191210137324945391642) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3178841) (lf 999895880608448560) (lf 1204363)) (node (lf 12416589993) (lf 136348502524004) (lf 12416589993) (lf 12416589993)) (node (lf 5436448837) (lf 9371864822732938641460) (lf 5436448837) (lf 5436448837)) (node (lf 811051) (lf 8191075021639542636556) (lf 811051) (lf 811051))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959873587) (lf 14362001462) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 918836586081779770) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007219) (lf 96766553096206) (lf 2007219) (lf 2007219))) (node (node (lf 954862087049461892) (lf 17046757502) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638710399003) (lf 16912449626) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 9298113889528636407886) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007707) (lf 6789122477532624715798) (lf 1007707) (lf 1007707))) (node (node (lf 6375858191) (lf 918836587491065914) (lf 6375858191) (lf 6375858191)) (node (lf 104465954111648) (lf 98959670804526) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101313232) (lf 1022395190134030348) (lf 15101313232) (lf 15101313232)) (node (lf 3260709) (lf 8191201133424225517600) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3490145) (lf 127555697705016) (lf 188423)) (node (lf 33538393350181) (lf 98967589650476) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 1035926877187637300) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389533805) (lf 103363488743436) (lf 8389533805) (lf 8389533805))) (node (node (lf 927820697673220230) (lf 1089582) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638464533) (lf 126456320278586) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 9298122885732774887482) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 114358739402766) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 102263507337262) (lf 1677910037) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 139653412798566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107603021) (lf 963886876006727764) (lf 6107603021) (lf 6107603021)) (node (lf 14093884496544365527102) (lf 7010609507207108591638) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11476967587) (lf 112156226453509) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 102260621656110) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598382910851810972958756) (lf 124804502585364) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3424565) (lf 6936768495413189017636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3441003) (lf 999903577189843006) (lf 1187975)) (node (lf 103915460010125) (lf 442414) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945487) (lf 1144026463994478646) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 7010438366023221690382) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 13691314252) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 116562057658446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 927853680941187148) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147479) (lf 7010501419716539875348) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635278484) (lf 138547391594542) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12685058221) (lf 810742496966901804) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 9298276022413756923988) (lf 6510338127) (lf 6510338127)) (node (lf 3514795) (lf 6789122479731647971354) (lf 3514795) (lf 3514795))) (node (node (lf 774711505958748292) (lf 1008922873824018516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7896134315035445444742) (lf 116555749425198) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076843046387410583718) (lf 11811971120) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 11006574628) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 127554489745446) (lf 155659)) (node (lf 3825541157) (lf 138547391594586) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 98962086740020) (lf 15638077641) (lf 15638077641)) (node (lf 1117020816129196200) (lf 78074720927756) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 12080332852) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434513) (lf 1135030259721961526) (lf 62127843434513) (lf 62127843434513)) (node (lf 974947) (lf 6936714440123032567822) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 917511) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 123159664394326) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108007568553951382) (lf 112157703045196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643491687329514818043960) (lf 9932832788) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228128783) (lf 123154228576310) (lf 4228128783) (lf 4228128783)) (node (lf 12819341473) (lf 954857685714108460) (lf 12819341473) (lf 12819341473)) (node (lf 139652943757518) (lf 139646433263706) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326229) (lf 10335485978) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3293529) (lf 7010609525898806263864) (lf 1597587)) (node (lf 3959791659) (lf 139647037456484) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082885) (lf 954862083089530932) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 7674584201973245181964) (lf 1941731) (lf 1941731))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550840499) (lf 15435874358) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 9150512904345811009594) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023603) (lf 8191183109130111352846) (lf 2023603) (lf 2023603))) (node (node (lf 3691192343) (lf 837764097616855084) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 15033303136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297449857048) (lf 113256409284686) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056379) (lf 720658409657204758) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613441822734) (lf 1008908577555300357) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 13356277955) (lf 1008905279020367918) (lf 13356277955) (lf 13356277955)) (node (lf 123709957996704) (lf 1022408384273760268) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440941) (lf 8191210140623480274976) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3424613) (lf 108864268189756) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 113261241024556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465414) (lf 918836583665713206) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693645) (lf 114358605185036) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 12080021511) (lf 1140973581) (lf 1140973581)) (node (lf 93091568007182266614972436) (lf 139650460008506) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972369429) (lf 1008908577824047162) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564533) (lf 127552879132686) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 113258623778862) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402709) (lf 116555749474388) (lf 8389402709) (lf 8389402709)) (node (lf 140203773386943) (lf 8191210135125922136086) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351717) (lf 1035940073407561804) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 1135009369000722478) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 1130507970409906202) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 7010591500505180471332) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187973) (lf 3375473) (lf 127556100358206) (lf 1187973)) (node (lf 8707709976289488486540) (lf 14227767342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439694991) (lf 1135020364117164086) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449927727) (lf 82472901722126) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 14228168788) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 13825245262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 8265096220299510841420) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800631) (lf 6789194534027151147028) (lf 8523800631) (lf 8523800631))) (node (node (lf 6107389979) (lf 954862085975212084) (lf 6107389979) (lf 6107389979)) (node (lf 1135011022429913260) (lf 954857684640120876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376087639) (lf 117655261102166) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 8191075029336124031002) (lf 3211529) (lf 3211529))) (node (node (lf 30239724216359) (lf 1035944471454072916) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 1135024762163740718) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 1130507972423172152) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277117) (lf 8560081975002093977638) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 7231970450385677025328) (lf 1138821)) (node (lf 7046897705) (lf 1117015861816655968) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 7600896326860307644468) (lf 6107521091) (lf 6107521091)) (node (lf 893027) (lf 6789077436038792790028) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914795094032) (lf 12080513076) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461164236816) (lf 1144050653250650166) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811091) (lf 7305658328797149446158) (lf 811091) (lf 811091))) (node (node (lf 10182981044251920580612) (lf 16643981319) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511308765289616048152) (lf 136353804124246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348821) (lf 1035940071998275660) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437736) (lf 6493947550754970746902) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 4228079639) (lf 7516635141) (lf 4228079639) (lf 4228079639)) (node (lf 12685090993) (lf 94565516918828) (lf 12685090993) (lf 12685090993)) (node (lf 53332690018385) (lf 1135043453861691482) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408159) (lf 8560036935707285307424) (lf 3408159) (lf 3408159)))) (node (node (node (lf 172037) (lf 3440987) (lf 7674737348549831868472) (lf 172037)) (node (lf 3959775243) (lf 1117019160485757030) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323533) (lf 9371900851529957670964) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 91268860657676) (lf 1958091) (lf 1958091))) (node (node (lf 918828891648401540) (lf 98965106622469) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 17046683702) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 8265096210403906191418) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 8560136005003482988558) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 94566926286892) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559979) (lf 15435874404) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107586587) (lf 1008919573745631310) (lf 6107586587) (lf 6107586587)) (node (lf 1139548161054703804) (lf 6936723451720333836310) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297089471455625232) (lf 1035930177802911802) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 6040240174) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 1044959917515800588) (lf 811075) (lf 811075)) (node (lf 3408175) (lf 10738139168) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335879) (lf 3408231) (lf 127555966140476) (lf 335879)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 1144016568389681206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 5903624714399380570126) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 442375) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 13690945612) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 102262098395194) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114357) (lf 5903651739295679725588) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972959257) (lf 123154228576302) (lf 5972959257) (lf 5972959257)) (node (lf 1423205656064114732) (lf 837764092583591980) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1567320846489043028) (lf 9371954912317672259668) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1148555359906676926) (lf 108861718052886) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 55528894341157) (lf 113256409186309) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1008918473160097838) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 16845586458) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227961) (lf 7231970443788607258660) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253521) (lf 3482023) (lf 127556503011396) (lf 1253521)) (node (lf 26941189349391) (lf 819246) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606491791) (lf 116555749425206) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718439) (lf 7010456380421731205134) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 737285) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 138552290541646) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 963882477960216652) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114800375) (lf 828743701202665492) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403070090) (lf 98962757812229) (lf 10403070090) (lf 10403070090)) (node (lf 69823216705591) (lf 7527109346167288709164) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 1008923971792142422) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 8191147086930162090010) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952419553286) (lf 1117009263874179079) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 7516930094) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 1130525565012131902) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178821) (lf 8191183122324250886182) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 104465416306736) (lf 1138823)) (node (lf 15637749927) (lf 8926396516) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 9297996781644673400884) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 8191048000041778364428) (lf 909411) (lf 909411))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 97318323159184) (lf 12482723894) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085573265) (lf 7896125300132025040954) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023669) (lf 91268994875406) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 16912449543) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622825) (lf 819290) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882073) (lf 9372062994310682837068) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905708339384) (lf 7231817313704694988822) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6375858203) (lf 138547391594550) (lf 6375858203) (lf 6375858203)) (node (lf 855787295642878112) (lf 1144008871808630828) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6510223393) (lf 123152819322976) (lf 6510223393) (lf 6510223393)) (node (lf 3244321) (lf 96767761055776) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3244381) (lf 114361557975096) (lf 1220741)) (node (lf 12550758563) (lf 138547391594608) (lf 12550758563) (lf 12550758563)) (node (lf 1062962225558880396) (lf 1116991671688183860) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1663147) (lf 96766418878476) (lf 1663147) (lf 1663147))) (node (node (lf 43433863536651) (lf 11543085061) (lf 43433863536651) (lf 43433863536651)) (node (lf 33538661834789) (lf 117660227125306) (lf 33538661834789) (lf 33538661834789)) (node (lf 6107586579) (lf 963872580879171642) (lf 6107586579) (lf 6107586579)) (node (lf 8389599349) (lf 104463134605326) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 98959536537605) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 17046683748) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 9298194954321929224270) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 96767089967126) (lf 2089087) (lf 2089087))) (node (node (lf 1335331) (lf 1144016568860000314) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 136347495350318) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 15234875406) (lf 1859747) (lf 1859747)) (node (lf 3522863) (lf 7674593222366639472676) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598021) (lf 3539303) (lf 8191246185913173721150) (lf 598021)) (node (lf 130304007577765) (lf 136350985551916) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945543) (lf 112156897542198) (lf 122609573945543) (lf 122609573945543)) (node (lf 138554371571884) (lf 5682272792713718054926) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 5436088337) (lf 12482723847) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 13691125836) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154714497220) (lf 1135009369001164858) (lf 134154714497220) (lf 134154714497220)) (node (lf 1135043461982617780) (lf 720657310145576980) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12416393367) (lf 7516569605) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 94565516558380) (lf 16980091067) (lf 16980091067)) (node (lf 6510338139) (lf 1035944470044786772) (lf 6510338139) (lf 6510338139)) (node (lf 3260675) (lf 122055857782806) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044227608580) (lf 1135020364721520718) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848774) (lf 113255738097710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 16845635616) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 8560172045895129923620) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646745) (lf 3391859) (lf 127556637229126) (lf 1646745)) (node (lf 34637770711055) (lf 16912449582) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 1117010363385823286) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 6125039686479826386958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 123159530176596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 112157702963276) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 103364025614356) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 1135006070465789957) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228309039) (lf 8264979109117012951084) (lf 4228309039) (lf 4228309039)) (node (lf 123710025162959) (lf 1135024762163953750) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293453) (lf 7674692296060883664922) (lf 3293453) (lf 3293453))) (node (node (lf 126455112851590) (lf 117654455762949) (lf 126455112851590) (lf 126455112851590)) (node (lf 5973352521) (lf 1144037459110920238) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642313) (lf 811096) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 7674701309857208188966) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 999890383050309670) (lf 90119)) (node (lf 3825541159) (lf 123154362794074) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1144050653250650158) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093896) (lf 6051171644292049518604) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1812045835) (lf 3252619) (lf 15570108504) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 113261777895476) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 136347495645238) (lf 53331750412361) (lf 53331750412361)) (node (lf 974965) (lf 7231844330904412749838) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 138552693194836) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 9298167931624653324364) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 8560181044298291658772) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214780943) (lf 116557158711350) (lf 2214780943) (lf 2214780943)) (node (lf 17047216314) (lf 9150503889449974857772) (lf 17047216314) (lf 17047216314)) (node (lf 139653010940118) (lf 126450683117658) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227925) (lf 104463939911706) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3211609) (lf 11811881008) (lf 1335435)) (node (lf 15637815465) (lf 138547391594596) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 927840485325258804) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 87970325725196) (lf 614443) (lf 614443))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691405347) (lf 737334) (lf 3691405347) (lf 3691405347)) (node (lf 941365585509941392) (lf 9371864826031473524794) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056439) (lf 7010591488410552565774) (lf 2056439) (lf 2056439))) (node (node (lf 954862087250813060) (lf 94566925844524) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33539064487963) (lf 17046683738) (lf 33539064487963) (lf 33539064487963)) (node (lf 103971162662587912732344344) (lf 9298122896727891165262) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007675) (lf 6936696430122569564182) (lf 1007675) (lf 1007675))) (node (node (lf 10551960982613844508694) (lf 927843786745823290) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 103366442483872) (lf 837768490630152238) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709957996704) (lf 1022399588180606988) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309861) (lf 103364830920736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3514795) (lf 8191210156016643063868) (lf 319495)) (node (lf 26941055082509) (lf 11543167020) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 9298194940028278063156) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584194637) (lf 104463000387596) (lf 7584194637) (lf 7584194637))) (node (node (lf 113259362508934) (lf 1105966) (lf 113259362508934) (lf 113259362508934)) (node (lf 33538661720085) (lf 12483166266) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 1008908577555562554) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 999877188910776334) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 102263641554990) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 16643981424) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389353557) (lf 9298122900026426048596) (lf 8389353557) (lf 8389353557)) (node (lf 115457101795695841518534718) (lf 8191201127926667378710) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013838499) (lf 112159112249420) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 1008908577555300398) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678058756990325784612) (lf 15234924564) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473717) (lf 8560081973902582349860) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3457387) (lf 1044939574134636606) (lf 1253511)) (node (lf 6936768500368374268044) (lf 12482723886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 113255738097718) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 7231799294908138962958) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 13825515598) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 117661569302606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154714382484) (lf 9150512914241415659596) (lf 134154714382484) (lf 134154714382484)) (node (lf 8121147447) (lf 738671708655091732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 138547525812270) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 8264952087519248678956) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 9372062998708729348180) (lf 8523620447) (lf 8523620447)) (node (lf 3547567) (lf 6936696432321592819738) (lf 3547567) (lf 3547567))) (node (node (lf 810740302977712260) (lf 116554944118789) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486430125394151096454) (lf 1135023662652096558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 15235153968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 122056797306916) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3457359) (lf 6936804530807277813808) (lf 548875)) (node (lf 7046766629) (lf 138547525812314) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1008905279020384308) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129196200) (lf 7674512144379207122956) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 123157382692916) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 1144037459110920246) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 8560027918612425900046) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 1106032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289750364184) (lf 14362116182) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1108003719927611542) (lf 1117004865827799116) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496542763149099064) (lf 122055723565076) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375612431) (lf 6711328773) (lf 6375612431) (lf 6375612431)) (node (lf 12819308721) (lf 954857686519414828) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 1135033558256894042) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 122056126218266) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3342681) (lf 103366441533496) (lf 1597603)) (node (lf 3154468899) (lf 126452763590758) (lf 3154468899) (lf 3154468899)) (node (lf 114912724082829) (lf 954862083760619572) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 8560027917512914272268) (lf 1941707) (lf 1941707))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 917558) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 9298086856935755857978) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 8560117990604973473806) (lf 2056419) (lf 2056419))) (node (node (lf 3691175955) (lf 918828890909671468) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 136354475212896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087635) (lf 113257214591054) (lf 6376087635) (lf 6376087635)) (node (lf 14020088513050675347516) (lf 8191075027137100775446) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1318945) (lf 1008908580038639674) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1116991671687872558) (lf 13624713411) (lf 13624713411)) (node (lf 15101198496) (lf 1022425976460066828) (lf 15101198496) (lf 15101198496)) (node (lf 3457325) (lf 104464342564896) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3457381) (lf 114361826410556) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 116559775957036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364581849158054887438) (lf 954865381221548086) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693613) (lf 122055186694156) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 12080701492) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 113263388508236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704933445) (lf 1008908578629353530) (lf 5704933445) (lf 5704933445)) (node (lf 7852433461) (lf 5903633724897170210836) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 116557158711342) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860077) (lf 139654620758136) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402701) (lf 1135023662652145748) (lf 8389402701) (lf 8389402701)) (node (lf 1148555360443678942) (lf 104463671476246) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 29140078370853) (lf 112159112429644) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284410613892) (lf 1144016568389681198) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798918) (lf 84669039837210) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473719) (lf 7231952429390097743908) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253509) (lf 3408241) (lf 108864805060676) (lf 1253509)) (node (lf 8707709974640019669132) (lf 14362001454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606491847) (lf 116554273030198) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735119) (lf 5903651735997144842254) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 14227767303) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 126457662455886) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 9298113888429124780108) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 6936768486617095995412) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 954862082686615559) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 94564040228908) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 1135024762163773526) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227913) (lf 87971265249306) (lf 3227913) (lf 3227913))) (node (node (lf 56628540153895) (lf 116555749425157) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 123151745499182) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 15235252284) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309885) (lf 96768163708966) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 8560136023695180660784) (lf 1204357)) (node (lf 11342766245) (lf 1135030260460388448) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 7822257255745224917044) (lf 6107521035) (lf 6107521035)) (node (lf 1007725) (lf 8191029985643268849676) (lf 1007725) (lf 1007725))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 136351522422836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 1144052852273938486) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 7674593210272011567118) (lf 811059) (lf 811059))) (node (node (lf 83418980840614172431630340) (lf 16644104312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 138552827412566) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882133) (lf 9150621000632472748108) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933496) (lf 6789095455934860443670) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375563287) (lf 8926396470) (lf 6375563287) (lf 6375563287)) (node (lf 12685090977) (lf 1116987273641672748) (lf 12685090977) (lf 12685090977)) (node (lf 53332690018337) (lf 1144050653250650202) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490079) (lf 91270202834976) (lf 3490079) (lf 3490079)))) (node (node (node (lf 303109) (lf 3473755) (lf 8191246182614638837816) (lf 303109)) (node (lf 11611234467) (lf 1135033558861054054) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697860) (lf 963869282344288308) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958059) (lf 6789194529629104635916) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 9060139013) (lf 1171471) (lf 1171471)) (node (lf 837768498751226002) (lf 112162668904506) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839151171) (lf 954865382295502906) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 103363622961166) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 94566926385196) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559963) (lf 917604) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107521051) (lf 9298167932724164952142) (lf 6107521051) (lf 6107521051)) (node (lf 139105000128700) (lf 7305658333195195957270) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 15100813465) (lf 102263507779642) (lf 15100813465) (lf 15100813465)) (node (lf 8338874188302428700867) (lf 123151745204270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 675618016075104270) (lf 811043) (lf 811043)) (node (lf 3440943) (lf 122056528871456) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598023) (lf 3424615) (lf 882809986475393086) (lf 598023)) (node (lf 95119232770189) (lf 11543543852) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 927853678659469366) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484301) (lf 8191020979543525720078) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 1105974) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 123158993305676) (lf 103915996995733) (lf 103915996995733)) (node (lf 5704818709) (lf 1116994970223149114) (lf 5704818709) (lf 5704818709)) (node (lf 16980549845) (lf 8191048004439824875540) (lf 16980549845) (lf 16980549845))) (node (node (lf 5973155865) (lf 6711263237) (lf 5973155865) (lf 5973155865)) (node (lf 1423205656064065580) (lf 918828887084220460) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1826911) (lf 116555749556308) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 114359276273686) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88253503491431971867082756) (lf 113258624057422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 112156897542190) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 1022424878290599968) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277113) (lf 103365099356196) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384593) (lf 3506545) (lf 114362497499206) (lf 1384593)) (node (lf 34637904994343) (lf 15435874350) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1135023662652096566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 7231817309306648477710) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 1089626) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 139651802185806) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 9150548943038434689100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 101165002326036) (lf 16712130791) (lf 16712130791))) (node (node (lf 12483518610) (lf 98964972798004) (lf 12483518610) (lf 12483518610)) (node (lf 4228341807) (lf 7600896322462261133356) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 9298167937122211463254) (lf 6376054863) (lf 6376054863)) (node (lf 3195149) (lf 96767358402586) (lf 3195149) (lf 3195149))) (node (node (lf 92370185240710) (lf 1135023662652096519) (lf 92370185240710) (lf 92370185240710)) (node (lf 7047028807) (lf 138546787336238) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 12751495230) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195205) (lf 101166210285606) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 107763951239216) (lf 1204359)) (node (lf 11879653541) (lf 9060614244) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 9371783757939645825076) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 84671790792716) (lf 909387) (lf 909387))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 13690830902) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 918836584605384762) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056437) (lf 7010555459613533536270) (lf 2056437) (lf 2056437))) (node (node (lf 810731505810817156) (lf 16912539772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622809) (lf 15435874394) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769429) (lf 7896161339924160348238) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905574121656) (lf 8191048005539336503318) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 4228046863) (lf 138546787041287) (lf 4228046863) (lf 4228046863)) (node (lf 104466222612656) (lf 1144008871808729132) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332287299617) (lf 1144037459110953056) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 828750298272432160) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3277149) (lf 999900278654959672) (lf 1351813)) (node (lf 12550758539) (lf 1135043454465704056) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027648652) (lf 1135006070466101300) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224444023323630321834) (lf 7231952416195958210572) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5301985295) (lf 11543814188) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 12482986042) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 8265105217603160948794) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 107761669537806) (lf 8121131109) (lf 8121131109))) (node (node (lf 117657945956486) (lf 98964972404782) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227824150620029098) (lf 15435956326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510305365) (lf 9298276019115222040654) (lf 6510305365) (lf 6510305365)) (node (lf 14093884496544902529118) (lf 6936804516513626652694) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 954875276826345477) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 138546787041326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 16845488142) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211569) (lf 8560036937906308562980) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598033) (lf 3211625) (lf 108864402407486) (lf 598033)) (node (lf 103915728511117) (lf 138550008840236) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967751) (lf 1035940071326974006) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 5903633721598635327502) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 136353133035596) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112082825364) (lf 9372080998813587701818) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023543) (lf 8191075026037589147668) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 8926396462) (lf 10805780629) (lf 10805780629)) (node (lf 103916399665325) (lf 7527082324569524437036) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701911) (lf 9298194957620464107604) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293443) (lf 127553416003606) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499043) (lf 116557158760532) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023060679) (lf 1117005965339246638) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 1022408385884373028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 107763145932836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646761) (lf 3424627) (lf 13959364688) (lf 1646761)) (node (lf 91276186993368266130636814) (lf 17046683694) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781650092566125265038) (lf 1135024762163740726) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 6493974567954688507918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094675) (lf 819205) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 14227898452) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 1135019264605634636) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 7231979442191768993812) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214813719) (lf 1135006071070359604) (lf 2214813719) (lf 2214813719)) (node (lf 69823216672815) (lf 837764096207568940) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862871) (lf 9298276023513268551766) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326221) (lf 8191201130125690634266) (lf 3326221) (lf 3326221))) (node (node (lf 126455045701766) (lf 117654455762951) (lf 126455045701766) (lf 126455045701766)) (node (lf 7047094345) (lf 126450683117614) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 1859672) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 8191210143922015158310) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p31605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137a8dfc6a30e3146f62a488f6a377446414047c38b6221243e185c3059217a41808716a3731b14325872f8e421cba3e6c133111e1f3417d47af90ea1eba8dbcfd71dfa0b14817509b8462426a8dac2890501441e0ea8fc88fbb1cbc88387dc901f21d440751b38ad61cfa8d1c03d007e468a8d8c2b70d7146be393823106e20caa8d6c2c9109f213c43a87c68f5b213444787aca3571ee43f1487f911e12bc43f51a987fa43ea85fd0bf0d35446e33686f103e2446c14250fba1f6018a8d3c04120e9215e37c8714901b215c447880ca34b416c2df8fd8a3470c6c17451a190ea213a4e3c547138d467e33485ce8edf221c3b78062a33b0f4c23d47a180c61e840eb519b909a223c44f518ba31614aa3c7c8950f1d21f644e887d0d3546664138785912e1e125c1c7bf052d2da65b4834d1705465e1fd852ca32b018c05190fba3061db2414c829110e354e3ce81b499db150c6764d079a92154467c4ced8a92151c6764cff99fe43ec68385451aa543ee29f854119dd33fe6c18cff0a96353a3bbd0fb0eed464e44787cca3231b348c7c88f10ff21fc34d518d910e20a23c0c8950f01462e41488870f39462637486690a1e14342ab83d30e8e44b42e7518790b21f8a8c2c8132307225c3bb49f98a7e27e28c0c34f069a24a28bfc0f101011e863d0876ca2fb21643e3517b8a8e2c72516c52d0ee3018c3b8882a945720a444388148f47221c3d14179945628b4040417782f200940bb5179845a0d3c1975177865e45cc29e44e78416075a26fc4df0d46139a1dac3b5075a13728bac2b50566106a8b9c7e70fe620ea8b8c72b0df619d43a851658e4e0dd442251538de64592884c7292211447e8a98750903f223c40f48618c5219fc88f88609023211c408516f8fe61f9a8b6c7cf10b321d442c510d8e4e0dd488648a58e4e0a941b9832a8fbb22943ee87418e461d04348832aa2d742ec44c47358e5a1cd28b4c35d0e6d20264538808a2cf1ba4334873ea2cb04cc17f516387aa173a8b0c6a5056613741e28030a2bf02540ba47358e6a0cfa8aec419086d42ce20580808e6f1cb439b87390d4a42ca8adc77100c545663ce87d5910e1f52416c82d0fb3210c3ec5157896a13e28aac5d90c19454e356833ea2a3198c39f486790ce18a28a7c1331eb9226e37e874e8ec31d8444d513ba276207a8a6c4bf0a19452e35286b709c11d163918744a29301e403e81ba908b1bb43a147658eca211287fc06321fe0c528a3c1050281451636b84e0a287145427c51418982130c018513f8e5a0e143aa45118e5a0e143ab450b8a221aac285513d8ce21c8c376837f0e8144ee44788aaa2731c8c37486690e81174e2d985d2a26f16e433b83e30dfe179a89ac41921d1424e849873e8ed31da4430862890731d9441c5133913a20ca20dc41d083600c2254c4a9106544c60168174a25f0d8c32c8268a25b445c455512b8b7616f401851298dd615d439f5127915a1cfa892c6570e71448e44d889d10dd4486845886c8f67192488986810f66447e453886ca1d3196c874511d8cc61f7e39187408f7b0a2c3424763a20e2292224c5b30fbe1f8c3b087630f6a215443382870ba6112431447678ece1ef288dc5d122331edc88bc88f10ad44561188280a22708ac1458280a1234244314511190b221d4410510f8e8e4414140510d854a0caa885c231054a0cca39fc7230e7d442636b8732906320c4883c8a711311ee643a87b8a20b1ee443a88ac82770324063802500ea04ea0fbc04f03ed440e01d8103023d4406189806321ff1f5c3b8c86b0ee1175e1d683e683f3013c2eb81f885db00fc10b81c303cd0b8e17186a505d943f6027821903ed43ee44b879a8207040c08086b8a1f30ab419f50f7807a1b4c36a8126a1eb1ab435b8508a1e700f40b08080a1e3176420390dea1df070c0f250ed80a20ecc20c83e4a1d7086410b826888d311a41d983e4a1d31cb411c863ea1cf19dc20c863e8003003c00084d7077d437e02790dea1cb013c10d8080a1c703fc08f50e181fe058408f50df83f600bc1f450dd880a117425550db80a2101c04050d9871e3e7286bc5b90e561bec35c50d584ca02ba869c0ff05b6047a868c0af0162196c13440af807602ba431c39107364072349c6970d261a4431485d110c6227442a47a1912e1e82867c217009e070c0fd50cd809e08640fe47ff912a1ffa865c49f0101432619981ad0fbe22743ca50c786ee02fc0d450c5863a0c7c04050c38e461bb41c08746a183103404046158c2a186c34d832b217f21fc44787e0a17b03f409250bb914e1f7285cc723054a1bb419990a10e8112a63b088a88947128c03c84a88e6b1a9439a50b78e5a08e41ad8342a16b1c8c1bc867104621d14850832ea13316c4366864f213142ce318833ea1631ca432c86d706d21cd2857c2ad05d542b618d82e6a15705b419950a98da2429e3948736a14b04cc0d350a38d92194c1a8872ea13b1c8c85150978e4642743b48899212e1f7c3b088a921471d0c3a286870c261cba84bc32d0d16425a850c8a9213f22743ef509d8e461f74452832d0d221d0a84dc2a306551cee394873aa13307542e45097865e186c39750958e4619c41158741212718a44549091913a218a847c3ad08061b4c1e6508d8e4a05b4197508b914e2292304c6d70e75181e303807f0c11) (ReplayFast.packedGroup 6 0x72c0fb525b82060b4c08f5259877e1ff4031525790b6225292ac8950e0e494e40d8888a4a30c6c38e524f9f6a3ec42798f30a4831be403f807d00f21b4c25f91cf21b6102c920524d90b22252925c72306f60a8c3a3924990fa22a2923c30105c9491604a80c2a4871b4438c524189c6143c07e8138a47f1d84445507b88c241ea91ec4970b4948ee082923982ba04e291bc1b9218948d6114860aa4671afc2f6870890b7104c25a885510b644cc40888230a7a11540c984fc8f831f043b6523182c2047a3f3c37b0fce47fa917c2a3065948b60ea87c2a457025406452298206047a913cfb91f6a1c147d042958eda1f0414a51638c9a458a2d5c4970b55440e8819088a44b04d4911c78f0eb9488603d921f8c161c7290ec0950189486e0b68f8ca433039c06352178cf2226a90ac6570e65484e07881baa4230d74853520fa13e2202906c679241716043a752099d160624736520784224402902c21f03d1480e3688716a403089c30551f585360a6404051db820e04e28dfc02d0271467e0828138a3131b0428f8706852f1db43e08296a2f3142c28484c7027145de3688732a2c70ef42e0516184620cca88fc2270c1d446e37a91138cf21d3a887c0e5018d442e115886688f318d423c5009a012173483c5103a0861c1484250d9875a0fa2869c5170e0d1f0e36687c2a1a31c8c8c450c9856a4582224c673089142e63939176a1571c8c887509b8e4e4322453c04b23e91ece14587b2913b057c88146178076434230ac6170c29225e2d9911a912b1bbc8b1488f8e56447a446c7272155221e1ba90b8910b1c8c8ed44578b66115a441c6ab237d2206393909a90f716cc8cf48758e4e45e2273c03709cd21ce33391128277013409d486b86e2442a422c7231089049e01d812690a70584869484b87224362197c727065d17062d885c0822700d408945cf8b66173a0ecc03703b1076e01b81da83af00dc0eb43bf80720efa1e0c0390781029e01980a6814700cc05140a580660292054c033015104d60228134822f00d408b40c1808603020f9c04703e5046601a8118878700e41e141dd806e07720fac04703e9045601a811487b301241ec43db80920f6a1ebc04907ad0f7602483dc8e871c8c3a145d18b661742423c89d10951dd645387749037229c4294817914e206a009c86b00251fee43587fa8f4b21ac3d2477b90d61dea402c86b102d200e43588048eb7221c3ad47f9910e1fe23c8c8870f211e1e44387868fe7221c40147d18fe61f423e4c7f30f911ec63f987b08f331fcc3cc4823908e208a3cbc8470f2d219e43a8866909b21d44394843911e22323e2c88f0f892106447884c8fe31fc442047fd8fe21ff2417c7f1105d20663f88818900f1fc440347ef90861fba3e0c8430f811eae42187aa8f4f210c3d34759912e1d623fbc8970fed1fa644b87e88f5322543d4469b910a1a6a434c8830d352196440869a8eeb21ec34d462990d218a23b9c8650c51018e3ba80628edb1dcc031476b8eda018a3aec76b00c5004e3ae80128ebf1d7c009475b8eb6004a3acc75900251f9e3f387f311621d1a8ffc57306f605b419686990e460cbc31386910c421d1c4548833913a20cc29e432b8e4e0caa199c72706650cb6393832c86631c9c19847478e461d1a29ec7250a79170e2d885c28b8f16c42e345c58b6217122e4c5b10b910ece02883b2a3471b548d1489b8e56226a0fcc21903f147f610b81f68c131ca430445d780a2175a897c239225d451e0269146a24b1ca489251298cde44a287cc72d21f111a60288468a1df085c87750e1807a4382878c21d21e1438e01e90e283f7013c0fd41ff809e07fa1f4c05107d10fb602883ec87cf01441f343e580a20f921f5c05107d51d4e39587528ea31cac3a847558e561d523a7c72b0e9d1d5e395875683fb013c0fe41e5807e07921a3c72d068d02c601d80b0876f16ec1db4125807a0492090c03d0241047e01e811e8193012c06445e78b72179a85ec03d217904f6026813c828301340a0413f809a04fa063c04b018d030e02580c2818b012c06240b3807602ca05ac03b0169048e01e81228273013409c51fb807a049a2f2c5b90bc9178e2dc85e28bc316e42f045df8b72177a0f1c03f03c507a601f81e883cf00fc0f343cb80820f2a1e4c04107910f3e02083ce879b01041e643d180820f4219fc72d067d0d06396834086871cb41a143458e5a0d12851c72121451ce639487388e671ca439951df8e42477a010c03f0041423e020908ea3f309241228e30a3b70e0c2bc91daa3ef106421d51f58186025c04c863ea3e73dcc7cb81811d3947c680691ef8cfa40128f6cecd03023e428f5c5f1201947a628c8f5a8c7718ec11f823d0d72479e26284c7006147967d3904f0b3e414222bc6690ba10ece22b83b307cd478e35086a90e29478632781d50499477e39287231b314776028850aa3b719b43748746a3b3103c2418450a3af3af413c9000a3ab1be48df850ca3a31be47b5c6d30e311c7e36984e28e3b1c7434e871e9e574744570402180d200840f34e879d0e3cac0c98f6aa3a7007400f8174a3a32c1c2a28b24a39f1b4c38a51cd86360b8a8e5d08b109147261bc83711345471e495892706e224b28e2c5b30cda1bc48e251c386f2470a8e2c1f10ba1470e33887dd8e421f728e0c03d0082)) (q (ReplayFast.packedGroup 6 0x50562bf9276a827219c432541186ce0d7453182a314cd503e9a487dea81b160493b540b8b02446aa04c3d108161c52884d109242a29b4534854514e1501611181e8a7ef0a843ba5109a42a442485386410cb20d245218a7527ee298c0ea9405280f137426f86ab098648c438c540594ea500c1dc94010b92138442881110f920b3c1508a64a8071aec53a86c50d9a29f49fb8a62a8031aac260871527ff102c1e553fd87aa44a42ba88ad101e11329fdc16d02663c829fcc68b0d0e1aec8c982fb06021c629fbc367214d4fd63318647091e19fa9f9c22d06554fc62ad8a70a7df195c97f53c98cc61b842fa93c8a7db1b5c85353c9a7921f7a9f5c26904de0a6c0584327915244cc45587210692231446384af097e29bc53886eb0aea104c29e81672502299c193918f27d316c453a52818d6e4ef49408344a7cf15bc53852518bd217d49288a7aa7cb125c8ae50a587024292923c8ad1156468442185c30e12073492353e38d5a0b929ead3d511594f8615690af05ca058409053df908e21ba9b0d36111554f762fa85c327b21c229edc5f50b812ebe35e86c9175d4f66423888aa62f468498b53d78bd617029eac84d0d014f4e3768a64a7a31b241a6872ea79f448439f53cd8a8629c231dc72d0c754f2e2a18be0a793448433f525da38a07c442e87d105fd479e302925d0bcd04de0158025026e479a9e3c2c503ad4ce61f483e521da4ce29e2c109020e1ae29e1c08d01c2030a9e0c02b25214efe07b8116a5cb182c9728610887f10fc3178438a77b0acc11e8344a777044c18693b98fb21e2a9dbc3f1075604549ca83bea76b057c09053b382ba086c19053b188620f2a9d7c76b275b1e1408a53ab8c6218f421d53a98056009c0bd53a7a306029c12081e888ff101c2ec860a88f311e423f53a58cea1d5a9d1c59f21094e861df87fd0efd421e07984aca0134024843539f81da12aa9cec42f09594e6e20383eaa7331a7435584e0a72f18ac31a843aa72b1ff43c653938cfa42229c8c10706894e3e099933f1eb54c16317863d04d110d632c9304885f10bc21a863ea71b083401b80450292456a9c5c85910c94e2608586b8a70f03dc08a5385838e079a9c1c113001a028a9c0c0ff02414dfe9958114a6fb03e408a537b88ba140c1f25379811e02c29bbc09b02e94dd63d3878aa6e70eb41e640c1810a03029b8c08d01c203123a0d08b21761d029b7c68d0d2e4db63ef936ba1420caa9b4c21f03cd4d9e11081e4a6cb152456b50b3808242ca9b1d15b00c61e4c403813500220f5a6e1c035006e370a9b0c8430e1130ce36586cd0d7e30ca9afc4b50962353a9aec6bf0dc21c2444888892342422c2e086130fbd4d6e85f8880a6b31dd44445357a33617029aac69106554d4e2698114a6a3194c363872ea3cf479c286534f8dd244e4896887aa69b1ab435b850ca69708c414150d9880643629a4c84311554d1e0df81d6a68b0d7498d82390d4a0d129a1c2b506894d0607480b4a67f056c09f533d872240ba99dc0e3018d4ce633b863ea66f023c0ba53358ce21d1a999c1931d094cc636c8361055a1cec3188344a65f0a8496552d789624b5a996c64d25e94cae3bd8788a64f456c99353298dc21d0a993c82b0a514c96082813ca6470a8417d532184564afa98fccab0906329298ec6db0d714c6e32c931986d21cea855c67121554c5e0e685c2a62b19dc37f83e30bbd4c4e0ea86cd0b854c461c08844a61f189c199530d87061d0a984c38326114c2e1a68880a61319c43a2530786b64a2a982c6d90e75223e1c2835d2542223c39d53038fde1d7a980c0ef03754bfe36c83670e754bf61bb823111194bee0b68330a5f3075416452f78dea1c5297ac3bd0b9118ee156863b21f14bce209867308a94bc60f89152a5df1d9c31451db8da612fc37c91d10a1a1ae418f91daa5db18ec1a2529f8ea61d54356929ea5d7125c20c927b8cee49ea974c1771f1d4b9e37a8752a5cb1bdc2f352e38cd24b2c45590c2980719c460152e18dee4b5296fc6f925a94b7615086c925954b6e33790c2a5b31bd496a52d78266145c27c52b1854a4ac296ac6d506361c62969c13307aa13f2968c15902714b3e89691c4a59b1bfc2f0516d8de207c48e2916d05f14b2e2d986f1231d4b261568340a48301cc920510b8ce6442a963c23f06854b162f485e0a58708ac3b452c190861c2a95fc0bf0ce60a0a95ec7eb0f0e044a95dc2a522a54ae61d684e2a56f07c480051d9817e19cc8ec52b5a4ca13e2959c1eb0bcd450e09986f30962450a958c2a11835455e0999156a15b1b5485652af8c7a09b2956c1330de6455a955c413017e19cc22852a986e60a9419652a788321612952c21b03f94a8e03b807b0375223e3158631111d4a8634e86a50ea24a7e31b833ea53b0f2c26f529b897e138294cc3c509b94a5e03a84aca52b0ab41735293866e05da948c15b02714a3e3c2876aa51b0e14942528b84720cfa944c2ad0d714a1e04b80c8a50b08e493c5283847a4a0611f9140a4ff0244057527d83be09a293dc3e308ed49e61ac90f8a4ef1bec33a874ea4eb1b3c8c7513ba27613e2939c7f3102913de1e984f6a4e317a438a526f8bd20f4c2ef526d8ec61cba935c3ad07c949a6397916b0659499e05f8eb0a4cb208c4345263897e1372930c17f1e9d497e10e81f6a4bb) (ReplayFast.packedGroup 6 0x1ec09c49db80923b0c2818ecb1b7a36fc28393c51d92011c74e83e30bb250ec93b8ecd13b61c1491c8eb093b729042bd89da93ff011c74e80491d8627fc2ee8dbd1b7e43669e2814093ff3b240238e9d00923b0c86c8ebf2882433c8788e911d9a16fc4f589ff0a2e288a86fc07d00f6437aa20d0f12882057438e5441827a43c4015871d287f086c0fd543d81fa056409e543b8bb2177438a543980923b0c2c7859f0b2e3b14765840526f6140c016813d00ea4372a1ac15902ba396c1628eb0a8631b5c90a541983ce0bb411185e0a7e30acc11e833ea7cf179c92f85dea7b7196c13753cd8d7e4f6a98ec6f528594b060719244864f0c9c53c5257896a14f2926d2c11155482e09c850aa27f1bb43ef48958dfe18ea43dc5b90dfe20c625f931c8e934f3453e4569a4da1cfa288c5b311290c9e53888310aae1d24355832714fe14444188749064e29fc33c8a6b0ad229bc25f9430906321ec2e38a7d0e921aac35b84af064e29fc1c293070ea2290c31b8679068e49e4535816714c6104c29e8831214521ee539832727ce29fa3a4ca7127e229f4a17832714fe1d2493d8a768e934fc453e920b14f6506453786e514e20c9c53f86610be2495c3a4887b0be219842d986e50c8a22542a3885514da211ca1a943c8e930c9c53f8a71283229bc9058a7b0dca19842f8925727e229f489f87492499495e2d985570b0229ac1ea9256a65f16043aa520ba7e229f4538832714fe1bd4997841314d619e42a1920b14e550be2a18a72a65f0c9c53f86f5285a50bc538941914de12d4392832714fe500c31b865f0c6619e433a8a6b14ee15a42d986ef265e0a7c43e885528722252997c6f50e4a500c39686b9068a1b540b38a630a7a29949978834a85f0c9c53f86f527e229f4538941914de12d439294030e5a0e141ac835b0ea245c45318a430c6629dca17829f0d721b4ca18d41714d950be37785b30eea2264851541994e20c9c53f94190afe29cc9f3c54327cd50661938a7f0dfa1d4c193838514fd4fc6193942ea7cf223c53e527b870a45c292ac6650b6617c492a525182ba04fa926c645064e29fca0192770eaa4a7c53b8679069216cc2f88a6b0e5e4934450519d9142213433f487ba22629aa21cc38525cd0c9e538832710f64fc453985c714fa191433194030e5a50c439785470a920d245368a690832125c93d8a6f0dd615ac25a91b31156207c21c8a770b7219dc8748a432146298c156919d0d721bdc53d8a750b8e29f4322940324a2491a8cec8c5118e130c9408a6502ea04cc04a919d09f910e633193f114e6171c53e887b064e500c322943124f629bc8d988ad2342152453484970832151c536872f06922314463943b09ba10e42619337250149ee2e38a7d0a9229a424b84190afa4f9c93d884914ee422ca0c54318cc64fc45398899211646cc537887b064e22848d093e6a8470f8c37f8508a83315cc8b353e78afa171c53e86452806151c2a48a6d14d2106424b84bf24f6137453b83b927ae29d28d9c6eb23650c9e9f88a730b8e29f4322940314d64f9c538941714da12fc537912911520c9c3b0872e864f500c2a3832714d94f9e53593e714da4fc4a0c8a729aa71dbc6a953e7a7e229cc2e38a7d0c8a21ec9f3866309ba50fc53d86e10e7e22b48d09431284550fe9f88a730b8e29f4322887b27ce198c39684e109ba50fc53b85b90dee1ae40818a65055a1bb4918873f0e3622b42f491a1284550fe43d84dd27e229cc2e38a7d0c8a4f9c8b388ad234250eaa1ec4dd2877508ca1cc5eb14e9508e1dc94030b8229d29e9c5e90cfd21ee9e994230aae1a8c34e93f114e6171c53e943914da1b4c53d8a750bea50d49f38a6b14e215ac537850907a60f8c43d54358c8a500c42a8859108e1d8444894350e5d50e6a0b8a70a86f17d43835435a8061b4c36d8a7b14c629d42fa870928670b042e15423a7e229cc9e986630e7e500c455884314ca506453686d30db629ec5318a75060617d438454198b8e29f42a38a70a7e34f3453e93f114f648463689210a7e34f3453e85c714e60d744478a7f0dc2198ca0c93f10e7e22ac4219423286317d453a54238dc2171c53994030e0e147c3048a6ca833223c53f86630b8e29cca0186310c82195c32c8a69148629d424785f5279219fca119418a85f223c53f50e78b72439aa16c3850ea150ae1dc85c0a85322ac4218706a84f45bc45887dea84b4f642e1542386de49e2a0bc5470a7e29cca08c5c714f94d763bc80a28f7f035c14980a323061efa884d3d90e0d1cde38392530b9d171ea0891090da229ec36c8a630dae29b453a912514d20ef42e38a670e6e0dbc53c85f5111e29fc532830326b9171e88486d914c60a8c53a86d714da50448928a69077a1b4453d94170b62500c39c8659148629e40ea85f5284621242e35411a21229d42d886d114f61b6453186d714da500ca0b836906ba50445218a670c9e0754a1188490b8617d453c54238e4e500c3ba84b314e150863ef86210655507e3e28843231e0b2c266870aa83b1c2497dc84310e1442653c9109214d21ee43d8a76a21348545348647221229eca0183490e6619645218a750bea0d74533822d06ce298c15181d50b86212485d92fb14e1506e0ea88652342170aa0bc6e3282e29daa0cca6310e2075442085c2a82f1b943708a6f14fe))) (q (q (ReplayFast.packedGroup 6 0x5316071921ca987529457d54c1a6224294a5fc797115d52f6a528d4ea96f122ca5b54bb81d252e604780aea96f02fc76254a5a94a14fc2a18b06a4ab1bbc28b9254a96b19149e854b38d7a15a2a58c0ab013f08ec04f54af8462221aa56c65b015e10faa55c6ab0d461c52a54c54d1649529e1ba8aa2a94b2cc4a51c54715f94e1e0a29386a943140c09e549fa2b620ac295409387ca024c1f45389821a4e22a4ec4292937021406680a4a93310bc058549794822cfaa38c0e328e15256202846107c9524e2389370a33304548cc8528900f201c0315491886602c21e4d3af0ef213240528421079109c6206861084cf099c3188270a91f172c0fd548d8bb6149aa45c5d903f5462e8c581b4a91303a4058548781d202baa42c3ad08060f22a41c0d9084e0292a40c429014951fe04380a49a0f1bf42c18d06a8fb0fcc1eb547b84520202a3cc79b0369038604680e1016151de11190daa8eb19e43aa5473811e185aa38c017003e0202a37c015003a0202081c103024143968c190e4a7734ee408c546d88560292a35c3af079551a643e88550ba5519e00680a4a8cb047c87b810285a30b440f340938cee1782048c091012618fa416c52d105a0c52a31c40b07994ebe01a93aea8c300d40a883fd275d517e5618a91069a2ceaa2ec0e1015d119e01d80e90101116e22d84670c7d485e1df87f71001341e33c875699ff1af439744358b06485a1b5c36b086933b61d883ce99d733b467f8d070a9a153c6754ced99da33fa795cf2b08e651742a88ad4a8bb2bec239c5470a922b42235c46b08e618faa2dc0f9058a044a8aac07b00fa4552a2cc40b0c21515e3b687d90619515607c815109a6514e08a91990a4d514623883e4a89f009c06141db840606fc0ed544d88e24872a25c4bf0e3d200e401915b000a0f5aa24c40308e249aa860c0f32181511e0fd80270189511601c83fb22b5510e36c81e6a63319643509318a883170c423c84710a950ee06a80a8861f054c1875439812a44aa2eec5dd165137666e081511bb150d6161814f022537160aa814d1b894f2601f803b04dd4ece8ad87050fae0c529c1c0d524e7021c05147a1837e1e826d8c0d501ba36c2878c76f0ed61de4872c7852705380e97d86808663219c3f18330917722ec70150df8c864f2245dc5b91175284607f8124917722ec50890bd8be217d459a405382b2014a6ebc5bd0b5929062f685f11b39288e01280b0852f036c14b4a118b7227fe59f85ed166d27de11181e693eb375c26a8dd893d711949b849db9196233c040497b918a231c040496f88120f2a45dc5b911732ce45a385eb16811dc60b091fa8bbb2cac2f58b2c8b5b08840f345078d9a16fc16444ff80fa01ec30544db881a0f7e07984aa85c3198c37087de801301140048e6c85bf1dc429342dda4e6124a02bc8031055002602480471d863a7402b85d90bba0b7438a8009008e3a749d98eb11b7a36fc0248ec300ae177416e93c50bb23b341768e911d921c144bd9435058a047c72d42dd80923b0c0238e9d00ae1764766800905ba1b4c9d982ed1d623a4416f8ec880af011c74e80491d8636fc6de805703f600ac0e582e109fe437c09e42e180923b0c0238e9d00ae3b248678e9100120b7436993b31d620b7c76684070c190b7e36985ad0e0a3afc4bd84db058a396a02bc0471d3a433c7488ec9008e3a7410d8eb1043a3b3403d80090e0a1c744bd82c51cb6014e07e811e801301247618dbd1b7e0b7400486db0a0e4f1409c80471d3a36f46df80491d860b7436d800909fe072c03d89db03f500260238e9d00923b0c00482df02ba437c7588ec90bb21c14766400985ba0ae4264800900a60b7c08e80571cb6209c3c2811685bf0b7c16e86db008e3a740248ec31b7e36f4a1d405785ba1324029805702b63a2c76494390a590b7e16f80491d86100c03e82dd0db6138c25f84c302790b7e03e82dd0db601247618dbf1b7a03f416f8eb105a6290216fc2dd00fe01f403c86db11750b760248ec307be0b749b98ebe85bb0b7c72d83df00923b0c16e8ec90a063b2c27489ff008e3a7426a88b905c225bc4fa89eb05da3a442df82c51d9a3ac438993b293eb01342cb85951d163b140ad80f10102439410b8eb1058a3a42170c4d509d2002c004805300ae0ae436c811713ee1e243c687fb105e0efc2a7852685bf0f7c0248ec31d9227fc0238e9d217a0b8416f86d51d223ac49b98ebf0b5a3b3410e91548b5b1c142df8a2287bf012476182dd1d92140c76584e9008e3a7403f83df080e101420190cf03f63b347628ebf1d2200ac2ca85bf13d6135472d93b50b5a28424f5c00b00a6015c29383c10bb71fec41542dd85ba01f409f42dd9d92012476180471d3a43c476682dd027a05640ae8e5b1d621c7438284d313e90b764ff80491d8600b401580fd07d2396c2ed9441079a3afc26a89f513d61c142df8eb105ba3a42a20c0471d3a4ecc758870513ea13541e68ebe8bb7012476180471d3a176c34e86d5211e506475f8e9109aa16fc4f5543b827a00b49e285dd07d122ee0238e9d00923b0c6df8dbd117607ec01581cb148313fc09e48bb9d92011c74e80491d8601346df8dbd0bb21774a1d8ecd278a1c1409e88bb07be020227fc4ff0a0e1ae24ffc0471d3a01247618dbf1b7a27fc27f85070d724f140e589db03f6) (ReplayFast.packedGroup 6 0x1f403d86108d2319240ea85f527ba170c34891acab2f190c2fa867eab2b121433f55938cca17d432183bd090a56469e693dfa7be19faac7c623231d55162f095450bcd5636377918e8a2704a42894e038c8617d4701951cab171f8cac4c7b9109a0a0434081eb2589561e4208772ab0b16cc3719366ab0719d437d85e0ab0319e4ab4483ba3564afa41ac727106a20ec8c7916f0c4a0ccaa0fc6c1283d216e1ea885b0a2155fe317863d04dd55a620c9568aafb00fc01d8266a7b34f649e6557b82da2c92abcc1eb0bc1108e21186849f3700a47cd5577893e0f32688c6470c863442abac49723ed3e6e016817c9ec74e240be44cd899a1dd2791cf9b1ec6065c7914eb38caa219a741ce831e4e06847d24e639d663d1c0c78e629d67062c0c38eb2aae705849c0557184720ab41af8344aadf12cc2b884130a7955b60f89548aad717c43405569892e11f2ab3c5b30de207c4a7a53dd8c864f729f5d3eb011e09baab2c6430bea4f349ef8680aac71dd4424556181d602d2aafc62b0c6a10da1d7c3af079d55761dc8436aab7199c34055598dee1782898c0292261555e1fe955580c6206424955538dca145c38543e180a20f840185551890210faaa7c81b10d9553601480c4aa970acca8d8346aa931b8c33085f10ba2494c38455478c92093a9b3c725096621f292ac6c124a921a637985b307aa51a443482f5104613f2998c6d926364cc4a8d9366a7c31da443653178bea1afc32193d505c20a24456931704d14d9e15693e101fe42bc9b382e6a7c30ab49f081e500f6088409082e6aa8b101c308554384620a940f882f9050255063dc87ceaa7f3f641258e46a7c71a749f1527d846e49f2a9ed1a1109a170c1228680aa773ac49288e6caa7348ac0649537812e0d12a9ac1811d6d0566928813f02b20b9aa99c64b0d8a170a865c4a1219554c632185f5234221349e684250cfd2296397916b114954be1a78a4ea5df104c97792beaa5b08e4134552baa364ef2a94c5f52a4f4d8417051bb83e246eca8543318e4e0cc2a92c2290c214f56331864305c217d49ea55238dea1d42a7dc5ed238942e644c862129f51a3e2b9816d0e8a1d0c310861f0d1e42e2a90c40707c91d8e39787632621547e85187632611547636685f52a1106a6338857b017e06a43a353698cb64f6c9b4826caa37009c0158174aa33199c3388d62aa2f1ce4853862b0d3a1d42a0ed41d0d01545632786cd0bea54249ec93128e6b196411c8734aa2717d4a8954418c8617aca20950aaa270dfca84934905c154461a8822b0516428c8f087b18f62228a936d26d0fbd543e32286c90dc20b842fa88ad115622a48d088430ec2170c38482c10e5d54369e8916b2615542e2f591c4a7e70a8c1a593f2aa130c0c3738708a8d316cca3454fd8452079a416c15710594e76076939c88ff087423f4003808a000a976c72d25d943462d990d0a1931adc86454b38c8a53f28ccc1512331200e0248802a777053c9dd51e78d5a479a42dc57110b54b8e39192e2a84f1bb4a1345db87ea176a3c9c1570f254ff637094b28f3315e43cc50a58af2429209bc06f026d4b4607e92d0a6df19bc9fe525d8de2497230ec61d26dd4b5e37992d68fcf15cc3f3522180fa48823d9c6670f6554061529500a9ff19d4a7f513f8cc644fa9b1c14b26c553b611394eca9d31004a74517f809a45faa2dc14f28b5511e0729446a78f08349e355078ace4c429b2c54326c948ce3719232a3b315948ec54cb88ca48629d8c40d2761117e203845ea963103488f436186c2532a20ec41d29610b4611082d0a8b3088ca2c548b843a522a9a3c203268d4f3632193cc8a2319ac288537b880a4dea060c0cd01814b6e2bd92da88af1ba422b486b8e4e21aa093c15f024d214e01e885294cf0c9c533545d811a5172a82c15f270100260218008a6e7100c9b953a58df64e92a81c6570c1149ae201926a876710141d945d78806175a877c03f21dd509e1ba9427221954061168375065553fe37d93e6a9fb49b489f5105a20a4afaa29c15128a54aae2b892aaa9f742ec19546138c26186c9b640b3879600a405954f9843e078aa7bc40d044e18422edc14b075613cc1e085db0a5153d643e87cb05f152362cc948ca9e703b405a54f1880a11741f5536389e603ec09a405789de16549b180570a4d4d8e277844307ad1e4e382831280074d8c40180030f2604d2a77c04502961dbaa76c25d05394876073846524394d4e07c815126a553ae0ab876ea9d3055c382852c801700e43fc876f00160efaa5cc0eb2971539e0729244a9cb460ca4d47778eee06d2a71c77b107d538621084a4a18318ac31b8268813b089c860409b813a026c31f54df81e6089c14e54dd81e212b222fc5d508be0f9aa48c0ed2921536e01781e4a3fb070c8fe517f82b645faa46c3f909a21094a4683bea5131cb494454d981ca229aa6bc6d12429535637c88830a1134ce20283e69a5334cc69485711ae134ce2bb856d1a65534e26f84dd0db6438aa68c6670505533e63685811919533685386d10db22a5aa65d0f90db218c439d54c991621d123ccc7992149531e156835921591e663cc88b1218552b6a568436a97f52fca5254c18af25302a61c34f158144ae895908f075a1ae41598030a94b529458d54bfa94a52a4a6141a9a97e06a29ebc64327ad)) (q (ReplayFast.packedGroup 6 0x1f14128830305920dd4af08b8d2a3a2e3aaf0d60903aa355a486c3490dce0dd415295d52ba6210c8c987c504a20c0ca8482cb0e160bec07b840109da514a128c3490d82591c1ba86e7054a094448683652bc22e646c8941f845a5912486c25106921b041ba86e7054a57843609647283e30fa128c6c106920dd4373836906ce592c45482e1164224344848a9514b612cc1288b36ac970dd4152909f2b7654042598a52ac9319bc2b78746ac8f1b9ca3e45758cde15d43a3547d854a0dd4309872f28fa5292b22c663284d590e03b8075064158fe129825d0c7d58f6b1f963cac8343f41d3563fac7e56a4592538b8b664e2c8e2563f86ea0a941858b1ca95f19c4a5753d987024f62975c57d25d558f6b1e8547159558f6665963b8a8e2afa990c28b264158c637f850cac5f1a6c554561f817e4bca991c30326455296309926ca8fb226431090bb22191a6e34d947d294a0e1459947b38be207c43d954a58d821b9ca52561386ce578e36c90a6a94b2b0458d8b2914e61c9c15295e325f951f6a52963106ba1b9c34d836f0d822cb4b1d8b2905c20a7c15086430bea51f454755d78d82575a933c30324cd048e00f8122abe7041c0a055c5ac3655baac8c56d2c3d442636083bd221155e632c8738a7b358bc2bc881f2be5419e2fa95909b3f198ca594bf98cea1becabc4bad8bea54f234dc69b15512d6e2d981f106fa53d2520c62b272e10f420484aa8247019c091469b94821a6c44794a48d371a6c599473580ea0a7234dca41294a0d7439a8d9f165a1a6c5d68b5b2a2a2fe234dc6e71ae61a6c5944d9f94820d84a524d9d82c606ea6cdc3512b8935ce1bf95de94832aa456082a50dce58f436087011636584cb208d9f1b3a35cc8b885170c0e366c52093d920ce2154445963f2b49590658d8ac12c7a1c0459991710c0e2cb42fa906d06e2505ab09cb1b09662b04152963d0d822ccc37e9612ac7f0bbc386563dac622aa2b04d60905c151f636c9246a83f0c0c1ba82a50dc21c9cae9861d283d201e403947cac772cb4594830b86160b82b1cc22d284d58de0f887e123260be2b1ac4b3096235a2b19c3bd20b558c656086e10d82589458d562f8af24b5a937c40f0cfe49bc22655c38b66570a434c66b10d15686450889f10b2210cad082ef2b49570e2f895c2ac5b17c4b15c86b230e4712b14c35124d9589e20684a4899f133c8845351845a0d3c9a8916b065544262fa91092799331e2a38cc69d671c9c116840f1d6558962b9961eac474464143562183e25692b0fc373054a1c9c259816d2c3614f4311c6270c4642fc446561d860640c2b0dc373054a05b441a56198be2173ab0bc6e122a112a625491b2ac2b198c8d956138ea645c4539855716560ddc371958eac230f8c28555c38d8212c4ae1560f8c860a2c98987ad8f5a4782a44c08f29110b3e0ea9313109e0b3ab06c3830fbd506e1bd93f2a6db0a8c3708b6786f219c4118936c8d3717d43218663115a0aec4268b67175a0a2c34042bb8bea190c37086c10575132e14593d4857722b4455830b2342210c2e182bb0e110c2e2fa85b10dc21c8c36088ad1156468442184cb231d0a5637087230b6217d4a0d4251854608b437087230b62193c0ea88650d3646843d787c922de4c4c8f0825105920cac2fd85f901ae0c2c1bc8294ac1742ec424558f82da1c9c97e88350fc2563c29e56099152427c9f956078ce6103c3b455ad882656b2b02c7510ea619e42c256038c6e09b2b00c67127f9508684590bb284157fe45487612145115e2f68456a587104496145d38cd2174a8e1c34f045a194c8e155fd8bea366a9a8c34f26a157ee3218866a88f0864a2355f986ee5432afbc0e3018957d610c829cabe722ac42255f1a0a24154382902eabdf1bf435c55ed95ae0ef459455eb881211da175c03f007a0baaaf4c3e30dfe19dc9f355e78d5a1d5aaf2c2e123965672ab1c5791ad14bd6326956325e9578e25985b1217d578625995d58e465752addc727213e56eaaefc6710fbd577684582e0abb73ed47ad817f1f195766331864524d9575e2fa93cd09a21c1aae9c7e12ba5575630e869b231e45bcae9c8ab28411876312861caba345cc29e4d399a7215ec2b98d2a9a7336142b88d38ab9f198c9fe55cda0a2412c26a8efcab97331c2a38cd0814f021406680a6a94b1324a5255c9880e142a262c50d0a1613141f355c7a0a63adc0d08f48ab8b02fc75b55bbab7621f27b1c09b1ec50f861f093e6aaff55fc21e53f78dce4fda2efc6750bbd570e372935921a551a61ea9468ab831c1c26885c0ab7f01dc3065577887655dc21e55bd8802527aaddc6250d2e0caaadcc16d164d56de1ff876e9ea717ac7a955b58a8e2c9aad9c6f70bbd56c60238043050956be35286ad0e3556b6339886689971c1c26593ccab57013c02885e6aad71984ab5541f8dce0a84a0f55a98a8e2c82ad3c1f110e546168c28492ab4b19842f886e30ba1568e07c8112ab4317c43718708ab3f0dbc9d2556f82da55baacac1eb0f6556363328680ab0b16ccac6475f8f561d7a8d8c02d005e46c2411c8230fc9434e36090d2aaa71b04aa953d98d8256123e3c6c10f8e0b2c26984d727b21c3a3e3c6c10f8d224e33295948f8f1f1c3e491a111264f34268870eab3b0ef49e6417b811e05eaacdc0250241434e37290d2ab33) (ReplayFast.packedGroup 6 0x17d46ac5659957e595e2678aa685770aecb0b55d78dc2575ab2ac6630af21bac39f5387a6564e1aa3dc40d28f5594e76581871eb9593e3759150ac9b1b8439f563d881a48d2a5cc219039207da22ac80f08a91e8610187a084bf097ca5c5637827e04e437c93c4ab0b409c77884d5203d554e0af90e2aa970ad41a3552f8f12045a719c5ed03e238ca02bc3f500ad4f4e42693d2a82f03dc9d7532d8822219a347c37b0d1d4c4e11e954a8f2708543c9413780ce04da3d5c57d0f5515d63758574a61f1b2c99645d38dd2174a8b1c6cb22c534463228d10a5ef193c98942d18da64bda0e3c1c705a1491e35f9246a257014489551ad8c9e4c4c0ea91aca30f05349d750d3a35e461cb104dfd854a58dc8d74c45a3b220443f2483b8ea61d5434e862b0e75177e118883b2615154637d85de89ef08c441d91ae899f570c27b8727054a1b9c267855106061f1e54285451519154628b84b10d821f1a267c4f7099e311458b855115a5311626795c315164c3c1a4834b0e72196452844f78d821b9c15287272c7a12c428b84f706061f1eaa98dfd111513dea9795c3153258f428b84b10f8e570c36086e7054a1c9c8928349282e0dc48d795bb0fc220744459585231e434c2d885e909ee3112a0bd417175558f6a9784cf162e44941a4930f899e1b043738b0f0b624c3c1528727231e1f848d78a6e97470d2c5d155c3ab861324b098f2aab8758f4a97c547099e004cada8b0b2a5e133c58582a50e4e49dc58f95c3164158f626793ef162e58f4a97c5572a5d58f626793ef162e58f493b82a50e4e2d0cae18b48ac7b004c9f78b50aa5f145c25886c10dce0a94393952eac4b04cc7a7552fa5ae20746fecdfd10f9171e03e85c6a61f12c425984cf161513de37d92770bbe155c27b52fb86e60cca44dc2a506e605fc199469b909a588a32fc5f523fe4becb1145c780ea129a267c5c70f8e1b9c15287271642197c34d851f099e2c7232fc6fd0afe10d43a9889b24ee29c4574836f0cbe54bc58f45c78b8e14fc34d45c78a8e1f1c2bf86fd0d821b9c19184350ea605dc1b785c7261e2bd22e3c2a50dce12cc36087270b8e08c40b6888d1ba642fa3e3c0130f8e2c9ab11c665091619fa3e3c54700260a942a28b5116962b8c32b912525fe0d2459e8a9b0bea0c0c3e355e38bea2cf2ae2c1f12c4653eaacbc6750bc2177c0f583d3050e114c929c8110f75133e36084cf26b1462637385f12c42494c8c4552f817e588411881f12c4546be15291aea6b316c49ac91fea857004c593536784620caa987c4b32b894596332848b2b2d35ce1d683ca8b6b427c899930e8a77123c323868483b3198c33f4013854a1b9c0ec80130a762cec2da88ab14fa1c9c35f85b1231e52bc29a8b24921b150457045b5a2ca35cc2ad8bf68a7716d429d487f8bd250aa312c543164116de2a18a8c8b6b1b9c00983750a862c740b7c2e11156210c86f859923fd004e0b7816d0b6e1af4b2783751b3e0a94373816f0c8a0b84454876127a2004c45691a11156076439394af0b6a1b6c43f8a748b6b132419188c9119a16d4a2f45b782de004c264964f03b2247448c8b3b0b6b0dd417088ab108622b48d086e7054a1c9c2d886bf27aa54a486f93cd23fe463c06f8307060a0fec25a82de86af1b6c26e84e1078e24320b8c22d111905be00983752c9e0b844548761115a468445586e7054a1c9cb26864527a22a3436d887f1639004eb27952f2bc6004c2a38a6d2c9e578c1ba82e111520a9484f92fc8027076400986c1160d004e0ec962505720904583837505c222a433181d90dce0a9425993672baa247448c83570c4a16d42db87ed110e05c40b78012ac4b2a6436186e72c4a2c1aa97d64f03b21b9c191952f0d825894b1e552f86ea2c1c35e952f1b3d593eb27853b8d7a1b9c53c8b21166e16c432582a50e4e35cca5788ad0a7622aa987d30f0a7959460e189f6ac9f07645a455098772172229dd18f0a765422b26c1d91649578e0ec83232c7a2beaae9c6350879542639386710462219a43fc5b10d7e21fca1b430b8d8654220ecc1d927da0764ae9830b2bc60dd417088ab10862a24a8e8afe861707648928375054a0c2cb25cb1d2c8b151456c55d383b20dd437382a50e72429c32c86bb0db20944aea95d31f0214d459055d3864605daa1bd3cd077213728ffc6bf286d2e6635f8bac971b04cc6b7490d823a0202165c57d0b49094652d834b152907661a4890d2c8a2e34b2681d91732156cb25916483b30d241ba82a50dce574c42191930f8a2d9c12883030d86542416582c905f60be410481d90f164e1a0ecc1bf03b11a3e34791fe921b0d24b22890d171a59345cc816d171a24341a496452c9a2e641528375065a1a3e8b788b10d1d2e6661f8365173159361a49645171a0dd4a80916f11621a3c592564b9152427cb258a98907345bc45887e5107212d42b587470c3e14f2b25c3492a020d9452f56478a1a1bfc2eb56458dce1af4a3e490d8d862432b04c5f10a211eae25f942283b31eac3d381f3246607625c6c34906d20d9c5c686c32c892e361b3836906920dd415286e72ba61f14aea84af171a1b5cb2283032c120b2ab22ca45045a509c3318a94971b0d241b3836904a22e345b1822d284e198c618560982221382af0c48f21bd2e361b4834906ea0a9437395d31086)))) (q (q (q (ReplayFast.packedGroup 6 0xe142c192851715115e41b82a70db232bc22b8cda8dab20dc3d08487054e59cc8bd86d50db21a742bf87570e9e49dc3a9862b0c6e181c1b78c79176a2efc2fa84cf158a1ecc0f88b81201a0d9487581fc98f3121c2a384872ce6595c2438837054e1a742bf87572c7520de5e89673090e31e436c9673090e2f4441b4c7f9d623d0c0c38fa098f331fc267854718f131fe2a38cbc977f190c21a85b118a631b434c8c88906f20dc63f4bb59926133c66e47a18f422ed22d0c5a118d92ed624382a72ce61b645df84cf2bae2f3241bc4cf19891e863d09673090e597c24382a72ce61a745f58bb50afe133c3ab8bc48f43151c24346db808e1e8234cc727106d16862b2851f0bea1682243c6db090e1a6457e854315f532c632d957e990b12d40b6853c8d331b6c53686990d3a0a9c90686db15c921d61a7887518ef45ac8dc46998ce60a9c5e8967322f61b6c34e869906de0ddc3a99171197215fc56285f5196232cc371885a8d332f4436d8699157531be93b90888d3302fc33982a722f6121c32587212ce616c436d823118de49dc34c88378ae220da637d17b090e192c39085b10db6155c57d883782da104cb3a87e3106e0a5e14b92fc8d33352cae28c6e890f1b6436d8c770db21b6c5e88cbb054a2f9c1b896730dce08c4a5e82a722f61aec34e920d1a4a19cc05f95c51abe49dc2ab857f1a9e351c9af958e836315941bb816d082634840d887e3106e321214bc6990a7906c60d880bf0ce6104c1bb82310e4e16c43dc880f2cea1c3c95f82872556190c1028487052d34860b68413218e1e54899909f190b14f434c91608e6f1b941ea866b0e6d319e05f81332a752f46aeb82a78db60a9c5e88b088ecb181c82a47438cda173a387c5b10e8516863219623091621c443b884110861d942e085c30e1e16841dd820d036206cca2b41c18416090c0e081d697a31b641538bd116a12fce31e843697a30a9cada4533a47e33fa22bc6a30b06508a153c2a70ae60a9c2ab967322f61b64351845719122fdc2bc857b227a35bc69888ad28462164a7d8d8e88af115c15385572ce61b848bd86bb0d46192c2998bb50af215ec6778c7918ce22b445594232342210c64285ed2b8114ce8bd864b08ae0a9c2ab96730dc21aec35185790af60e045e88beb17ba508c5f985ed0a6644e25e8d67308ae0a9c2bd857922f6155c89e88ad10b253ec9b08b1f1a5e598c6b64bad80262a9a5c8c54716151cde2f6873688af0a9c36d84570ab62bea22bd673054e45ec36d8d2117222eb46a48c6f227a115c5e84bad8ae60a9a22bc8ad10b253ec22b8bac9a431b6c5364cef8ce258325f2ccb5002631c25e8c5730af634825d6c5731a952e462b985791a8527ce106953293df151c55347598a3e58ba3a1c64f22150a9e8bd9673054e1d643a1875b8db22d223acd3612c2d1d0eb3986e1054e1d648bd874326c256a23acc2a70a8e1a7e1c18381176914ce45688ab2342210cae044578afa598a20bc153036a456418643d980262aca154c54714a50a9eb3982a700261b6c55142a787b259cc154917b054e1b6c5bc8417069232e432596170cc617d445691a1109a4f34a99867f0d020ee421281cd09020a2464d93050cb610da20bd17b0c961b6c35d841687b30a9c36d83d91575105e3b18c4e87b359cc154917b0dc21b6c1a791b91132422ca53874285531b6436d9673054e32ec0098c76854f1b6c36c82a722f659cc154823906be4a141b78d612c2e198c98b88ad0cb654c467742a9854e59cc8bd86d50db21b6c5c8864f1ac23564b0b8663115a2134340828b17cd0a9eb39917b0dc21b6c1ac82a7250a08e41b78743115a0aa45f28663262e54c432d8bd0855345ecb3986e1054e4a141b7874311521d848dc9133115a2164ab88167047209041ac864b06461c8c2d886db0572105c1ec8afb06a623ac4778ae50fd60aa4ad643d9ace645ec32d93170db60f6463a81f108ad105e36c86db1e550f66b39917b0db61a7c32d931721ce3572154c627045e08cc29e84bb097a1d6a153c6db149e1b6436d8f2b0db62becb39917b0c965a1437086db05521cfc9fe82a711590aa6331867117c90a9e42c967322f6192c37087230b621b6c35d873f175a22ac6a88be513de27cc40f83830456425463a95ad0a66105420b94fb1a46463c6ae82a705524bac3ac8d451002455c099851b07b213f2a5ec6d90db652f227dc51909f54d263709617269247fab42c58f0db21b6ca5f5683960a14fc59156818dd62c52b3fc377065d51f61a7947cacfb0de43a2567b82ee4de411c826cacf308ac848567794f644f455853558e8a1d0c3109354aceb08c4ad64835906a14f2ac8c6f32b214c2645693088faf1e943eb451385fe0f4c28950bf8e460a9485f910cace759cc36a8b22a113181c84456738daa1b6c58285470daa1b645a656718cc61d12b37c28b29a14ad625885152569225e2f58896acdb08b41a788a4acd717ac28852b58e4e0a9409986f32569426e099909aacd31bbc42d566781e6129a68ec5451a395996376947ca2f745ec36d8afeacc71a8ca115661880e088c308565f8a9a58baaa2d1fd03c255123abc38524f218dc3ab565d86b20d02aebc38506b24a828bdd17b2bad596e337856f0e7d575e36c8b3aa6c322b445591a11086575a6b2c6e126c2585a6accd611aca) (ReplayFast.packedGroup 6 0x597e0d8803d007e2d1c009963b215e26dab1dc36506b224b247bc54711ed583e1509190abeb42ec845856706f64d52a3ec6ed28f953d63318680a82f190c340538b807a00fc9c55275808a505a85fc06f00da01c40399274a0231bb485f4fcf91b6004c4694e3f807600fc0208fcf1c7e091c8085225808a4892283c5072131289e51385f5147950ce2f88a188a671af416382c50a654e2e1b391cca32316c48c85265896a499495653438336064c79753339d12065c72f52bb807a01040d891850b41480634e86ab09c9461635b84e29deb3da49998f289c07564409993f89bcf10f421f8419095536f60a98ef49b6b236c26788d29b67092c4944db18c96194c49a497f933a25fc1818a3e8f5b4bdc1a587ac9b5f526c22291849b5b0394afa4d73880635ca149c279052536ae95d8afc9b530f645a64da79582216e2a18abe8b772afc2dd8ac110b61b5c2a18aca90b716ec560853f157516f6378938a8b7706c454185bd15961b4456485bb158516f6561869d0b7a2b34533920d157206c454186bb2c762aec3698abf158e15c42098ac90c9616c439086730bea31bc2bf8abd0dca12d442d8ac522e22a741b782a10606380ca7a8273282516f62de8ac90da22b2c3698da5ac762aea36ec5f50cc6192c37086dd22a116f62de8abb0dae2b2c56181b115062b1ca87838115391b7645693fd1aca4684a1945bd9586132438081b115061b742ddcac70bea1b6452492f7234222441858a9c811b0354067808d1b6236942dd8da72c1e48740c58db28b7703540468de71b6248046da80cf1b4a16f46d685bb1b5e17346d5804b268636a26d5cdfb0b7200fc50c85bf1b5536a606a808d019e36946d88da9299606146d9408d819e02346de45bb88c216eab2ec6ed054a0cca2ddc5b90b7634ca046c08d0196030a900c40d24010f5e1d583d69bcf036c6f35657a65651faa3cc3f722b5046608c878528f1593611490b2859f1b34167562387fa124c5158526ac1f05fc6d4560d954a004c55e4b9197222c5ab05c421079d43ce11490f29bf737ecaead5d51175419e32190668f7f081412482790f7d57ee54080131505575e46f89170026235aab7c5a32add22ee8f188baa82f0514a0b52018b724802a75c3f529d5575620586a90b721a8430392350e312d8660a8c29069e2d82ae1c54915d118ce3198750ab83168c90955ad8d661a84270559b82b64c92abfc0e9037555e60af81ba99872b1466183d5195955be0af9212a6cb566c057490da6ca24345985541804a4ed2a9dcb250a9e2b52a71c0e303751d6629387590a55533e04380d701455336061802502710c4618887d703ad1a6e2b1869a99bf1a04891888a8b7b16e42de821903f5312e54d8ba396a20d345664b6996d2337c5d18c4aa87f56e45664dc18de219b41b89542992f16e42de943e93eb2c245a8854d16651dc64fa8dc085b30b643b84c11992e30441a68c54a97b16e430354a994c22b341a78b50a94b4bdcb0593f2a8df51bc0574b6996d20d441a78c1e8a6714cc384547784f206aaa1cc6a90d421c62880c70522014f962a08d98a6df16e49b5c07900ee182a9b0c21f03c94d0e08294389aab355459753058456583a31dc1b105d618ea963c57f0ea53556b178d54a57758bc59749e3ac5e278a93ac35113b548fe2ce859b20fd47b62259076a313103c9b7517b8cde593234dc64b22ce17ac34d88aca2b319d437d95aaa2af47b47dc51398ca659e2885c03f28ed43ae26980a529c6154a863c02d07c942e610d81f693b327644eb80308ba7196c9f245138dd207c489e837f115a22ac42c91930a26174a20ac4150a7906a61c181a8a137038c1ced643073942561c0838317794226156965c9adb454caa082869abf0a9484d4d5982ba4c926a8c36727d9352e1ae93ec850b4634296427f850a188413f48378cda20da6a4c34f045a0de46a1c6710d0d34be112829c9a47194cb144cdb8cb20d8c39c4cbd86e64aea659c0c3248a4b1a41cc1811d710cce2b584b5107216d419988a90c421d1a649c6eb0af21d1a63cc68b0e5d314e25886eb2ba92f461a4834b29992efe3748746976b194cb364b8b896649d2508c5b12bf5267e118967e8fbb12d4ac746878fba1a1c345936a8d0f1f7c34387dc912b0dd489f488b8c8a1cba41bc371235e07c48d58280902f1914a8647a1836247f40fb821b05c91d6e11181e4847b0acc11e83468eaf3d240c38eb68e6f049450893428db30da4abc46d58c26529485c872e8b4306c401f803d05d1121e0d882ad05d6225222bc5e72cc21782153d16b26cd06c624384570a8e59cc24381b10a2e115c37286bb0b421c1c44488170ada455c4459133054e1b6434e8bd118a655bc29f8c6d299e444a2d0d17b2ce617d43ad445788ae59cc243962f0db252a222bc457054e1a749068ae888af121c8bd86bb2ce606c428b8737163e59cc24382a722e20e1455f95c3154d06c6b3984870daa597cb3984870daa58bc3d0917b0db2115c26785a118da133c4cd899f036232222d0c837086a0a9a22bd673090e1b54b178837054e45ec36c82b90d761a7422b8c53133e266c3ab8c930b06168222bc4572ce6121c36a962f0db2197e29f8d9088af59cc37384870daa1d64b1788370f420a9c8bd86d90d3a190c2fa86672312197c8ff8891109a1a0414584570eae)) (q (ReplayFast.packedGroup 6 0x428c44f87c5125e1b0c380806f007601c4190894305420c0c09982c9048e3852495c7cd002a01b406187dd02fa0a241458385135e1c04497806f003201c40fb832112560c0c1be8a12935f00ec01f91c892f71914afc47dd925e1b0c398897b12ca26ec1518377086a281450686e50ada1f724bdc7cd125e1c04037806d00e201cc190897b0c8a27ec18180190d8655b44c689b50df657a490689ab138226ba4fdc9432bf226024ebc645131b0dc4a8647cd93f626345a38731147a257c0be8441125e01bc0368015003201c406181f7132e0c8415083030dce284c1c289b7069a4c2c6fe87e10f9a275a509cea704f23fca4fdc95f06fa265a4c6d40b14261cc46d98a3c82fb24bc0be898d13f6257c1c28997136e0d3441b8a2f0df648345098db38a86282a4fdc17d125e2634462864513bf0dbca86838511b5263633c932f1a0e05f44c689df13f526360378017027a277c4aa8db51319277e01e80410a9a150c26f89de82fb19e4398817d1b66548c4bf4db38e622594497836f070a26744bf89bb05421bd488d8231086a155c5068a05096a223437981332b1e4fe43f0417d8e6228f4398896500de005c6d98583140a04f40be899d1b6b0df4b12417d8e62283400b8015070a26744dd817d27f536ce39889650cce19e43aa836f070a26744dd8a1524ee28da50ac6f12a85278e37a920d00e6006c49483e700de005c2bf920a9253006400d80731251271e9f981d521761f0a4e0c519208126ce32595f8926f132c4b585e90bda560c4ad4731ac2624bc398806f007e01c415c8937136627047eb82c5064240ba4e0c937057240524d9c93705721cc4037803d00e238fc77e49378e6242a249ad0191c7a092c7e4473186ce1cc2498c9e31429242e00c807103ee560a41bc231106d24064bb943291ef199cac548cb8d9a4be2398c34906d21cc44bc86f50da2223c46289011196236c45f82a30c9e07543e190bb235e234a471c231045a249a398d1c106d2242c398892f11ee01b401d804100e6379c471492f80de01cc036807113b5242e037806d00e201cc399865713b6238e036807311ee12b403886111216240447185f51225238e01d803f008224bc7ee8e2f1fc6109c471492f83aa24c449b892e91ef132c49189350dea26cc9068019003601cc33a88f6936724d437a86d100e201cc3058714926b2404037806d00e201cc4bd8913126a242c47685f50dae4fb46a8931b0692232c98288be926b24d44bcc4cb124525de2fa85ed145d24de1de91a6926b223c6da492d8032006c039940d125319d437d88f7a4ee15fc1f293e6899723dc494896d0996244a494c8bf118a24b449a892911ee2404115864f03aa42fc8c0492992f20a2c4944935925a232c0368071053a23dc01e803f126a3f2477882c5058e404c80c838906ba471c80e4935920201b4038829d007e441a265c92d11ee2314037806d007600fc038870113820c844d9829d09960d7449b8a1d126a25dc1458303201e3f0c1258e36926f231435f89c7126e0a2ca898928926f01c40378701064200ec01f8979126e07541818fcb049238a24e3c06d00e20a74462913d1156210c037870106420dfc37093d512f224dc18189c69367270400988c506fe23dc32c83692afa4f24144823912164f544d949c191ee3f3c1ae89c10cb2597a4e0cfcf11ee2314338892d0dc201c403987010c220d744e0806d053a265c4c8803b007e1afc32185f51f8e507471d9017058236ca4e0c99711ee0a244e088c5051624aa496c8f7118a19c401e803f06ce0dacb3082e3060246f437084cb132e264449586bf0c8617d4145941c899723141bf8013136e24b426589b2a37b23dc9c58912a15f06c48575181807e3f5c1ae88c50ce2240446d918106f20a8c3a08b670da21b7c3e15181918a236c9b68912a17f00ec01f91f8a02b01bc0388e3fa02a0c8471f5015807a00fc16082c31dd138fe01e803f1fa20b1c77b48f791ee246a5b3c2a316cd271e35f803f1c7e3f0c2df870893830da4abe496d8da24c6a49fc34d1a8523de8e089c111ee24fc4e3901523860a2c4b68980a02b271c49f947c938f231449f88d32382270447b8663007600fc1bf896d29660a241a48267125a004c8c0893893831b1c36289e892db270447b86450cc600ec020913d115a2134aa88684927f27044e39661117e25b449f8351237925b647b89c1138e598445f91c10c8a198c80a898712da1bb41bf91cca02b23dc4e089c7117e0a2ca25806d00e20a7401e8041217e3bbc26b9014a17f27044e39661217e22faa25d661069246f68e0944b129e25b436491bca89701bc036807100e61b1c4bd91bd91ee222c44c908b227a234a4e3c03b007e08e41ad93da938346f48e089c71381350e1bc8d42a3930d6c13348f791ee27c62a48a0a8abf1bac2af856891ef58a48e488f7007a01044f889cf12f224dc32d8a1d0c9659ccb3686e10dd62d1ca258a02ace7257c1bf8996acdb1b244af86712a1a49b44db83492cbf08e49e44d438462350ab14d1c9007a00fc49b8365132e0b8c18d965ea39358a4b3091c928fb25644a289430d8a51f28e4c6530e7a19c411588db2392598e1a78686ac53194c4cb86ed12be25e41bf8671239b1b24b145181807a00fc1a491cd2301598601e803f03620d6485749d78032275c50195e9145d) (ReplayFast.packedGroup 6 0x7ca28acb4d15be135e2a48b228997190c3228c9087830eac1f883c088c300cc066875c889f524426f444d88c20312224c0d501ba3932175d4f30162098c04842c98092148428a880684eb1cb4156887a84e701e4adf426b8dca19941ea85f10b9e2034226417d8da613820bcc665109a203c242926e827b210c8c986e706060c2c17c85e917f102f62618174817702ec9f28da08177153c599407383e23ff2038c6f9239d01be0d8835f05c901b632d823b015609aa020c777270500fe2478485195100f636885e90bd61c5437b8ac480771964133826d038a079a00dc4d709a23b9a00cc039084e0fe492c4015899602ec01e8015017a26f200ac015007a0a7c2d081b105d60e541c48071003207dc037801b017600ec01f807322e2183446982a5128a26e4b1d8ac50bda07c47198fbf048e3fb201ec06d059204f41a4803d0a8e05f44c5403d808200f400a81b105d61adc27288ec827b01b409e830100360b2426591b9113e226442190bb02f209cc9198275089224b44d1444980da006c16491b9113242ec139889f108604f41808071003207dc36291af0dce24dc384427592b646bc4c9427380de25848d7899882f301bc16491c1126215344c391af129d04f60368015007e00f4171836506920b2400d88e302f204f20bec06f099e244a0bcc015007e00f4171834900e200640fb806f0592006c36284cb00e60ddc4b5894312c2257c3089583237256844ad413d98ee0caa037c4cb12464b6400a406d8176236a00dc0bb11b60054265806f00da00f400c803f00e201cc4ac813d02f20d9400d81f713220b8c144837106020c6ca928a1d2b06199c50a8a18827b22fc09e801502fa0c6c8d1829f002a0b244ac899106e24d4495d89e882fb0b241a78959132246bc8b788a30e5e1af4510413d9b620b2205ec2a5134502eeb308014803700541b2957c802f04f4766401584e625e44978731007a00fc05d801722e205f400d801512ca252c4ad8645017a25843718f110a663fa200ac17d003201c44bc801722e207ec09e801482fb25e400b917100e201cc305413da0da09f4806401b92f2005c8b880bb04e6240400d80bd146617ac51040bd802e09d44bc401b939a17ac4e54015802e0054036813d018a3aec00c807112f2005c8b881fb002a01b409e80c5125e00f401f8e9b1d1e396413b82c7058a3a8c75a83951d5d005e00a806d027a0314398806f00e201cc00d8321002e02f44ee8a3f12fe02fc51386111d5d02f600b807100de25e400d8321017a0e1400a806d027a0314497817d134e499c4dc417d8176191400b80bd131a24ba00bc07100de25e400d8321125e02f4150801702720e141b780bb002a01b409e80c50e6225944b08baf128a1914181834d24d23ac40c98f42803724bc05e82a112f201bc00b8139070a0dbc05d801500da04f4062873100e6006c255817d12ca25344aa89450d921914245834d1eae49a40c98ec482fb25e41c280bb04e624bc398817d13a225ec4d2417d80da01cc09e801b095605f200dc0bd12f201bc00b8139070a0dbc05d813d1252278c00d91c10891006e09e807300360f9c038894d12b6254c1ea813312b2182c7a94449827a01cc00d83e7125e0a843988449158a27b451b8a010e4e4c2c25886f30fc2464450c4449802a01b409e80c50e6211244ee8a05017e0f540998e68889307c43788667125e0a8409e87210d92275c4d389a9135612c4a3440bd92f20e1405d892f0e6226744a1897b130102ee05d80bd132d02ee05d8a1d12f217a44858977168e09cc4e7827580760104a91862b2ba502f64af8979017617a44858a2f03e21bc43988a3d143a192c3908019002a005c09e801b13b224bc1b78385136e08c4224930a81771cc451e8a1d0b62006400a8017027a006c4ec895f12f224bc037807100e609d42c7892903f60f9c3058a2f089e2d1c05d8a030afe282c4cb83210ae207c41818ff481771b8c49786c90e4209cc00a806d027a031401e803b007e14441ea88591c923c1c7608fe111220afc05e80bb058a1c3443284b521d5113e4bc813d04ea24a4517807100e6182c00d83e70032005400b89d912be01b406289e314060f5405f8ec084eb04f403680730956010401d8273087e273a139c13d11ce09cc4af84850cca1cc44b28651081e01b4039813d0842129c4bc892f003200fc038844f0aae1f3413a88a1101e2134226867f07a617a42df855103f6256c2e68fbc8f9b010483842758ca21b24397842b04e916fe2df8958889f09cc4af848500da01cc09e8421094e25e400d927707ce113c8f69080889f0054036813d018a3b12139c2730e6227c451e427384e60b26398891a84e71214323806d00e604f421084a7125e00f401f80410e421b24139872f04ea10ac7ed82c71e0509d601e803b007e383c1638e2c84e712143238673081e01b4039813d0842129c4bc8015018a006403888a11132203c42686850cfe17a413a844f1b720f4cb03855104e607ec74b4275890a191c00c807104ea09e4b0381f71bc505f601d8041087d04f64bc88c5027a1f340be8289125e1cc4145891b0c8a0b2433c89df2a450b263228679059257e44dc42c9a63a26bc49c413d8f9a05f43ee813d05121cc44b2828b135e24ea09ec7dd125e05f4144806f002e24ac1c289af1a0e249c09e895306a2))) (q (q (ReplayFast.packedGroup 6 0x2e744478b9b0e4a16c45d0835d173e17d44768b892a062e4c259888916e523b6447835d173615149f68b9285d3223c1748d8d1036344c6a585451ab50ba61ae888f05d223b49f687391ace195c68e48ed85d20d7444788ed27da1ce46b186570a8a346a476c5f525ee2124392864f0b620d7444793ed0e72195c4b484b311da151463249698e4a33c45f4951925850ba64478d931b2e17d497b91a11122547464542bf80fa4a5a114c22304520ba215ec2bd057e3bea4b1c6690cc6300a4aec2250442099a4abc2e5055e07da12bc0f7286902460768257012252624a8c04526c60fd4911494981c65132211c647109a108c433494181b251fa47fc6e10ab61cfa406c34d101923d633191b32a6222b2475d483084e4e8231dc3590c7522f610a89f2916f0de499a48b5873e087c17248b38dda1be48e884bf00e20c042f482fb02524342442c6f70c06473a434c367152921463348bbe90370d74892474f8c561d3a3e4c15728ad1d0e20684ac8ddf0a2caad466b8e4a4cb22e7c6d30b8b1bd438c45758812129a02ec511225a44a202dc579026644ec3264005920a22f448c8911000a016c50d805d1452241416887210aea255c4f389fd0d8e12c437792d90e3a25d4180898f05422d6a02eca1b120a17a4514940b13aa01742bac95725be12ec4ba898f070a275c4d842cd854245b202ec9fd0cd6282202dc911120a0014166866913aa15d44c790c3115a216402d86c912ea0c6c38e85e9238a255a02dc6e90cd215d44c785c5218622ac40f91931412163c02e805b0b9e15f44fe84b5070204cc4a592e3054220b417e81f112ad173e5048549247a27222e2c547141115d62b98a08859b24440028905059a15bc50442cd94120b342a389e6859b17144c787210aea25d436482cc8aeb0c6c96f871d13fa17a433542cd85420b344fe84b5259621a44558574859b19a43748037006a474403883010bd20b348be85ce8b8b00e46fd83d307aa27f437c92df1412151c4f386d323a212fc038831f0a1e04e4b1b92d1005653f46e1405986021c72002c911000a24142e280588c9b15e486145c58a9223d202cc64d117a00dc01c899b00b21b344be831b0e3a17a42e2884910361d0a02cc64d007200dc2e488510f920164424881b0e3a17a43a1d1c512c5016601b803506020c6c4a4897c800b241445e8911000a258c51d864313b2212440d950b1335001644280050a8e23d2002c8eb007237ec32586c513a2212442088b510e221443e4881b211624140028059006e1d0c459895d1282242433085eb0de247447b5871d0b9e254437a860b12d2088c47f48b58da601f41e384dd09be1ac435592d528c91d0e01b80350e861c74180831b121222d445b894985420b32484c31f063a26d44e585ae8e872414336800500b200dc2f492350c1647148e88f6b044626544c486df0dea1d0c4d088ffac9e19fc02b8fe4910b252432589d11092206c8458905138a151c4df8985238a17a4168807113a622144e148bd922225b445e890906920d9c1ae88fe921324249f688f50a8a23aa484d4d711c123fe01a890911b2232447f85eb05460b3a4ecc037007217ac2e249d1806e00e436285c8939f03fc0b949cd81ae081487d94ce86af0b0c9dd4015802a0d5a1f0c01507c1272e00a90ca938300548bf49bd802a44aa04ec015013926ee00a92829373005494049b7802a4bb24dac015246d26be00a91f4935700548ba49a9802a432220dc0150835269e00a9140934b005486d4031802a00c2040c0150101268e5268a590cd6294a4cec249048a381a4ccce45048e3f5a444c30b11da22224cbc72b2bdd07f60fe92a5043a1c724c9c5b10d9a0a8443e49918d661aac35886a321b1262ea21873a930f48240cf818d1e6126060a584f3088a588a4bfc3731abd25e6072909a92ef158495a496b8cda57124b2c64f17310a56327829492c31c945c5495f86fa4bc2020c0d50081256e02494ea8c770ab431d49598e4244e2199c6eb066525561bb8d208db700dc36d4953ac5e2f924a7d5b516a10b3e32782ce8f5b08b43d6494d82b606ea335c66b2cd1252e2b692ac91b71afc46d4019803233b2005c1450015251607c9434889b039c22643d787e20f5a037c2ad00dd250e07280c289771bf496344158976105249dc1b1252924e60d8928885cb06c417242e783620b9a398c4bf0e6124de0228f5c92631becacb492f8e4a4bba496c1b1248d24ae1bb958e852b1b0c14a49298c8654f2493c3672661248e04d817482df1b840b7491b8c6a2902348c6c30d21244e33091ba82b306c40ac490b89d24e3a480c6cd235923b636193f691cf1afc9ee48e38dc2549a46dc6e12a51044e361951280331a8ca00400b81ee044a003c42700161de40528007001e0062469c0ff22bd23160d882ec917f22fc7d78fb7034a3a2a45fc8bf20d6063476548bf8322063c75e487786a22a6a406c761213e0a8c9e8861b0655201e25a84fd25e6203c41047dd8da21cea3e6d61723964f323e0c7c10a8627e23e0c9e10a9a283a3bbc4bf02f91d7e315862f08f50a4e10287c105251cc6028804d0df2143a23ac15502a61c2a236c47508da18fa174c1b105d11c360ae8139027e14149e24651a21e11d4a6c460d902221da2dfc0e70955168612494ce8a6700548624521802a51ea0f9c0470ebe) (ReplayFast.packedGroup 6 0x3094609837917512dae6518d1306f22f5a5b2d0a928624ffc016801906ce0d74368872914761bdc27f811f2731215e854836706ba0d244b6885696bf42a41b385e1150901ce25189fd155229cc0398b2a96bb0ff42964b5b81ca02025abc5870b0a19e4a914a419f1e41ac0c18fb6941b2b040b68b1a93cf279c5068d790ada361251ec349150221a45418a9b283e291242bc5e116be215c6094a3b87724ffc6fd91b08e83198c8d28740944f289c52b4a29971e30c463a8d570caa0dd45144741a7ea21b48458741112a08b45b644cd947628f426686f921520d9c1ae834912da1b445448a4f15762c0c32a82a314822c241bd8b53938e2bfa520c43514da2b941bb936723564c8251ed4d7147928fea0f8aa2947b1334854836706ba0d244b68ad1150a2adc525807123a20a8c2f4830112022b6251dc6f921520d9c394873100e24744920831f0a664dbca32877688f7106433b847a946f08c4a134a27a83e31ca42bca271845133651b94d721520d9c3e386f90da21c6418088570bd21334854835d06922a741508901158528dea6b84cd0df242a41a486d110ae17a438c8301146e0a8c480964a946f42a41b387c6945f4284b38421d809e087404044cd945e132437c90a906ba25b43688a49148e1c9c1518a37242a215c52585e90e320e2416c84bb14c20dd437684cc946f25b452a853f14a528ce15085bc945f42a41b3896d0da24854365cb5f0a8a2d92266c4c914ae50242d886cb077a458c77f9057099a2122514c1d527e6271c3f1916f0dbe4684458930f223a2c0a513cc250cc658e46044a219ae657ac1e84a1d8962404250dc6630ce22d724efc9df23a928669f68aba942b49c40ec49c785460d2c4e34a13856a05d2507c49d093602024efc6f90a16277c38a83e3246928362b99562941715145294a098ae628162bd8ae8940715ac2b78ae68a0f0d2c2834a01a7464202241c48f09062bc24fecb2d15ae12145754171854a05c24fdc37f14cd232e5938abf06ea2a9a427c8cb109e42624fcca5706962a424f8c07900fe0a724f6c6f9229900fe01f931f199d00fe01f8ca1091632624f4cf771f1619f47c8499d933a3a341238e0a93cf159c2b0855d1ae127860d18f2093bf1be4ae4871492eb0e041c18ba4911300e401b80331c5521ce4398cd3191e0dc45fe487390e62f1c1bf8c5090e70de41ba8bb68f7b1ef41be8377070631523dec7bd06e62e945a981d517711ef65e7838117611b361b7896d0d9a45a45ba46cd92da2dac1b88b568bc31b3445485e112da427c9f98a4a8bc31b3445685e105421ef462691a10da20d7439d8c61176618ac62e888912ea317a3dec96d16d517864b685e124222dd22f0c6cd0bc22b7445691a124222b144ba8ca28bc31b344559193115a468436886f70f7a329468682e906ba4bdc39d8c610bd218ac90185e1060207ac4ef47bd8c921bdc36688ad0da21ef465182e906ba198c39d862b17ae0a2c11595888f7b1bdc36688ab232622b43dc91a121161b4432792f7069217a439d92030c560c042f081eb10e61ef45d989df8dda0be23dec2e917811b3615c89df13c227a417489e713e21ef46538ca5194610d42d886cd193e327439284b513b231343798865234200f497b47bd8dee1b44151834b27e642ec3278d0d1a26444c2ab843527e61f943cb87e1103e42ec1a582a30da2192491689ed19f62f5c67981331296199c3de816d0b3e069a4f8c9e913be27e415189f093f30ba46528ac517820a2c1158c4d1226328a4f8c9e913be1b441a593f3217627c468c8d150dea19249168d0a93e3277c9f987e1232627a44f089f11a3610d45ec8cf512be31824f8c9df27e61f848c990bb069627a44f0864913f227c44f649f99a2627ce2f594a493e31b4437a8435245a33cc4af8bd693db0d2c3688c650dea48b462e49e793d20ba44ef8d0519421924151834b27e642ec5ea89e70516340c41b8c5a93cf1b4437b89e68c9f193c91649e993d227b43768c6118b2156cb3849ed93d2447467e855b261a2f624f4cd050cc6316c37687470ae633e24f0c9df13c233844f48c5b0dda592467c49e99a0a192436882e91a12328437a82a306964fcc85d89e7a45a34024f0c9df0da22784151834b27e642ec4f38ce50c9227a467486f5245a338a4f4cce50cc658e462b49e793be278456e848b0cca1ef453449e38b0a49da3dec64927e61f8c42687bc93c327844f182e91782329424593210f7620449558c9e93c719bc2b196710e8e1bb463049e199ca32644e182e893bf25b452547c5a7f224aa02cc5e900b1141e15194a527e617a43f187e10e3a46843e283010a0d0ade016802f056d277611693f3221a30324eccc4d0542304a4eacc170542313a4e9c5e9059d27462a08b9a93931b241a69664938b1b3c62949c38ace59c24dfcfd3205a0b1477c49b5855e07924d8cf57267e3eca4c7c2a5197a05b44c749a1817e39ea4cac5cb03e24a9474e922b0192031c7b9802500ea038c09c8f9702fe3ce24c7c5b50f9526260b6897e930b1ae4aea84dc92fb07ac89b49758bd64bda174cd4b124e352c40d82e9111e31046128545186925a635f88411086170c38481cd06020b92174d21105d123b647681f691131bdc8d087b925ee4b1444488ed8436087438b488983d607dc439836f27e10ba666d888f05d2)) (q (ReplayFast.packedGroup 6 0x2862169c2ad1b4a0ab456182ad05a62b2435e8a9d07aa2b3439089dd0d6e0a7c35285b10a5e2124a1b8ac68a5f1bb48458775108a14bc55f42d38d6e1ab435284e105a63daa51ec549157d201e18d8f6a88ab0f1401843d587aa0ab46d343d5855a1ab41ea920d15710f5653382ad158e0ab4157880724ee0ab454e8ac503e20abc0ff89dd053e0f5455e92df1592181c8f543d583e215dc1ea8454900f2a742ab857f157e2af405f86f30266201c1e983d529fe2b1251dc1f11d2528de6a88aba9453151c55d4a2794362aca50ecab31552286e2a18aa694171bac5524a0186e62ad24eec9dd13e70ddc1b98a6493bb0ab454e837d14cd27662c0947493ab0d3c116865318f20caa4e8c41b21d1271e0b6965c938b16a42d289a382c603c4290496d8a922b62458c22d2cc5215e3298d48909f08b41a794268f874b3c89e462781fe4cda22ac0bf0ce6454c6b687cf0c4e11523dec14b09e614aa08bc14901ee0b0c08b476988020854382949e800310941fc80d90926205440987f923060004a3641c5838a078a3a0c6a50d6e137239ac15102aa055c76d46d1806a43c2366d4db27fd193e071945108e25532253c0f3081a129a326c1c303f2013c20590ef2c7e106ca3545e1955e0c0c5a3450783024d0a15bc07b0e69006e15b801b0dea490a1e8c9a314a10ade1e890a906ba0adc36884cda42a00f455b42b78da248541e8896d056e282c52542b78a0e0a8c39386d1242a0f4436784cd056e2b8c58c8b3d077a12c42d8909910921dd43798ab4856f08b415b86490a0e1c9c368921507a2133433185e1161e2b4c2d881d5261e21243b484111615178637583d10962141c15187270da2485436785e115562a7c2d881d525e9178615b866321520d24a80916f11621932283c2b7099a42a41b3835d069225b454d8663150629145458a810dd654041ba916f11621d1c2b58a8c87a30adc4e88b0913a242a44b68a4f06ba2aec1a48a3e856f2abc854835d158e42a415b8868879f16c480842b7899a2c4c5a586f312da42a41a484cd13a20d741b392b1056e12c436783752b7622a41e78b3f0b662144808856b045a2e521e7c6f30d9e12c41ba86150dee296c1ba86d1138e2cda15bc6d1171e358ca80916f217622c415b8d5d0dee193c6ab42b786ea3514428856b1a9901ce25886f325a500f62a28abe803742a41c48301099a0d9c1ae834912da1b44399862b0c82195ca91801b095e1aac01e83cf00e60adc5668a83157a292454e8ac30e461b3c0ea82a10dd616c43ba87c2856f141c5238aab15020ef4151884e807b42a41b3896d13a21b443998657003633b435583890c56548c32084cd06ba0d2415b803d167a2aac5618a91161e0a944e2403dac6600f455b42b79512293c5a98aba807b2a144e38a4a805f2c0c2a28b20803742a41c486d10e6618aca9186570c5a0e5c18f831d060213341b3835d12da1ca401785e914761c4435c829f056e0f4400d803d147a295201ec6d10e66195c01e401ba1520d741b384cd063a0c7c1c483970da21ccc3159523005e1c44394862d0d720adc1e888730f7a006a1e8c7110c5616bc20692352b56283c1f291e6805f42a41c486d10e6618aca91865706ba1c5437b802f07a20f3c1e886d10e2a1bdc85483890da21ccc315952306020d9c1ae834912da01cc2f08857150517862838aaf155a291c5558a810bd60a8c480450786ea0a9459e8a610e822a6a1e8c6d10e2a1bdc85483890e6618aca9189d1060213341b3835d069225b41e885e11512293c55d850715fd17863668a91152a2a4c1de85e08d9b1b3442bca49153a2b0c1508741877a213a366c6cf0e82141c3668a5a8e83295c59e8aab166a2c3c11685b314391b3628383bd14b217862f5905887a31b44399865721520d9c1ae896d150a2b7455b8adb15b227cc525403d807a152c5af403d8b1e42a41c486d10e6618aca91831d06ce25b40f48657060227441ae834916120f442f086cd16f2275465b8cb9007a2402366ca290e82289a2f0cc31182e1d0461743d193a242a41b385e118410f3e54f8ae306ea2ada00dd0a907121b44399862b2a460c741b3896d03d2195c4e882d906ba1b345b58b6d079e075400d83d08f7b42a41c486d10e6618aca91854b00e50f4658494a719350f3e85483890da21ccc31595230cae0c041b3835d06921b345b58b6d109e0a8c4ec407393a242a41ae8b09294e2aea017d0a906ba274436887330cae0f3c3158389063a00bc0fd839707a210242d7896d2a460d9c0f4862f099a279c2c38a2100e6215c3de8fe680e721cc03949d1a1520d9ca1889d116e62d9400c871d02fa0e5c91885af005a25ba4e8c9dd13a21bd426690a916ae0e247b549dd93a21bd485486d10ea60e2438c49d193a213344f3858721520d740bb943120d63e3c1c68a0d1f6e27740bf8f5c93bb04fc15f8a0093a313344f3858721520d740bb89dd063e04fc4e849dd96ea1c724e8cf5d032a3e3a42bd0a906ba0d244b6885713ba27442a08a1b16f62d6451b8b6e93bb215c854835d1726150455f90a906ce0d244ee916f116259c45904b9390ae15045934b8b8dda1ba43758c7a96eb2dd45b286d124862e2635584dc96eb2d9436884dd0e2242a418f836716ca1ca4359946509bd28f61a48a3d12022ca25b9c6d1280d28ee3888a3a96db) (q (ReplayFast.packedGroup 6 0x381e1788ef69c0b0e2c1cc94e7117d37f60cd8e849bcf475c13b827b1d39378e6f18de7032a06647364de79cf6067c7904de39d7a3d3c0c98f869bab2bdc5798ab900262a826e1c3ab07e20f6a68dcdd502fe372a686cd0d1a36594a6dec105266d36e66dc8aeb0ae22c6a6dcc55d0aca2ba26dacdb5166615cc58d4db58aba159c593499981b226625f3c3f317cd36ce7318e829acf4a946b34c41829a3102283c1670a0d271e1ba89c697d3192c5f447bd87ea1ef26d8c5712c3d05c61b981708ddf192437749558ae225526d7c145277d288e0748a229b531604ac04bbf828a2efa6d0c15f2afd2ec60a68bb08d9b088c3664d938cce5622498c67312610a4e023829299d31afc9ac492f8ce624ba5f3c0d91b5d1b7636186dc8623083418843e18dfe0f824dec72d13792f8e19b83a4945f3e5c79c81871d390cb61bd832c942f33a4831432d945e0cb2503cd9317c64f2c5f349e594ba29240098a468f831f044f28a170a8e281a6cbc0f1095536163768a809aab3c3c6c290429a731b64a5f4953965e254c6aa45599a7215642b38af68ab315642b18b269b27364c29f854d17ed364e5f7854717f5363636987169b0b0b147f34d7981b2595a694d081272640a2300c3ff0c0124869ef85c291a32484468801311b12816aeb8924940734a45018a049ae3447489094f497a703842e9945c970b2e141458bd29adb19149fe42d585c60b541734d67a3fa07fc15782e49ac70cec1c34d5f843e106a6aed3cf0d09356e321864914ad115622a8a568837106c0f44d57804e072430b4d49a16e49fc1a14d459c36384c0cb8e249a43039c9224c9d9a4232740bf81851eb934867b78f31032e3eda511ca2327691d3e85387390d3a1d3a4e7c08f139d347618d83a69a37063c0c58e6c95cb2b9457a854715d1346606980df1d49344e0bb8c209a1b3cc47db81a11d152d7e0bb8b5e9a17035c06c90229a13411433e903c8a5f14bc5504cfd841a081c7e04c0399fa400a5e0cbc1180534160a681531ded3276790818b1f1d2d662838c9d16b1316e62d8f22992324e40bb47578eae3e9a639cc9118e52ee65dc8fb89a07389c2148fb29a03033c06a8e0c99fb0bcc7aa4cfb856600c2609cc131f6533e67d08f3105e63e5a67acb9115f133ce0a2814f1e8532466488eed05823b8a5e0c0db178133c632d826c99db051c0a98f4299d73d7c79e867d1ead33a633e906c99cb0bd4179903099c73d3c79c82ef1e85338618d82e499bf0b0c8184cdb83263e02669cec51f16064c7ab4cb7890a570a654c4b5125532966528f6f1e6206547d74ca79c7a394433e8e4c994b32947c381891e4132960c1926099473bc4788867d1e1532860c08ebc993718b48bb8f2a98bf3a1c62f818102fe399a610cc211936327264fd17719d5327673d81871e41326e0c0817f1cd9313652391c5148526d66268f768c0b181404044558bd6296221bc62d0c7210da20dc9b505cd0ede20d8455076d326611f8030936b26d4171490d921a54ec58d4c9198e60b1c1618fc298b7316c0c5817f1ee9323e5478b31069a2b02645cb4d15920d3454b40bd811e02f263dc15321fd31e601381e698ef0954131863e8c5f18bc95749fd8c56580a241c9fd0906122c56748b9a17a22e221dc65b08750cc6116833098eb190c35f942523fd31ce7e2900f058a3bba632cf3f205a0bd47f843b78062269c1db4c258d92222a5b2cb6501b630925b2cc2501be035c7114b5f96ca2d7a630c6a523092fce3188bf298bf39dc0c38f1c98bb03741ff8d5298af011462b444b889640d25afcef516be39bc0cf8f1298b73c540c28f3a98b305fc0c4818b1f092f5e04d80308f030844230c2c317ad030623087810181315e02480471e6d315602782190101314e7528f7703263cf2628d3251eed313e7ce8ea5030e3cf2626cf9d02fe3cf24c3c9871d7a3ebc0c38f4e8bef102c6b992e4800f109ca4180070ef217dc3fc83c2974b08545d24c418e6a36f2604cc09165d30d63a987510c56194232ec25d0cb923ae1fc88ea96b7012c5ad4c31832639525b2cb5f16ca06340c48e5c985f30bc84183f720ed30be1ff83f320f9309661280d501ba38e2612ce2101b23e62601cc031cfe03347104c238a62154a610cf6f1d16064c7984c139d8a061c7ab4c098be257f208cc14d0231300e06a80cf1c112ff62ce902297f3191435e8cde97d346e4362935697cb05247694bd99f163ecc0bf8f56976705345d94bd7829e4ee418a4bd580a2100c0404bcf86460d4a054c24901512f0606880d71c092efe07b813497733d7c0c38ecc976705440a28f2c9763051c0aa8ed0975f0124a3c4ba588024eca5d0c50302812e7e2a18b26916b0c5c45a4b9d87f20eac4754b9b9fee08148094b99838643f25c9c2c3058e3f325c7d39507812dee6d48aca96eb0854adb4b738fde0d4a5b7c5e115292db637f850e96d759c4b0b9094860f0c1c17d814b0e152d9678d8f69030e39d25afcb5f0332060c0ca8e5e96bf3bd40c0817f1cc9141e5ac850702fe06147354b5996b2141c9994b599cde3c4c0d08f6c96a74e1c0514ad99d4a11148104a3f841a08447e4499987f2001a49ac93523f2266250cc01316951dd62678ae48a5f2bbc8e28a6a87ab006c55842d585aa1a9485342d3855a0b4c56586a5242a2afc55b83670a8a) (ReplayFast.packedGroup 6 0x3982797c025028136ce4d384e0973736cc5cd4f2d84f23fda15ec2bd031a060c73d40b5a68202d4ab0964307493ca676981871cb5049601581249e4f03bc14e4f25a26e161a740c1e704cd39860a481571e59388e7118e611d02064c7924e61830205fc7304ce5a00233947a74f23a0a216648274f1d80fa01fc1904f1788c6365a78ac02703c5355e07795788933196c24c91f68c671bf4319899698f3099c63c80c299e7355c0fb4b6d87c62db2385c6e1281e1c2a5f2ccf317c93c4e01a80391e09319611c927e85df0bbc6328f4505e63fe2781cd01130a389a779c4bf18824ae428542838ce20a0a13ecde7203a3fbc13e8ea49dcb33948004edd8b2a409a178c3f507f641ba177cc6505e20bbc79a4ecf87560fc490b83da9ce7310494d4bb38a1a310435b89b68a1f12fc2874bb197622eca087c4c7056a043a5e9c43f2abe2f4cab44c418d3a1a8c28640af804e02ba5d9cbb31ce6052c7674a2b8e0a56f24acc9590bb209ca39acc410e6a28aa09bd14d026d28ae7cf814f02a63b72302c3fd092628ac78146038c0618125c9cb931dca0b047794d578386355a77fd3191dfd3c2e2ea867a9e0f0ff416f4137a3f604dc0924f0387fa14aa149c0d105253bfe11c865913fa18bc31f4efb82be48a277cc7230ce208ac8494ef78aae585a77ac58f121924863218920895312d42544eef92de1692760c5f11d813bb642686ee9dcf1bccb074ee3876a0fb276dd4df0e391a4e1dc93d6873b0a6c1ce45bd84561a4c2de4e0f8b623b6a127c649051608ac1274c758bea31d2510c5b31c1d0ebe1d78a208e0f1af43834edb8e4e0a8c367935a9da31b84aef48078dee201a766d54f2ad504f6150813c9d835884aa786ee9d7749e44dd89389d6b553c33f4eb38cee5562757c6ad0e313a9e2a48b1a9d47130494c4cc78bea4bda604d0511e9213c482941798c8e05e23b2cc090ec9016602c95668d671aa43594cb5998e32d274dd1b90e5e194c52b4479a6d6182c4d2840d08f139a637982a5231d38267598a5691030de47048880916f22dc35ad0a11cd1030635b86b48087010c060427b84f609f47f54c09965e3024a4b4a17942e40723a3cf67032e3c9a02dc74700b63eb2747c3191ed2068c7894e85a17259023dfc0850f7d39ce5d88bb31db939ae01a928f128936ce10382111fdd261668080cd1d15256620391550439197e32f89588d6b26ec1a346b38d421ad435989849ac308840f14d4d80fa01d425549599a9a35824a9c9530e8606547354339a77a0ce411f810f006120e67c788392051254e0cc87429073393c7879053208616864a2932b0b411d1e02d8e728e873ae47c281931e991cee26f840925391136226802929291c4e389818310711c4e7c2818d1cf1016e02d8c591e3e064478d471181e61d0a1bfc7130e221ae218cc197033a3ca215ecf6f1d1606647d7405b830605fc7a6404180821a8431686af0d6a1acc354873b130a52fa020ce850082006c15e8dab05d2006c597950300b50af600d8b2f12a6540c599805b961a2ca45968ad711ea2c6a020c9e71d1e161c74282bd23be2ccc5868b3116360c9c3388aa906fe1bac3a388a9096a52fc4dc8319287a2d64099805b27863c7c7978e171b9214dc0aa895900810c669cc89391652264c54742bd9d1e161c48682bd036254aca5f831901fe172404a91471a1917264d3929900610c660d884df127642bc27083c7062e0c644dd89a703ca26bc0478cf0857b243474785871d0a477ca958b33297e3a6c15e80ff00a605d49bb809526d23a1c6d942bd89be0ee45988b0d16360c9c5478b290dd612d4364864b261a16c445688ab2342463c15e85c89d37189c0478e8f2a5652fc486858709be0f14018810527863432743ce8716613a3e4f38e8516621c847478b329d2f22b48d085f5125a1adca1b4e938bea24b2747cb31161a2b045548b2d16362ca425a86eb054a593c2d886c524911d8e35e87629d1b2cc4a618a549d0f2a3c1a88a549d0b161c7194d5f84b6357a741c6d90e72195c72843b189be45141d8896e8a3f147c28c8af89cef03b473b94f293bb27741734e7f8026299273bd27f085d39ce7b681951e5d39a61bc91609ccf2b2c54c834b14bd38e61c0837b1539164e2c98e389c9327cc724425184a22b1a724ca6707063922731c6eb0dda2a9272fc6450c92297a42bc85714a121de5a8887714c1305e54a8b49069a2b1a5c5c0ed26f12de65c5873e96c7153460b8b63101a2de271dce3b0b32166c7d44e598116022443345938b22164c7d54ba582ae2e92728c9f1210d39261be8ab49c7f4b5435690ac982f0d3c1a88c169c7741842ce8faa9bff0d3c1a88a8287b32b2c1ec8b4c8e131afc3844ddb9bfe166c6ed44a98cc612a429e4e399f5a166c83249d5a13e1d844ea4237846e00c271bd23f1f6a16647d94e339c663edc2cd90849c6716442c98fb49c5338a45a74a19968e2b1c50c8aae876f02ac1db43d987b22d42717caa900262b02716ce5b04f23baa714ce2916113266087823d19320d1a714cacd099e2ad2712cf551ebe173479c4bd7a7523e6c0828bd69c473c5c73981871ec9388673682791e71386e37086c32a0e0c0c9264e15a2de532232fc54d0cbd384e57f8a4f03aa2a22707c7230dd249248b34e0b854a0a8c6064e09a14222da6a6c5431a99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e629f86990c92293a11ac01b0a822b7ca188234896f16c42fa886086ff0c0c55a42358a7e2c120f9ca6702d629fc0f9820394e20dfca1741f394fa006c600416b86fe29cc0b5843514d60c9c5338a79091607cc53d8f6d14e205dc0b685431f1629f4a1884a283e70dfc539801b0e9105ae0b58a7b06fe29cc537851914ca0dfc539856114ce0a943938327280629c40bb816d1b9e18e20e5cf8d03023b220b5ca6514de299c4f989770da605ac53b85b3039612d453841cb82661bcc53382a50e4e500c43e87cb03e505ae53789770da61bd453281330de60dfc539856114ce0a9439394030cea4fa40e585e707a605ac43e881d09f905aea018a6714ca27cc53789770cea4fa4379813314ea1b4c0e5955914f2190c27185e90b960a9446184b7097205ac0f9c2fb060217120b5c7cf0f96468484f85c3040606fc0f9823502d61aa2271c5e90da61bd437982a50e561c9c65e87cf0f96468443e85c1095e0ee427181610b89072e33a86f50de60a9439381eb197a1f2c43e84af21ae072c3b881f72916086c38d497794ca0dfc5398a67280629b49f4897686ff29c45318a6f0ada299c0b684b52822500c4ef8a6514da1524379961b14d214f41bf841314d5298e5338a7102da0c9c0bb8a6314fe1bf4906857f1bc229aa531ca6714e21a3c5339411069a298c96f8c019cfe29ea4abd1fd12ad2ffe329872e9487290c5904bbb963a1a3c5614a4396961a3c56348a592a62c643728b4e90eb428c8cd8cc688ef189c1a2437f86fe50c453e437f86fe29fc1bf8a71064610ee0b6837b02ee0e1c7c3437f94e2125c20c8679281616046d4847727860f4caba843b087e19041dc8a43045a0d3c1bf8b470d7a22945dd437f845a0d3c1bf8c0102da2fa443a85eb06de4e94602437f8d7a3a6c45088992342216485d93cd06fe2ffcacf908c846f08ec11b4c6798ce399a218c4311dbe39540cd8ed4886310c472b81811dad10c60c781851ca510b6218842d0c7d3d5ea7383a69a673d5c64e4951ab522c0a18cce391175016e02d8951063132266448d95099e332a262d179080a34cc8df84c4946715b42b88d1e80b30a8402c8a329f331b9c9914f858e1a1c6276dcedb074d026604c863e9b8b371455b4f758c8e195452d498b899e2aba428d1cb10a10d8e1b1952b0cb208e49a293eb131601dc10f967a8eeb2a843ba8ab89edb29b453384cf14c934ee58a8aa515f2133c55e4bdf98d634ec0f88bde9b8f590c5f144a7894e371a7b4c56d1f1d3d8eaee886c9eaf49146864f19804a48e2039cb1916122ad457b807316893bee8c48b1e97c72f8c1d3408d811a3bea78bc08d24513aee0468eba98ef023463b4e77811a39da5ebc08d17ad32460468c90986b023461a49d1811a2742326c08d0c99024604680908e1b02343864651811a1942175c08d05d511b6046846c9d5f0234b1f4997811a265a747c08d1ec53a2604691348137023404d4939811a24e222dc08d08b539be04694649c5f02349c44103811a040a235c08d08d520c604688309bff02349e24dfd811a4ce26fdc08d273910be046842e914f0234453489d811a2272491c08d124518fe046863e8d73023435c41d98c8a07626f7c08d0e5a476a6f0c5711f1d277e5338a6f2b222992288c9df16090b361be8303059901ce03991110a21377e06f95569bb707c45174dd7897251826e3c38f0e392eb65d68b229b8b2a7c0098ade93f70dd44fd4c9f8ae62c7a64dc6e10dda2ac264bc359127531b61c0913e98cf37fc524834d1489316655e834d151527368a3898686ff1b8c4e64161811a058492d837e981b0234396893924512f9660681f118752f4e15089009417280458c856d164d28062b985791615277e5518013157527363309618930b443c61047478e8e06140c58f188633016c18c8e8f18b23c6a4c0cc6d18520c0c69f49538dc25a024a8c1911d1d1c4e4a88713033a06440d28e6e8e2725443898f6d03323a224a8c95112a637f47b44953830a063c73a49518e263eb247dc6710fbe44f450548bb94022b32458c6630cde2bc23eec6a51d5d0af61b782bc8f93125c5e944a98ad612a23e0c16712a50566af981588ee3479cad946b38b463c5a24cc0ad09311abe1808be48633061418c40a181422612354c2a525f51a862b09142800f0fe400342c987e60b2231cc6f324c918b62748c66860f1b9c18345b99882277a290c033139910f60a58950886f034c4c043bb8ca622c2039c57700e5023604688ba83df38bc597408d811a52f2076c58d0b51023635086a90e3207bc033801f011a0e5c18d8dd7119e047c07641efa87202340b181ef01e214848f142d984221f220f7cdfb077210dc35786b3193503b66f78dc7058e3782046d4391eae37ec1dc86390d5e18b4359808d087a376c7ba408d8c5a023435786b305b21f740f780ed02c23d5c35486a10e2a1f0429041ef9eae37ec1dc86af0c5a1acc21b8c9e811b376c6e295ad1eae37ec01c85b915fa2ca447d8b2b0ee20eec046831b192e354c6eb8a8f155207bc0e98dde9eeb37ecaf68afc9bb313448cb4dc59b8a37623b8cdfb07721dc27b2c22305c93d5e35485b90d421c542d7963d0e313d4eab987189e8b007c03381209e7f05dc9bb90f89e771004a7742479c8e3f64123901c9e6f11942514f3597b20ff4aed4e6182a6) (ReplayFast.packedGroup 6 0xac5d093a918411a462dd8dfe8ce70e4ca7b83850b5e38dc5604661853619d493b872b08ba4374b33857f21da49ac63b8eaf1961086610c89568cb33b34b1046539796335c5a38cad017e225a31cc171070a2b2a306c13323d1174688780e5018611c401393e68b8f1464aed4123870a0e4c026804b009e45640918ac5128e376c4c14123871e0e2c1c2839306de183446b91590512048c0b582310b8e28d45a389131449171e035911f0462013c2e38a31143e07c42f6896b1f2a0604b1545c7803e007402588b902e6455a091c2a522b2013c025801b024628e44b386f103e219b411885c70f6e1ed48c9909f05fe458444d81931cf9048e0b5834d0dea1c04152804b046218e43788dc103e219b42e387b70f6a464c88b909f05fe17448b081490bd2085418a87171b1a1f4c0d887850246568c0bf8c308c734564483460d809a0e4c1c5804b0ead0b761f9842705ba0f5a304c35b2a5909363298bff0f6209322e3c3a1074e0dbc8da44f5809a4772275c4f509d63d6a276d07909da3d522decdff0281147e228880f26110b3e37c8718852b05b425985730b690a46151834b0d86198c37585f503aa1eb43488295059e31d449082110522375a271c0bf06fa28ea266d33b0b5d12e635e86e12bb1120e1c0910525b510e61c28b5708710d862fa86e106c20ab41b7892d05c103262b3837b069a57d440688991152427204cd287013203221d8c6f90da612fc35c4179803605e4174881b124e0ec45828af915a22bfc57d88f516050ec640d83b10a3d0f562a28aa68763206c00d83b115be0f3e2a28b228763206c1d88ad30a8a2c2a1d8c3b110361f1a1d8c5170d820c0c174916906de07cc338870a82f305e42dd84cd157505e600d8171064605e450c428795620f3c59c4179803605c41918e290a2205e46e28545175908d60098a8082f3006c0b883231c52449490a83490d764fbc3318d3b0a2212c4452837b19261f9c4548e0b2b7505c600d888f07aa07cc0bc84b902e208d41d896130db250c414343b1846a05c422084b902f20f5437d81f322e2223c00d87292c261b6414386d727da0e342d785c71e2e0ec2143c673046245c41b792770aae34ec05f84830c7217a4ac1893103d6120414385af0f6e06bc8c98955197a2a9a241cab113122c8a11ac171088205e44f183d482e312e40bc83d503e649dc2ab888f003605c4a068ae915ce2bcc5508775096a1b941528d5112561b0c5434171897205e400d8235168e2abc5968b130a32133c3b88b2102e2208c4a5423582f212e4447801b046a138c32c83690c1236ac2418d3b16462bec267885489c71f4425c4235897205e411a84e310c108d600d8b23046a2cba271c17909c61d2458685411615138e1ea86750df645c41b781f30972133c14586490462138c47b817089c707cc145824116361c9428c848f0842409c728907e897305e41ea86fb03e645c41b78675111e006c2dd8ac9158e2a7455e931b14921924145822b09722ae4a068ac1157e14646c98821129512e644785bb263629241ea8179157a2a740998ac700362b240f9917106de49dc2ab93210f6e464c40f8f9925ae28dc541417987aa07cc8b8836f24ee223c21a857f09c605e42dd8ac715722b0498d848b14924aac929932082f30f5493b857f086a05e43308af082f3138c1ea92770afe07cc0b68179155e2cb44358c45097105e6271816d07aa1bec0f992770afe155c33a801b09062aa46d5886b28621f8c0bc8ad689c70f5493b857f086a07cc8b8836f0aae223c00d8abf16462c845748aa7163608c405f84cf091624c439285e90c8e4764306889287ab0f5458f84e303e60f5421a8aef167e16f42418955165606bc314c57f0b51138e1ea85bd00362c4455684e30dae50c498d8adb163e296420884b50ada05b4ae8817087ab18a455785bd10ba18a42d9864907aa10d40f9883715411986575848315d10f561ea86290b7a1984430c88f15422a9442a8aa90b0205dc553816d1ed1215628c817724362a9a330c85d0c9219841ea85bd045a18a42d98727154a582442a909108262a9a1eac62907a9217631486d9148d20de34c8aa68fa329542418a528c5307cc31485bd054a006c1b887d1168e297498d836b0d762a5c45c8b39238a45b4a2088550582483a3e8c37103e208c433682a5099e1dc4b1695a50be21f3e42e925d0ece064c1434771960642c452d46298de216cc2de8727003608b40f9866d03e20dc43e787710caa20dc3d987d10c52104459047d186e20a943b387d122de0a1c17f819310d520de1b8822d168e0a2c4898b388f9f006ca1893ef0f9e2d1c54b828b069620da3e7c4cf16062a241a590d28ee307c456e8adf2b4a4464ad34749911e006c69d943115a51c9657d943115a916f64478ac5153a006c564874915761b0456385bb2636292432485f10cc2485455f8ab70e4a12cc20881f303e216f23a4c88f153a223c2dd931b14922b1c00d8ac90be24fb4b09834915062b0c1818bd28c7318e455584cf15fd18e631c84cf15025294523463995125294527451f954e151454f44e396822ab42678b008973006c5a38add2862262c5814483846a12e4a1883230b1e05dc27184350906128c0b68f8a89c70c8c0bb816d1f1a14642a08ad2897307cc36c8235064605dc0b68dd309721dd421a851f1f19)) (q (ReplayFast.packedGroup 6 0x360a14bc2a5197a257c0f58d8f0df6179a138c1cb02d2024c01f8125054a0e4c144836f02da09c414b8bed1aee35fc97e87e30f7219e41b78e331c6e1d2c22e8d7d0cce58b488a92b31af50a5e0b682a50de604cc2b684b50b6a1e543e5881d034e0bec4a582970b362cba14bc4b50ada1c0c28c892b17f509c61c9805884c704940e58093007e0a941b7881d03db427cabd9160839705a41c5839303964fb46d58e831c6d072e2c0874e82d305c41c281770726024c092803f07160a241b7957b039605ac152823102d245820e5c159130905a63f187e10f72464c95f8d271a7e30a405cc1331f31024e0498b2106de0e4c1c2838b071e00fc092809301720d340b48679086a29c4144864500b207b461e8c371872196409985190ac247a461d90851f6a451c37d85d1039507b60ac8b2302ee2c6c2e38b0a82d30d3453882310512443c59081ed04322c8c3228ae90012133c3338231017e4afc7588e8b1d3a1ed43b3830505e6427c43c8e6d10d6563434292d102d217f424691871cb507b6333864512e630f46138971017e4afc7588e8b0ece054c18288792b1a1a142ce8c5c81730e2c1c2839303da10d48878fa71d6e060405c41ed87160e4c7d381ed29ce3e040bf8f4901ca3cbc06141ed9f4e54d47c091470ead024e2a1809302d502e60bb8f80812700fc0b68125054a0e4c144836f046245843f187e10f7221348c98843257e024c322866729a256c488a86810d0a02e40f581ed03e217a41ff9583120a098c597805917bd098e35e83070a925552049c36f007e08c41448125054a05b48b087e30f724afc5a386e70d7a15240498d35086a35d42b68ca881270dbc01f823105120494152816d22c21f8c3dc92bf15e204941c7838b072650342c090cd012616ac0f88d14824b049450d8aa9072601641f38125007e0e3c1c5838506de16a43a6874b0afe16bc1f582890aae09c4079910f0e5616f413189f1056e537c62a95f12b060d3c5b894f10d8109c65de8c8718fa31ac118816d052d098e2de910f00120a64079898518fe1d5c9d48e8f1cc20d34742865b04ba098c13896670aea33f4444922707de3404a2b43eb807e0fac0924297896a0a5a1f5c1b115562a044d98a6484df196c13743e7824a0e3c1c583930e560f9c1f580590b521c742d782bf0e9a089c253849f0cb6182c33092e523fa52e4137c42f04dd0fae64085470b9e31c21f3c125007e0e3c1c5839306de163c39583e70e3a19e488d82271c6e116422e8edb0e2210347578c770cb64b94a5c826e87cf0a2496c871d09b638dc5db8c690bbe303a14bd2bf082620cc3da412582e22aca091c16d0ae2104c14b40598b0216a201fc385007e2a72021c4db1c6d00fe1c7838b070a0e4c1b7803f0036010c091812500b20afe76d85ae80b327c415f910f07be0f9c02c91d107d62d545be94b716ed0fae1f38cb523ca0d445b08b63174e1ed499043e797922dfc60d8d9b19550afe21a8059199e150c66440598dea0a2402c412582460adc01f801b0dea0e3c1c2839305120dbc5e68b8119ba1924115812519a20afc21a8cc50e321c7436985e907ce32ea15fc03f00360e141b7839302460adc66e8b810c922f34115812519a227c488783df296e32ba092cbcd0512502c8878caf0b5202fc2bf8ccb027e331449781331b6d048e021803f0dea048c1c7838b070a0e4c1b782bf1ed61c742d7809d081a049427f416590de1a0a092c5a90e1619840b2812529fd0afe00d82bf23a21c7421a84db157638dcae542bf80361bd414482bf00b31c6438e86bb0da617a455d8059198a153465f40598de604cc25883e719a22f1c60c8ccd0e42191415085b100b2264c4328ac5103a468493b85c10aae134427c43e78d422084426854d179a33643339416857f006c66e8ccf1982306c39086f30e321b4c65c8cd50d4212c44c9881c80874b6401fc639070a0e4c2a88ac5007e16a402140939f2e402c0c2818f1ee63d5c74e4043851238cc6678b2f178e191432c403f870a154456290cd07260e3c01f89f1056e447c0218435221e024c281919f057d024e4c28bb918fe28bc7cd85cd05e60f9c7aa4043870a0e4c1c78551219a1d2c01f89f10086447c15b8ac5027e33e4676809307d6539c9e194cb08e22d6c5ec95db1e6a112462b82010b3e26b46a943eb958a194c07986728127443c1ef86528087447c562857f0b021c2c88783eb0de100fe3a5874d070a15448668393071e010c2d78393070a0e3c091863906de1544866874d0e96010c14d8ac5007e024ca73910f018611c401281410c0e33e4712813302fe2f0c0f88f7281272b14329813f228e050403e802d223e024c15fc2bf2011194e5178cf9182607c42ce8bc6807f2b143958435221e00fc3298a2e807f443c56282890a06181c01f465383e22f1c2a18bc4807f402415f8bd70cb600fc32990830e0a40f215fd1f322ae17340f890390e0a2f2a021c29b158a1caca5894cb0ce64b4439a870b21ba010c21a8d4d0d2204e2021d009027e451c15f8d4d23e6455c9538441041217340f8840118ee3b0c0218e4a8e171cac2bf8691028119ce56286730afe1604a7886f18d822b145e58cc3195a07c405f8e948d8331fc5dc8705201119ce86e8c7f145e2ee42e68c028aa30e4c1c2838b071e49dc33a86fb0ba219cc2a895832c82) (ReplayFast.packedGroup 6 0x29e2c782f90002409c2d280391de2001c007901f20460ff40a58f770ef246342938265014d003e81183fd029604a4268948d0a4e003c1d58c53104e4084a4991831c7a342ca364007a0460ff40a58f7709d213cc81080fb1c7a342c0438429014a1dfc40c80a70926125480f844109a223ac00383a92a4240aa07dc4f3204204a4a498c52807300e407d4143ab0a13249b940fb80023ddc0a280fb05f2408c2c781150f121dec81385a507fa514c27484f32042029c80f8425128238f407494931a32050c13f40a7a892064c752400185f2408c09480a725823a9400081d31de100060f292c11d4a029c000901f05f2408c2c7950509b2409c2d286271c7a10a421b902124d6140410741e585f2408c9608d191d4a029c000901f008a163c22081e51de2409c31391d302960ff471e8033085210dcaaa90210402100c09241e585f2408c9608ea5014e04a40e9c14501ee0792053c4c92a0a3bc401cc4d3204d00061dc80a72b0a029c77880f7028a0be481181290b1e0a5c01c93c3000238f201cc12905f2408c0538ef1028a03dc14b82ff07f200e4022858f1a32124caaa8815102608043c387f91b5e0f0c1df82b903a6003c7e493a703ce38f40159336852f1104a628ea503cb074471e8143052d07469bf949c814f0be481182ff077201142c7815f2a0a03fcaa984c903620c1c81494d3204e498c31381772a3613040a5915f1c7a3a9468c84372042029c22083ed24f61632053c3f90072124caaa8815102608043fc91830786029c0e8824103ca3f22183c8d303423a9217fc421084e0beea448e3c85f3168c81481a1032e3a949608f7684cb13240a680891f3a54147bb8129032e314c814857d2a8257da107cc912aa506360448f9c829b4b4479e40c588ba49aa045c9e514c102260d780c5136a313c17c8f3d031640a490e9023031a02541328045029a37a46f28bfd1aa60bec0da820f1c7a1e6c3cf842923062014a1d80a509261254324808b0112563433293e0841f083c1048fc923fa3fba17dc0c5035e4f0c62742f980660b7e9e18e3c831b0ff481340c5818a40a40c781851d4a3ddc0829239012a06bc5f18172818b409c06281af05f63ddc16f859f20464874752818d203a48e494983a685bf409c17c84e90a0640849688ef1006a0c1c1fa8049029a0bfc26982de860f037406a80cf204638f44f58ea485ff0be428280c505fe404c5cd8215147e40ac46281390e32566217fc0c524710bee17c8503204213a40b4902707ea166ca2a42f982820316813814d004a04147bb81811d4a099406284652046167c17c813f00ea030a17cd02707fa110407e8ef101ea00b4274857d28a658bc26495852c161812062c1051eee060475280fd1de2009481380c500ea039c811859f07fa0afe09f84e928a9099606580dd018a1194811414d828e053479e8169a5a23bc20a1c15b1e7a3a940a190230b460684814414380f6163c0ad8f3d204e057c7788163028603a475282652042314ca44842102d109968138ef109a60ff468c803520263cf400482bf1f920be46d781170572406486a82651e290be61fe90130f121e348ad882f173608545ae902b0e02256215fc0f7271a0b14a9742979d4a189c7789489084203a479e8d190376163c81384d307fa10dc810827f828a03dc93a811504021e243c689a517aa1fec417902b203e0f0c2fd919684df09bc756903b088a40da137c26f1d52110c755426f888e112a131c1af04e1072e0ab876882d3134c21b41658cce17c475a9620824b06e40db80808127134c29340439d3a0bcc736403f871e010c2e7804300361bd401f8125054a0e3c1c9828906de024c0b2816b04624bf43f187e10f724afc0b494a3281618a42a38d1f14661bcc09984b50f8905a637a816915fa34dc21a8e031aed05a6a058d2528161bd438c86bb0c525644693416586de0e4c1c7803f024a010c049801b054a05a45fb8be117de1b1c3148beb0de612c4a058bdd00362fdc14492d90e3a16bc5d585e909020d345fa95bb0c2a19940b24169807e08c41b7838f024a010c049801b054a0a240b48d832816072c698416986de0e4c01f812500860e3c049826325b205a4a058afd1ad230e46c096350de60d34707416980860e3c38e82270dea4b64092803f07160e4c395828906de05a415f85a90b5e1d34253840d0c1619842f391fd297209ba131c289086a4b6431481699a5630e41a684f68127006c049816904c6153432f897b25b230b2138c59d1825098e00d87271b22353c1318d6f0de64d7c35092d9103a30fc4c98d8a84c7199c118801b051210d469880bf257e159424587bb0ece204443c84510c321a0c0f6c5e90e3905a62c7801b140d024e2c7801b0512281c152823125fa1f8c3dc92bf054a4bf43f0855d0dea150c29f8d25086a351c379813326be1f12021c17101260dbc1c9838507160e3c01f812502d205ac144843503da0a9411892fd0fc61f843dc9193257e18a469b826304e207c469e867500864b32138c2a5051207b497e87e1232608c43f187b9257e098c69f86e702da0bfc13f818702ee3d82131cd3f0dce07ac10c898105f107b61528bf71a6208c40e5d2bf03da1ed20b4c093007e049415281690cf2072c1388bf71ade36545c682630de655ec43587e12326257c14b8d8f07a649dca06855709f6))) (q (q (ReplayFast.packedGroup 6 0xbe626482f78a9a36aa17ac6bf16750b7e32d8dfc857f294c5538ec1163d0a9e5538549153d0a5e2bb826a850b1994207848508a109fe2bd866f017e147a132c2a50dda22da10ec7e3115a4d52107c50b188212fcb23926283df15848a741e59f423de40c2904283b710149cf41d384220854340418d9f5e32847c34189812e11b20bdc0e32af104ae00d8171166607bc00d8dab28622b5c36b931b14aa19540b88b33165e0d745548b2d165204ac1b08a8e82d33d1c0bf8fa482bb2d649688430829b4a4499f86fd1bfd051e153872e82870d641568ce082631044254412b8036545459740b38da6138426f94ab2c9a220a050c15b25a204e415882e681131a745c4401f971e0452005c0891d62002c75b839702623a2a005c067003e002c08f88cf0286396a005c06700d601a403280a128de09040448eb1009e3a740268e6d003e0ae446b82f51d7a0e3c1c880011d16036c0a380b31cb6002c3c58c210fde2f3c0bd40b38572019c035806900ca0284a37824101123ac40288ec3009e3a7416d80b30db63a42050c12b1d16019c00f80a1023e396c46781311d6e050e16380211d2104c60448eb1009a39b41c481891d79028609580891d6201340508389130d02860448eb106360ae40268e6d02563a2c0a38e0d0142013c74e8eb711ae245c17a82f71d7a0e3c00082050492230413381cd05b6240c72d88e721ca2e0a095c0891d62013c1cd83910002379c46340b387ea3b22044c04f009a010c46b4039840e0bcc912400f87fa055c3b6400394122c9c2b88af6800302247ce80b31e7a00040018c531eee065480e8391202605240cb902901c601148a4838d2af24f0c08490191de2409c71e90231a160b0c01a8ba507fa40ac7358b9b147e070c92f400381123e740598f3d000640a40d0800e800702247ce8003001f4b047524003807240840448f9d0002000c7788da12ade38f4811842917ce1664813400381123e740598f3d033e218c8098149203a0e3409584c9000600e48108111022a1e2400794890262108481190270b3210da098c08f089d003e3bd803501123e740598f3d029238f404280cd29362d4ca36800f0842090449a901f0d9a40aa095c0891f3a54147788001254652fcb0986d903d2409c7e484d31c25000e01c902101123e740598f3d000204ac07b812f02623bc4abc956f0196038c8118ea515b20fcc0cf800310c62e6c80991fd147d00e60448f9d01663cf400089491d4a050c07b8ef11b4255bc01c8e3c828702247ce80b31e7a2524752819f203a014400081431c7a03a46d094892976023c1c892a3071a3bc436c9013204e406416194bf017a113c00a90230b322a3a0a1c0891f3a252475281431de255bc01cc03301123e740598f3d008a067c43190130292408c066949d0ef22dd48159027007211fc5cd41438222050c0448f9d01663cf40a28001022a07443c490230ef603c4202845d29c2526a07ec0fd2471049e2ea846f2735042623285be8167056c05990230002484a07dc6f90e32423ca6a40b382b600040dd80b3071a40740038f7701c6066475240b3800e3ddc9688ef102b606bc000901901f6212c809814f128a1e0c3ff8139267e00ac27481090a064084813804907ea4a8c0dd91490196038c0598e6b07ba523c5cd410982b6001c7bb80012052066ca718ea481f70e7c80e9019000e3ddc0ad80011bd604e499f810702120d0407d86330e1a21cc76e902881f7407419285ba81673a94220844715b240a4a508503218d00e6066803323525272000c039204e05440008ef0807300e481340018002053201cc0011e7a00e40b440a7881a087201cc18d0072000479e804d0b1e029c4e2902b080202cc274945524763dda059c00124a23cf2053c0011e7a00e40ae858f0b46408c1fe80a7057e3dda053c5a32046000479e803909a63564053857d01f500e601c93531eee02cc0c640fba98a3462059c001000e3cf2053c0011e7a566c274815b020a163c2d194a10afa408ca628ad92c46108421482fa80bf1e7418482848073063480980391c7a134c2c7878d105e53a481587890f4a000479e815b01d2017c053840d1382087410082231fde3f2402382c5288a4d1c80f8241086602ca053c0011e7a056c2c7878d105e408c1fe809309d204fa02fd013007238f40008f3d09a6163c3c6882f0fe2017c04984e92b363ddc053902327863462053c58f0b4640a4611842101c2066c752403989a6163c3c6882f29d21fc43c487a50ef600e4053805f01aa03340498f9d1d4a13a42d1844d205213bc81040a7a05610340008f3d0b1e02247ce815b0b4603c44e08007043a40a41118f771fde14c47e48c2324e6155416281db0856092c5f440398f1a20bc3c4877b00023cf42c790230b5e0ff4214815b012625042748c50801f08545d74007820a4a42000c18d05f2408c0008d191a160b7a000c58f05f2000481385a500723bc4003800f203e408c1fe815f1eee029c81080fb099209940e981271c7a00cc0438be7014a3a943bc877f0096038c8c694ef10321ef410084950bfe42cc81541278992057c074812726ca0dac5c841d3884210a45118e3c81f7052c0948c5301f610a416f40fb87fa149c41391832c4611049b895f71c7a020c05240a785f200042d290230252029c6298471292657dc71e80832901) (ReplayFast.packedGroup 6 0xd9e0b8835d86ba006c1b383cf27da2c121b3c35d0b821214b0993ed214e1b640e985bb06ce27e42e443678e4e103c33286472b2612dc1168a4e86bb0d2400d85c1081e1994242817106ba0da41b385c70b922924541859f1585172620786650c8e1724332857b06f6437c30e8e09043917263938a6115362cf411685b12b0e331a2e3cac914ba2a5c5a78b390e4e08b450887e32835170e93185d70a1d1706ae18af50b861c042e08dd52b86074c57a45c1ab8605c457a4485996e121457a85c10b87006c57945c1890a2bd42e0873d0e02074c6ea45c1890a05c457b45bd82562cc22dace191c1a061c71345ab86363dac4038e3f0e3a4f8c044811d26d6088c1b5459d965e156e2a18b228a67150c529451f962607cc28f8b0d0ab62c542828b19157a16745738b0b281a05b4552962d1621147e28f85328ab7147c58b86450a0a2c6455e81f325b22a2c4c68aa48a0b2c4c2828a8b157a07cc1bc855b162e16ac1a4801b224a4fb458a8ad315f2579458745ab96ce006c4a9455b8a0a07cc55e864518b2350a282c1f3157a14142ad8857162d05e66a581788b3f1b0c2fa81d5124116762ce8b170a3f05c428f459d957a1914585856586ee104c2b8816d0d321a54344868d0d2e20d22adc73d06ca156c58a88a5154a583415681f313f62c3c47d86431d25156e5878aa500362c5c362855b028607cc0e6944125c22c422adc01b19ea0c6c2828b170d8a2af45528895115a46847b5880701121a4c58845558a66006c58a81d32c1915461bd83ba8a672c5c2a18b0a8a3f2c64282d60d00362c52280cb5109f7152459344f989f2130e0e984c289f3253c58444f780362a5a261cb09129e006c71444918bea2fe21b1c56d19090d862be942285c316f415dd2d12731090e26182b50d71074e00d835d05d2352c27d82bb15f60b841b0858f224a0d8c4938ad11866074c00d8b0483a715cc47a85f50c8616c4331961726921f346b288ad07f6055c8d0884d0cd6149c2e1867f29ea074c4158491048624cca22436185d2352c15d8afb003636ac27d82e12d06156c321866311fe17d49a488ad109a166433f42e19a962bfc15dc35d0036449415d82e11b12151468742e185760d7400d912506c6352c27d8b230a8a12cc1ae912500362e1c5ed828b05d2006c1ae91250ae62e1c2d88d5b17b60e0c115892f19ce0d7489282e900360b843768c6285c308ac174838306ba449400d930d215622b445581eb10b20b8468b950b18c50b861ae912505d21c8c00d913719ee318c7738927152d0aee1ae82e909f644941b18d5b09ee0d8417085730bea585c15d8545115a1b2c7768ba889ef0b841ae91252c890b8617484fb06ba44941b186630d3e13dc17084f919062fc4456828b04563b0424193d90f720a046c38d2d12fa35aa27dc35d224a352c5818b210a8a2b7227bc2e90d3e13da27cc01b172e295c5ca84f785c222b48d093d50512190c35f85f50b860734897835d224a352c57d959d170913d6a0d837b1c290066270801909bd13be0998a9c89db108477a407da87a050409f84df005a01f41e544eb87721f3226dc55d1f1d136625a856b144104de029813688ff1ad423f44a986f6270a09dcec5267604ec9158bd8894f1b0c3708d22890f18dc31880e781ce229a23fc6712cf911ee240908b1dee1692236c2392ae242bc31393da88cf1bdc442810b87e63daa038c6f9021601c222cc1b11d2d0586152832a821712fc36991d102c21dda005c00b021502ce00580b2824b002c0924451801618ea11bc00b046d112e00589a28893002c6d944478016180a222c00b1765110e0058eba8673002c19c40c180160302218c00b0b910ede00583b68083002c020442b80163262212c00b13a1100e00589c487f3002c50743f3801624221f6c00b21e50fae0058486802b002c00a43e78016272a1e6c00b08cd0276005809c8787002c4dd43bf801626e21b5c00b21650c9600589b685ab002c4d7419f801626aa0b7c00b1351020600589a68063002c018406b80160202034c00b0a65019e63293aa80cb467467f404f870a1d4a026c19f1e3d012e3318d5c807713ac2764039a0ba3d342799064804744cc92b4021829200e200ec2790001005e2f880168017002c48f8171003600741ae8a04803b0074005891f0046012c026806b27da44944788903079a23941de91d318bd0076005891f06d6019c032804f003a008c025806900d60e341c9839127da44944788f4512060f3405888e5077a0b5401d89db00422304639899d03aa38ac7ea87bf1f75014679285888017235c00583bf009a01448a788f280a313d4005c36b11ae080c0b78325124a243c33183bf06de1d14456885900a2012c00588e911f21524472849708f6240ca8589068017080c025800a82df0c94492890f06de23f41e1891702de240a1e1c32511fa153447887310b0d0efe19289250ae623e21b5c04b009a474c6f14325921e231c192891722b2241c2f8806900d6183c02788d703e24032192d159120e0194027806b064a23f446b820303e20dac46f931d0cf223a4255848b20090c9619288df06d71bd4033806500d201ac96a88d70406275c4ed4325a81623a40258327001702fc0054173a732137c6b985088217042c67d8172860f15ec2b88d9885ff1b84a1482e085f73ebc7c3818520d5)) (q (ReplayFast.packedGroup 6 0x4eba21cc033205e41440ab84c92b9a0f3ca2482b1290a3adc3b5842129c9024e2018f810066017c817905102ae01241fa809322b61e2496893531df9024e2018f81010e017c817805502b6084410a92d10562406482a8093013a413a201c00700a90fde02092131e45017e02f8eb700aa0e44824819907c3001c7c0405f80aa038c9e1894d25a239142d18efd209e4144214815109a6017c1d8857d2b363e02049d04b2b9a2e7202fc0551e3257da02acfa700aa166c8284055812649441fb904d01263e9c1f0902f02a641441e0840308e251242269371287a412cae6904f1c8a017c02a899888070fdc826905107823e9c04983e1001250f402f43f7812650f482883f51f4e012404983e124a2017a158d02f041a0ac202fd0511dfa134c7d3803502aa354c8178fa702aa06d402f811885630ac47eb4093a5a24144281904d1f4e0f842cd8efd20a20fd47d3815509d2024a1f0c0dd01aa033c8278e4513d63ada1e0c3fd075a4dec82740e1829613cc825905507ee00cc02280e12032100c1e085db0fea1ff43ff8dc307ae172c2e685f308823fec1f080628807011482a904b09e6052c070901907ee00cc20187ff104a14a4af885fb0eba03541cd8fa68807038480c83f70066370c1eb85cb0b9a17b42f784411ff64c9c1f0d447019a3ada070c3f70066035c109876b0eba4c9c3fb87ff078217b46e140db9be2037406d80cf209e406475b80e128ba196c12a845b26e10ac68178df1040e084410a8ffb20324154326802d05610f3e0248009289241321d9cefd006e073481791b705c60834a2d88cd251d0ac6b2894630c9a0ac408d82e6875b0fd41fd904d075a412a1d8cd7926f90d9e5568ab5148e19a41dd42d1a306217a0b9c4bf02e50a5e2d1810883930eb422f93b1291617640e483b30c7d024e4148092850b089c1b5417da54645240ad9471252105ae3a1812b8256066c0cb8e64825739d40d08f1a80db1b4c38691d08083010456081f30462090c14286fd0e5605f42de8b2d0c8a04ac0b58377052e3a3455486a90fc60b446d58b2f106258b415882af165619d46c9954507c20a24036890c85a3090c96c817c852f05ac0f980411582267c8b788a30b7a46e45944285961a2c6c2b684b5048605f40208ac10b7a4b645978aa90d7a1b94152892b03e5090e0f98041158216f45968b330462198c3908aa9112a52bc4568b1b165214dc508417d951e16f459680410256323c612889921762b0455492a902d72834020c04114aa09ac396812b02fa1be40b586d3097e0ec43bb824312720a7c0889231151e3a1c38d89d31651067e37c84bf0eee24e4029417d84d604ac0cf8991287a05f4a5f419f833e2bac586857715521bcc099826b16361614209828508722cca142cdc9008229542de8b2d0c8a3be40f9419f84d62aa4396812b121a52fc369819f03b62c344f3858705c2453a0edc6d30e5a1be425f83b10eee498c1218939181a014c91883c700f62db430595ae833f09ac33c931c8083076c0cf8b2b008216f41428b33250a2a3c98386b70d5a2aa415086c9025609ac58d890d297e13647448b0d03e6144c3bb846f00a6143a0edc19f00822cb41429307056a0d6c9f880fd15ae19ec212419f80824a1498382b50d6e1ab41ad93f1025609ac14b819f297e196c396823921ce4da405680ab076e076c4de94ac852f04ac48640418256243413582970dee16f459682851666010454781f30cc62aa4376836f0fbe22a43b08c25069208e439687210cb6439c57580bf0af62ca44c984af02d61b4c35c82b31ac64da42c48b1b278614d473c4297850a2ccc0f98aa9165617743e14041850a55c40b3812b04d62aa402094be850b0e1413586f515520d6c98e90b727e24a840f986790cea23b4575922b09c62caa135caa9165e1b9c2de8b2d0c8a09ac52a835b050a0ab4946928503e62ccc1b78b290cce3a4c3ef428584d629541ad85bd165e1af45968aa902562a3c18181f32ada2cac1428b330cea0e1494593f1056a10944864285965a2cbc0898b2884d707cc5548b2f165a36ac1458ec1165609ac1be827f16664f54594427f8df60e14221426b8b7a2cb45479511165107662f4959482d704aca5f4041966607cca578ac105a61cb41ac83b1161a53040d78040824721040d894370d6e25a207ec4850b82103c07e827f03e503f62428367024603f427d8b51169a2acc1c090df167503f61e7836702461404369842102d61ddc93186f923a235cc07e850e82d71b4c1b385c1090a191c0b58b17225246244568b43109a1bdc50a416b8b821524242816b0dee3bec585416b8a922c2c3699129115a213493881d88277173c20182d082470f3c09186f50da63dac395842125b20c7c78b80188247048c1b384d71699048e25b85570b82103c33284850c8e108409d84a30afe048c39081f3243202fc6dd82850a92202c585909104d608c458f927b157d048e091816a827705ac25b85c1090a048c2a78ea70afe02fc09d4123896e155c1b385c1081e121405f8285101644cc84f84ed0b7a15fc592829702461bec33a942d159513b61b384ec896f0d9c25b8421121912de1e785c1090a108425b81f3017e16a499d81b91d8a3b2c2ba85770112013c28f429796860a5c58b44b783e649dc37e8629036e4cec05f84c51d890f3e1b384211e55) (q (ReplayFast.packedGroup 6 0x15401a8eb700923d2402f8efd01ee051408a81930f123e043bd949b1c8a023ca5d844f1a71007e07080350126163c82880491e92017c77e80f7028a01141fa8055275e05cc07880c5209641440248f4909e60fd402f8efd01ee05148cc93b7003e10842fd962720a90386828805f1dfa134c01a804920a23d24073904d09e6110402f8efd01c21d5c07880f7028a01149d780c520960f5c9d6880081cf024c828845d052d038601a905100920fd4826845d2b8d00d68288093006a0a5a062c40903a100d6049858f20a200d41f783fd0212413a01ac09301ce4134070904f23ca4b04071905100923d24279805f1dfa051401a80451f024cec22093c31c8a03140e4807f08164154061802703be1d743ff81f701f60f720efc1df05610726062809320a2017c77e80491e92074407b8145006a011404393af03920ea416441d184020ac40b1806a839303dc0a28035008a53bc1e440e1a0a201247a4858f00be11949b881091c8a102420695cd01c1039e049858f01ce101408440e79e46024a062c0491e92017c77e81452096573421383b08127414402f8efd0126134c82880491e92017c77e80f7028a37c4a29811507fa0fec20083f5075a1e0c827904b20aa41349d8878f08be2efc0e48ffb05e640bc073844b0ead024e82880491e92017c77e80f7028a01142748c0909e6413402a81150f12024ca309445018a413a049c0491e92017c77e80f7028a015408a878d105e4144279904d181213a4030852d0e0207447d38093205e57c410389591ff5024e100809320aa077e109839b2031024e0b180491e92017c77e80f7028a112c203904f0c9e0f3404941d1835e41440248f4909e64134604875702fe11c49158f8080ab414402f805482970124ae340939d6e074472240638346412202fc05f00c6413c0a58f812ade024a0a5c063209e01247a481970326414ca658eb680c7017c0248f4900c63e040a580e303bd052e82883fd00923d240a580631f02120402f815f008a3c8c1028e45006610a406c947f0ef21dfc8c6876f1032080424a806b04161324293852d09e617fc826840720a9082e82883fd1c8a036421484811e46018c7c0947f0efe206424984411f02017c0248f49276a00940c995f71d6d08160318f8100923d249e181df83263ada031c05f2aa6541407f81b100c6391404794892976273c21881df08d9018e10280ff00be554c9228eb701a655e482883fd00923d240a5858f2a0a13240d882b900c6057c0228033085210dc82683b50416101c82a8f3f174a4cf2105c06b07ca08042209554840b017ca8295530362018c03c80cb01de038c07480011d6e39140198429099212040248f49008a4144791814b07fa10dc82683b507d20f9422082052aa9024e02f905300923d240d092c11d6d018e02f80630416554c0499504841701247a48f81041e082a14bc59120a5083e7c08063209641441fd80491e92052c274805f0782163c268852706d6209c72291830765082e0cb905280c7082c02480630a16414c828805f1e9216440cb8f812a0a27b410783e30ec9082e024806320a63d2410581971f01082e02f804900c6142c2d29505041e125c6b9406380923d24828814b09d2017c022836b1c8a00cc14b80630b1e168c82783fd01b23c1c29382b1104e0e6c8c180010766082c7c088531fad018e14b836b1c8a13a482880491e920f3c1f08f810326065475b806320910f8601980491e92052c02f80452aa655bc8278d5701b23c1c00082b104160b6c7eb43cf80be55bc791429789920a5c2c7805f2a0a0f067c0805f00923d240c9957901c63ada14bc05f099254147c0836b1c8a01247a4905109d2064c0ca8eb72092018c2be933a80c7017c14b803300923d240a580450eb20e4c1c8882f2996342c1588062852f0fbc1fe8297209d0ece04385a3209e10a406c80a486d701247a493c31d6e189c66d42058426081482a85d91ff50316062904a82e701243ab405f80923d247d3817320a23e9c02f859b0081017e024805f0b5e48743ab417382fe3e0202fc0491e923e9c0c5905280ab134c77e404980aa414c0248fa720a2165c02f804081b7035406d8e4481f717347fd405f809201542d44049a5a2015482980071f02012472293c303363ada024d33f09d2414402f904f07fa015482985951dfa001c7c080f928a657342648151006a03640b9947f084252148268049033a41241c8902f01f60ecc1588a2b1fae516482a41738ef2414402f904f07fa4cfc274805520a6165477e8151231a14ac0038f810f0e568c07c94532b9a00d40ad819d0336412475b839101c640bc8db95f106060dac8179051042e087c1118ffb00024154af8804701ae1004903405f80be03c44a6405f87c2015499f90530b1e414402f92d11df9024e0d8926280bf14c408884d326a62bec3c681730fe21084611405580be015472280cd01b2035c75b904f20321194887405580be01540ad83f72786168c75b80d3209d017e82880931c8a4b4477e84d308063e0477e80f900be40bc0ab83c1209a01241fa93af0422083480c8d5f1fad0f062018f8101f20154074805f205e055c0ad9493078200249d78201042a269482a409380be40bc828815708063e0402a815b0126413428183c1294250f401680f51dfa4dec82784390762109c82583cf0562) (ReplayFast.packedGroup 6 0x7cc549867903762a54545873d06fa07c409086f522361d442ab8a8d03a20e1454141d1896a263a090c37d152e06ac2f88121150506ee0dd81c9808205c40dfc5b7153106ee21a8a870dfa15fc54a81f3151a05c40278a99150619142b241ab953606ac93d8a9283572a0454d8a9705d20e1454c86bd064e3b04ab68a4506020d6c06d417395c203f45a440b3896202ca0a7c2f120e60fc483c40fb86da03ea0a6cf2d0001052e7ff901b04f23ae20a2c54f0081048615282310cda07c48e287cf2c5503de07b835681671c9c734407980f202ca06cc0d905b9045e1bd829481230cd40484057807e015a031c6a300c50426395814c81df1cb477f40db873e005c1d040d389fe11e2048c33d0671015e3958c348087011c2904039812239da01ac0431d61005e1c9810922e20e6402b803901de0e6c8a492a302e22ab401a8ab327e2036c10181fb19662ac4557911f002d00d6084803907260e6c07781bb02b655e41cc803500ae05c406980e713ba40c408b82c31e01045e07790311e9e40040a48207061a1f4c3c282572af23c02084c10900ae00e450e410983a6015c55a8e3900ae006c5588aab05124f5455740f9953a2acc1a78a4681cf2a74540834d15650386af18b4e80af015c0af80392601034e1c991712199015e1cc839b0726034c02b93f100ce43f46724067800e05ca02bc0d300ae00e41cc80ef07360e4c070801b03764a8c0ad8201036256640e88067152e337c17740e181a60e6c1c990310732007c0f980d300ae00e41cc839b072603e407082c31832307416180e7183e45c486692b71589039e16181af0dda541c2b388af0f2e042480080e705e607c499f81ab158a44dc05f8c1482130a240f591fd21fa42ac7ec802b037a08ac948854d278e3d3c9ba811681f3015c161814f03e6034c01c80ef072603e4084812123fa43f47ec802b037a08349488f4f04ae1e243c587a50fb24f1c18a824100262da2090c2c3029e4004073820703e2001c99f92911f0e00944a280c30f163af43ec83150026312489b80bf185504268b890cd200207c46238c430a862f9207cc0d307320e6c1c980e18432028407340dba5421712069c37d03e5015e02b803901de253202bc39300ae3c02033c01b05da06fa02bced30736381a01cc1f307260e6c07783990296015c01c93f121fa168c033800701f20e4c0a5803922d22acc04ec9ef1545019e8b4834300ce3caa01cc1450726077c069803902960e641cd8289013a305c06d871d0bd2038460884cb03e62acc540893f15390386625945f0dda190c6b840db8072052c0db91fb072638a4780906909a6144204ec01b0db2038202bc1b70072052c1cd839301b64b9c0848e4923f603bc38e809d050a269402b410981b60e6c113871c81b706dc01c814b23f60e641cd83930512072414c821f01b603eca8b8319024204220e4c5a5036e0f9c793814b0db23caa06dc1d307260e6494f93f1007203bc1cd81c929f2036c00f420587060df464a4201a6363c9a02bd0311e0241a482d905f20c6055c26a83ab00ae41aa073c0e71e9d074681890690e0a41b20a5c3930072052caa981b7023e03bc01280c300a6378a0a5c393029607440efc9d90976443c99f81771bc507461cd81d10e3a052c1cc93ed00720a2401a8c17028a517c64593d5189507460db80ef050a137a0a5c3990726052c8a5928a82973c9c1cc93ed007206dc1c9829903a203ec0a586b707860cfa0e8d553023e04041a080fa82970e6c113871d043e0a641cc93ed007203bc1c980fb0296007c06d81c9a97635220dfc121152d05ce1a082b52521052e95084e082432e4c4df4109952a2a5c54d93d5152103ee633801e807300e40db8399073604240a58393211203ec1cd8399007206dc07780a1063205ac061802502420b9c9a68145141641aa0a5c39301f60e6c1cc8039036e03bc3a9883b0eaa1ab49f1862b0c6a0b9c45a8121053a00b412d95771e5503ee1cd8399014200e40db80fb02134e0449d817681f70e640d8803901de0e6c1c98289211203ec08487190e3a1a9c9f194ed0ca2378a084c14503e6155c0d78e2919364c343388de3115a22bc05b933b0f721e5c2be934b035613bc28f40fb872627648878de2807306c41cc839b07264fb407d810902364b4401c85a30e82137479f82e50d62378c9e18651087e197201cc39b073203ec08492d102360e4c3a080890b4a3cfc45a83410ea604940a284050a16282c01c851e828b07cc4f9837d1539042663082e681f70e641cd80fb0207452c17340fb81de06dc142839b0e3a0e4c1dc83990512086496881f301f22abc55586672aca2ac207ccce306fa3b92073c2f32001038612890a70b7627e427c837b27aa2f4452e40db90ee036c0708a47148a29741c0961c81c30d444ba953e81b7297c55983812a7d034e1cc801e81a304e409f84c7020e265a066c3910e310316243845a81271a9c358850c80c71aac25f810280ab03e49dd4049840e06fc16084e70fae0c3200fc01f006a036c7d34035803e032c6f880351d6e034c06680d1209e391480c80490b4601548a486b280ab39dc1758255085d01260a58035a786007c72280d72032036482780491e9200d4829839300c500d623285a3229216fa00fc0931e4600d40248757003e413420280e10126163c07884a50842))))) (q (q (q (ReplayFast.packedGroup 6 0x4a44ab8872d0d4a02340e986b706860e449de80ef0cb602ac270860923fa079c95193c3003e169424b949115ca07cc05f8232801703bc074823928e6089c117807f00f6085c0f0957f2aa603bc9e19489011e001c07482392262002c19f838501de023c0ba810d2262196c11c94730e5a090400f80010b4a125ca48844f04663c4c01c867b2c620b7c501814f047508be07780e9047251cc1138627192e08bc01581e684a3440c6948b468477410c80586af052508ce75f8eb11d9200d472d84d50586302a117d33701dd089e0b1839104424a1419040ef846603bc133871d0446034c0a4d52b03cd036603b8e8081a703bc68e80ef063606c438c9571258203bca63950502be4b4413391fd0636078415c8227047233c44fe82410dee034c8a4921e81a7474426487010b1e1c740dc8125000a17dc88580d3081a0fbc501814904de40dc81d90331e82390481f84f301b10526117882d1eb2401c763902502920a4a117c211040e3faa077c233045e24ec11c82510d5a0d1467880ef074e5414898890d1dde0222117c23904a21ab41a2823304fe08e412886ad068a08cc1d3826705da4b04000826d044e33c407789fd047608bc9008f2a847703bc11d426d803e390c7fb82558f7e3ac2128c25504a208cc11c826704da09feaa983a684db1cdc9de8345077e079c352807b181909561288233044e08e467880ef13fa099c39681e112725514303890d074e057c03185a507f2280c881851484a3099c4fe823312760bb422b860704a208d48224251846624ec077822704ce0bb44fe8457047700ec11a8b6f1c9207cc11b8ab1169e1f0c5a0423786062acc55a950f155508d645c89ff168d08ce1338239038e0cfc1a283912476343469085a9042508bea2c8d730bc5089e4fe83852bce4a2a109ce3700810406870923102020d020e2c34321120712105cdc515c5080695e835283d724ec0efc2c30075072606f80d71c9901e696a80788277296c09d81eb033d04ee0ef81c914c204ec526940b0b0229741008a56827704ec0e48a610882067c6ad820b0df619d4a168a49041f15940f9420b88aa0f4209dc1df039229842bf8a5702762974100c5f518dd077e0cf81df0ae229320efc1c914c2067c2b6843514a107260cf857314b650c452f8e5f0cc6295c0e48a5d0dc2585c3e685f50dba4ff41dc803b06921d0449641c983be0104105820114ae50c452f86c514920724b328a468403296c396846700e2296422a8200841729340ef804114b6067c10588ad10b2119c52c84551899082eb0a916714a24bac52c42038a86067a100c05d14a1077e0ef819e83d701040efc5432862297a0e4c3490b56319a0cfc19f164a07240b88b26833f077c0f98a531642067c59181c9164e07ac1a78351157e00ec13f82be83d70a2c2488b1c83bf2c8433381f283932c84529819f1646198ca188b2503be07ac50081c90076428c45091a1198e2c720f5c6bd0cc61b84324873f0ad222b44b28b1c83bf2c9439e8a53157e232c1dd419f9642294c0f58b27033e077c5538b2118da2c9a0f5d431164a1b4c5908a530dea1c542f492d903e600ec1a893051639067e574866528622c940f5804108ce2c7c553884f157e067c585805d0bd62c720cfc6d30df2067c2e141eba8622c943248563163a1a6c0f58b1f06a21bdc96a803a83d7006c59286c50cca15a43768aa683bf2c74529801b164a1b1433188ad11521d8485191b900760d24494834f05a633842f485eb21de3acc58f41c984ea07cc5538b1f0f8617b458e411b86162ad2040c1b11d46196c0d8927d010208ec11b811b0891020632d927d04d209b40f080ab015a020400a403b80762a6c54680bd150e15bc0ed8a83037e072454481df150a2a540d58a9708ce2a4c5409167054a0dd445688ab10b2464c548966b11662a2a0efc1eb03be2a620e4ca8d0a8e1f1c54c81db150600ec54d94d7039106fe0df804083d713dc0d5c1ab03b707cc0ed81d315322a3410085471512152454280bd150e104c01d8a9b0e46596c456880f03d629143878a9083d708e41ad952b068a0ad49558db1084a12041e983b7272d076e0e98a9904020c8c0b38a9500762a6c54680bd150e15bc209866f0e4623244669151115a22a489987610a7a105454884bd237228443878353046608bc98140bd83d62a0c05e81d3153102f60df804103d62a0c54a803b1536198c54687230c8a080c2a48547150a2a2424b8a910b62076c54586eb0ad612d4b0a8569115a22ac1a4918f053e082c1dc85d317e610fc522834512ca02f4313871f152d082e01d8a9b152a2a340ed8a8b2c2a22b48d08203037e01042a38a890a922a1454893cd27ae2a5c2338a9283b706fc0208a8d0a8e2a242a48a85152207ac5418a9500762a6c2be81db0f922a5c1dc85730f99080e3628a90840300ec6c28a9a837f07ac54181d3037d07ae191803b153610ec54641df8a922a320e4c235152d06ee2a18040835700ecafd8a9a82430a34147915a80f33dac18f83f31cde01e201dc17115321c840908a8703762a54545873d03921a7436f86f50df62a5c0d58a811526582492a86bd150616cc42c8a89054a219415d8ee30075072654a8171153219140908a870e7a07cc05f8a8d0aca151c5418a89035650b47b58a810cea2654549412195020484a0681c88243) (ReplayFast.packedGroup 6 0x36c1ac81be86db0d7437a82cb0a321584842436b870a4c1a1b4d28724560d1a1aec35d0dfa1ab41c2930714a10d8e37a826a82cb17c4322962102ca216444885990e0d0d7637a86fd162a1bec37e8b110dfa2a9437e81f31d822c4a08dc11b169d0d5e1a1804086970d9455a8667159a08c40708b4f04fe192c2d88721054a0dc471481230fc21dcc8b08537164d0c1635e86ed05fe238c1008d71060a055c2cc8dde83273e3c7ae81931d950d0e5cf827e823316bc20691ce80c3018416184610a4a0462101c041040608f21a0c71908961c520b4c74702d23dfa0eac72125b9006e00d81d4846f006c11b40fb803603ea19fc01b295103e600d80f881cf006c0734173803605ca17ac01b05e90cf600d8a268677006c1ec43398036319a19bc01b19110cd600d88768663006c625432180362dea18bc01b1a210c3600d8c168617006c57243078036243217dc01b19150bc600d85148177006c05d42ef80362e8a176c01b13e90bae00d957a85d3006c8ef42df80363caa16ec01b12310b6e00d899a8597006c5a642c980362c92163c01b14bd0afe00d8ab2857b006c58b42bb80362b2a158c01b160d0a5e00d8b42852b006c57a429380362b82148c01b16910a1e00d891c850b006c646427f80362d4213ec01b1b4509ee00d8b3a8317351413d8185031509ee70b817f1c3909de06b919484df0ad4018419185f629040c8819d1edd060e0c1871300b609bc13b81b102b203446838075018d060e0c1827b032206747b3427b9f4606147bd426f80361c4c02d827725ce25e465980c704de319a13bce490b52164c0204183a08e3dfc0c18fa484df341c0ac8141073a09b601280c284cb15fc21a92770dfa06dc26285a4848f4864266423f8b822b3a11ec01b297d08ee047833701dd08ce0178a4a818b031490c422f964e09945534125847a04941a34229930e48ac65241d9a26e076498a422784561ebc211824e84370dd4a8090a1108902267b5871d10fe022210bc0e31bc508063318f630cfd07561838d310ae635020e9c86b22e6495a0bcc35b0b5205c600b800a81e3125c1654007800e16a2035c40d01e201aa0b5c5f5155504ee15283730275052e40687cb1f3104ee25a862306c612d4b0d412f8c962cda032c64500c902f6097814a809b1f040b5804d1cf10036006935c8037080400d8657017a4bfc0d540bd83e608040b886e102760d245b380bd003504ee892801b83a6006a017c13b149d006e0b8802f0036371205ec1d30b764852017c20102e200bc0e985bb00261b5c00d83d50a2100be01781d3263605c439e835d084208044588af1166e2b1c0f48f7514b6103c2a28b0327da0d240bc8868805f074c01781710e7a006c50c402f840205c401780410e7a198c05e85f52bc24fd4436908b11fe074c46540bd840205c40e98216805f00bc0b882010036352c6a893ed017a4c6c1a4821b177627942fa86630d86331c0ea884908f6248210dc73d143105e611682a30b621b0c37087230662504c4338539224d00beb0981710e7a080400d802f1b5605e40e98a1882f306ac2a58aff0bea4fd443888432a3a2a8a017d31b0e6600bc3158201035610840b881790afa074c1d7821b044e2b0c52485f5077a075483a94051fbd089e0098aab06f6579210dc1d302e2006c2884179840206ac0b881790a0a086c4778aff149e0a4455d421b8dc2145c88482179586004c555417182e2130c1748171159a080410b81ab0436006c11390b114c1089e59e80e105460d2c1bf8900843705c45a5421782e20ba400d8d511c51062e0c58e108403080432b87390402074c00d93ef152e50c41a4836902e22c1452e8ac916462d3c36784b3045a0a1a100c20100362d1c6a88d4b0dae4c6c0b88adf169e198c59184110b8d0806100801b1645080600d8b050036151456f41e995aa03f459041e18afa0f8caf4850b2782169a0a8c07f00ee08a403583ed1ec904be13d8e9904ee3a82092c23f006102d60cf8ae2811b39241cb801f072206e400b80b527e2049401d81011e020b1c7ec8d61044207840464125a7e20ab40f98cb30f4209f205ac397003e005c00083910372058c05a831b024a022c1248e47290e52eca2e80252472378a092c163002e0e5c0dc8391016a0c5c09283ef06360ae400f80010b1e0c0412081e11c8e099c50c80d705b63c040a890e5104e41a40f4812f1e9e467c7c392732656568a097c133025e149c29584cf040107a655a8ab111b62aaa0a8c15120d107869e181f319e609f205ac0b503c24f0c0f9827d043633ca0f0c26712ba07cc8fe8c7904f902d601d80fb03c2006c89293ed044202d4714824713c9078600f80fb27da47ec0f481a39e020b1c7ec418d84fa07ca0a7c2bd0319052625f89968257005c000410d8256068c0d2819d1cb902369f88e8080730f14272400b81de08e4005803901d251cc04693f1250a16b406d408d81de08e4005803901d251cc1c8871d04460cec31390ad029100e61a1834507221f72005c0ef01d208e4396800b2ae20d1435286ad03a6023401c80b10052053c03f8239068a0f2c086414f81de03a401c80b1005208e400583450d5a0ad494884452ae21cb4352808d03a60d0c1c8838527864ef40f3952d1e5631849ff8d7312de1d7c5018250821b318479540398472002c1a286ad056a)) (q (ReplayFast.packedGroup 6 0x16ec56380fd156e171402fc5af093e0fca02ec03d002a003c021804100ba16bc18e831f158e0f9c07e8ab680bb017c28f800f01321bdc5628015157207b402e4099802a026455b80fd158d02660218041001e0aec01e8da500cb3dac08c83f280bf0aec0218041001e00542dd86f9158e2afc07e8ab70a8e2aec93183c7021500f60078043008216ec01e8acd03fe1bd4066403d802a003c0218041037206dc55c85bb0e7a023402c8ac5007a1c7437c85e900ba147a02cc6f7088e1c5a01ec00f0b761c6200ac0430082003c078851f002a502c220870111ba23642d781af036e005c0468a9d027e04cc7a189b10002242c0ab821101be0ff4aaa803d1459005602180410576125c121400f85762b2435e804300822b1c02c8ab9002a03f44458ab71142226442c908b00be147c8949609159a2b14007803b01f6196c04c400f80b22ae4021804105762b1c56486bd002a222c02f851f11422afc209889f0dca210c8d086650e42237446c82b9158647fc2fa8a110e1254cc45e849100ca070424687a7001d017e15d8ac715921af4021804100b20054445889921162ae42dd8abf0a8e15c455d917b097e2b3494d89970dfa15fc09b82d700bd016602c851f01e32afc0218041057615240788ab680b32b1c02c8acd0cc62b2437082bb0c8a1af4b2a85790ad20d2409e803b05a63a4c5614059808601042dd8581086a016454e851f021204cc7ae856d157d010e42d82ba805f00bc0f4802f027a00ec00a804115d20d243228aa7163a1b9c2fa9165024621c2017c1bb002b010c09e803b0692005455c8a9d0dce00bc566839306c607cc1458a4904160204514402f957e191409e803b0692151cb2d8abb08b22b0a00ac701049e37544688043069e00bc09e803b06920c6410780151c52004c46a816b02890056040829b002e0a6488781f3002a12fc4c88a0b0b1a141c117420f8c8a083a127c043069e00bc322813d00760d241b181f30102082c2b28774805f291c267802e84170d8c021813d00760d2404081e9acb22bea0a2c6e10d7a191410088e31ae20bfc246848905b1010e02180fd156e08fc18b820f03d1010e0a287010086082c2a48aa728562afa021c043054e0512021c13d00760d240218041029210d428f414989d204cc0ac91e8808707cc09e803b06921604a06839302ee16a46b3828b06d64cfc28f8133121638847908f390a3614749e180431c31051609e81730e020cec15f829305760b7c01d81450d5a48341be8040828b0bd437387270362052415e813b059104f609e834d028a090e51e8ab6828b0ae419c813d069a093c562814505de196c1408ab91b4a2afc2a182430f56125c28f915d158615ac275428185720ce409e834d049e2b140a282ef157e15bc36e8ac2828b051455b865b05020264a0a8da681332ae433a872b0a3e2a7404c81f3060618b2140c6fb241a369a0a2c6fb01fa48340a2413d849e0a5c15d828106de0b4417782bf03e604f411887e105d61aa2168c70106410a0615d82a30e020cec15d82c903fe01040f982811a0e05dc14a82eb06ee02fc73a848b24323e0a140c727057a1b9428c84b519d209ea127c2b9049e0ae4361954903e607c4073424f8606039a102c2970be21c0439e82bf06761f0c19341ad901a22a41a681a7a6aa45ac84e416fa21e4dc4133412d94a60b1c2a38549046504ae3f287970fc2207c4a5859b034d034e069842105e1034e56f8b230596150c113835b0512196c30481cd047233c405580d3152e0b2c3648645165e08641028547115a2c148d0812b02de0d12095cb050c4e2ce4a8484de81a72ac4144822701a604ac0f9928506de4a345a7913f115a216411c872d025a2cbc1658b390a9a542c2a78b0516822b7c13a865b21ce162a096d28d169e0a3c942836f2ae2059c15c8323227e22ac45488af23261d843cb86ed0aae163c1658b3923720d4c3f4879b025a53040d48b150afa2bca096c1b5025a054c0d6827905f9034e1ad80d300164f0c1d39571247634320d3c1330ac2069a113c12b14b908661c281fe82570e640954209871e0002102d677169d04ae1cd82050482089c1a482090256000406d8d2f01ca590c6fc88bf130e06c4386420982560e6c1c3822700020e3c1278349073608143248b4f03e62ac41658911122a198c64d913d1ae208ac1a888ad152e1ee442682192cde0a043428cf9016e033c10483ff18f631fa127c34925a224ec54b83510595089e12082270256093c00082b7029e467c4c3424f8002093615b94e701ca53346524205a12a08146034227803e0e2c00041cf8e4608ac333828b0c92428c3649511114249b412687af0f72213434686e9039e093c14186ef0d0a089ca4d82d10c010e6e1cd81ff073b2cbc2ad82ca873700fc0008399851607ca1c9c00106c700fc0ff4337866e2bea0ffc4bb13b2091c8b8836906c64c4c00b81fe86c712ec4ec824702ee0d8a1bfcb210522152456e4371a476552c91c436b84ca18a21aec38506b90da64e6814e86bb0d741b4836b002e276491586fb262607fe0ff818c86d70d744ec836924561bf44e6436986ba276437e86ad06d20d8e0a7933f1bc50d761b1833d0d5a0dac1ae820384060c1a1b6c54f21461534119435d8dea0b2c1b6874b06ba1bf428c837120824944306437d8a820b221b8c3010606) (ReplayFast.packedGroup 6 0x5fca738f78828b0e3c1c5801f002e3e8406a8147036a1e6c8c1814504963f4410f824102934b4420d41479a0a4b446764145a4e6028c7bc808529ce3ac209dcf291dc104ae06d8043074901b6362955d27ad015e02b86f503fe581202bc6f50ea219e4036805702760e5c114405780da1bd43a8867922e2036c952812b0746015c4c3412ba67604aa09dc1ff008645c409d83a480db4b9c395806d03fe08f209dc39722924a8c90f40f193ce58442ac40ddaa6e030a052c71d04a10266071826d2521010e04c8145014a0d6c02140a5814a02640a28acd01ba0d945a5827f063207cc40b81be81bb2d3c13f8ab514c21af45da40a58132051409d839505da47442c340998132003c1ad83590276155c1c5801705120d24052826b03b603741c08aaf0cc6356c15f93fd1561037606e8b470522296caff932881bb270c3318d5b115a21340a540a586b60d6409d8557072a0e2c00b828903b6010405283810dda2114454876106da0a446ad8149009502961a48aaf057e198c32286c9028e157c2aa40998276026438080130dc20dec1918557072a0e2c00b8289069240c47d7821d26522134454909f02c2029433184b901e203740a7906902ce1c14197861b29e9037681881531bf20a246d686512002190402382070d0a1a04ab580dd07fe07d43d482db0eb902961a485570716005c1bd932911521d846fc80a50d160a4484b872f02ce1904328814e82c30dec10e87b9046242d40c08282814b4ca4454909f0dc20d24309832b0c424ff4148409986f60e541c59031002e3ebc0a9809902760294020829102c20a8c15582a506223f6412c82c682c3155c1a4837b043a213414484a90cc622a484f832b0c36052e3428149890238ea052c01707160e5409d855706920dec10e8df71f5e40c404c8289045a086c0a48285036602920a4c22d06f608743d784f523c2198c13e40a5909a1ebc3918349061e1f4c8c182910cc6192429d95471cb2029204cc14906f604ec2ab81ad02962cbc54b82f90a9e02620a5c13b0aae0dec0d6832300ba06fa0a4c37b0276155c1a489d51152069a078c36501e207ca0a3c64506920b3c38e86bb0bd2222c89194f4828b0e2c0a386fd0ea2051402041478e5604ec1c5801706d209341308650828b04ec395838b002e18ac33c8651029e097c71b80f31236128a09dc017071638140c84137832a3d72098c2c319461782097c7d3062904ae00b818c8247258c5bc411b834a39ea05ec0bd03e504665b9877c82172d9490e8bc081c324ec1c892c88177068c00f40b7a1fa4ef41c340b384ce27f4a0c409d927600ea03ec47518b9007600e851e80bb007496f851e805f007428f802f25be2d3a017c27f001e1af40178a61067e08b45ff889921762ad418c8160805f07cc55a86e70e0202ca00ec05d00fa00740178b4b013a07cc27488a501670d2c59e409d805e00745a5807d01c20074017827f001e00eca5a889f1086046c03ec01d005e0d5c017801d09d201f455a933f02660074017943f02ee3c8203ec01d005e09fc5a5864500fa2bdc07e8ae3013a16bc23384a1093e2cf45a280690d8a59ac423808880fb13a404e85af0b52125c232807d1a250276017801d09f100f62d8827a805f00f4164800f005e00f6375801d001e02cc01e803b01ce0a8c36483190da900f6059803d00ba02ec04e40b3801e0dd4375810b12a2447445580b702322c7457d85b1016504661ba80b72cca1bac88e88ad0cc60a943938547066614dc57f83291421042e00789c90076017401e80bb86ca16aa05bc6c50d8e2bfa01ec03d00ba003c0f983790dd619c43ef88a9003a0cec406803b06ca02ec1c38108807b003c0f983790dd619c43ef801d067622b43dc823109d20a2400b934b143202dc3228687007a0e1c5af410981b602341d140f1801e00ec440830d027a0bea05dc041001e02ec2a18bac81bf081416540bb803a0cea02ec0bb00ba003c06f80f1052600bc0cf40f181be0a44007805d059205b409840df8176033406f800f069e007452140df80ba003c3318550819b132416382330a92294a05dc0cd05220174331800f058e08b405d40cd80ba003c0668a4f1606198c4278aa2819b0174375801d09d2003c36385471642294c3318645069e282c2b4405d803a0cfc13f805d23722cf202ec01d067e298444c90bb156a003c116805d02c102ee15f82eb110d02d60208533058d017600e88ba8087010413f8543017602d4176402f938e0afa00ec00f0086007401792d903e600ec1bb8817057d00be00e8043001e0174020839303e60afc558897b051600ec5238365003e00bc105858102da15b4974405d867a007600781f300860174322837301be007496c950d007500761528373026607cc066803f164605b42b6801c81bf003c02182a506e604cc02e81f30c8a1bcc39386bd029604ec5da81470076294c1a4820b02920102066c64509d207fc020897b00764b641ce86bd0a32051c01e8f4a81330d94119405d801e07cc1188373054a0172021c0430521017616482eb0ada074c446897f0822104c09580b705260a546d480408087010c0f9401d84621aa44bf87e12326007465e40438c4a0104007837704622abc590816d0ada07444bf8279072500f61a4834d02b200ea00ac645025d003e007805d159a010c020803d002a))) (q (q (ReplayFast.packedGroup 6 0x17e90696048073130401c40518d7a0bd2027c6b100c5011e1ae804e80331b4c00c4015808e0054191805106d6007200ac01516962b1c1488b210a860864020404796960056148804716420dfc00a8051155e1bb41c085730e7a017c5a38a190ec64c441a488ad115622a44078859232601bc58981f3166e2c84a7d8061167e078413a86ff15e206ac6d88f9907a604a4287406f955e207c8c98b212a562d1c1488b370d8a16c400a8721096a04cc05c887d09fa076c14f83d30f4225a40f985e9046a01842f185e50c6e4e5c23b939880c32c84240849725562bc202fc291008e2c841bf8b370d8a00540288aaf070215cc39e846700be214459f405f8112015e046805e808f011c5814051964206ec1484023835e008c0b381db011a050c1ac95710e3a54ac3ad401380260e9a023d5a9052100fe1c28056806f054403540238af242943cc87950c3e008a018c2a7057d008615e8133057d004e00680da8023003c19880e700260bea006c00d006e00fc1c5838f0022539c4a1910f004e009404b838725a20504396893b068a53e412e818908d643d2008c0170716007c0a2800d007e0e3c00892d1070e07ac77040118716007c0a2801102220b0c01f838b071e02741c34011801a008400892d11e1900860a2800d006e2e6410392d11dd50046010818f0302033c0a281530716003401b8009071e004476c8f0f020a051c49d9147174213a478483f50b3606d46a9918b0f3e00c44018303017e24f2018c79d0f3e1f54a2283130f263c1438094591e21008601b800d0042087c1c5838f029100860a280171d16054c004800d006e0e2c00f824104b63c0c70691fd1d3a081c76492d11cb60b0c368806121ca148c0974011a5a2003601b8145071e005c057829b04b609740188d330022061c0108651001a3c0c2da8bb923fa085401980451cc200d47648401220100866df94e71a3500360188011030e005c057829b1a6600dc12e825b04820514730838b003e00fc1c786511e0630842da91fd145e00d410380f70276026c7648ec3040e00cc02283f509e600843b7800c8023005c057829b1a6600c401b825d04b609040a28e610716007c01f838f1bba011c713865100663c0c6108e8b010a028c3bc87f30f0e1e4412b8ee100a23ee47da806f026a004404d8fb107ea256c1ed82070b96433c7cb409b813611bc785409b81fe0974491406f9bba13a49278407024e11a47574051842a3cec7da4031802e3cc401b80af04b6386406a80331b96094c12e829b048205147308d330ca20024736808501461de48c1879b036a163c01881c31e72081c3b783ef04c60f7c23180b680630e2c00f8145002e00dc057825d1b960a6c69986511842096c70c82411e620354736808501461de43c3809b00a239848c1879b036a163c01f806f00623abc20f8588813703d407f94351da501be00b81451cc23cc401b80af04b6386406a824104ba372c14d8d330ca239b404280a323061e6c0da858f0ef2002401980cb0ede0fbc131846307bd014600b81451cc23cc401b80af04b6386406a824104ba372c14d8d330ca239b404280a323061e6c0da858f0ef230840048033007e0e3c013809b01961dbc1f782d50b1211bc2318c2f03f2014403740cb842a081c7af81f91e7102be01b814b002e032c79880af1c3203540a28e61006e03948c1879b036a03ac13840e5819602bc70c803701ca005c73680f3293a304a072c21f0539032e01b91fd028a032c1038017145e052c01b40cb81f2005c0a2803721de032c179817f145e539c7b940cb828a00dc90282b901f2087c14e8017019603940798271082d03e60578017028a398401b838f008e03e40a5c0e5289e4d8207cc017006e051407c820723fa3e5a07cc0171c4e3c0c07c8fb3008a00dc0a2814b1f72053c1fe8fb4829f00cca2b82b92809052e00b8fb31c4e3a2c7818033028a2dd43bc8d03293503e601b80eb843e03cc14e40b787de372c86e84ad1eaa10b41f88f50815f00dc07580af26c1011e5cc8cf8806f0e2c00b8047071e02dc17282e3055e590401b92d119f100de1c5838f016e0b94156801f006e03e205bc145002e011c7c9838b003e0b0401d4047828a0e2c00f8047058200ec1c5838f05ca0ab40a3406fa442447a023c037056e011c74880e529ce030c7b8802502fe04e47994047830e3ccc8cf81811ee100de0a2838b003e0e3c00b82410532051c191806f008e002405b814f02a6033c01b814b1dd20b0c0ed414ba5a2061c7994037803e00dc160820d06a61fac3ea87a30ede0c540a581dd268e0fbc38085f9037a1844b20900c829f007c74882c106a61fac3d1814b268e06f4b208e9c816f007c7c982c106a61fac3d1814b268e06f4b208f96808f051c11c838f00de1cb4191829b048205141c5801f007e005ca7380c327860d1405b802501064f6c023814f0582076a0a7cf9301aa38c2023ccfd029e05847c98f711c623f04019804702a61e6c35686a5036a05fc0c2858f1e663f9c3b58f372be604e47c285032b3230ba0b0c2c106a61fac3f687a30ef64d1c0518e34829f460c3f480a306a60b04718414b858208340eb4147807e0e1a0a2c38f028a390c00b8fa127863ac40c08f79071e005c0a381451b7a390a0a2c38f002e3e840a2859b208105161c78017028a051e7a18fa118fe) (ReplayFast.packedGroup 6 0x5406a801302f601344f6803100850136307819324ee03c2021c9e70325004e11e800b002232740098391002e035417382e31c7e51646304013993a004c06d80e31b3900e664e800b047a0e34009817b1ce60072005cc9d001600e41c6800d047a27b425f9631269a0d14021815f2af2484c00a827301a9010e25f8ef3012100e611e805b002605ec0878ef3269a0492005c039001600340218b5918b605a49e1818b01de092405a4043807e00e4005800d13ce0e440c993c302f620e2005c1830026002c6594039809a08f401c805b002605ec8a584df08560f14183403986b2010c064838d071200e2026c23d077e0304006838d071203241ac8039993a00040f2814100be04fc015815d00f607dc0f191f3007607cc16282791d2100c696c803f002100a699f812a804f154c41e883f0f0e1deca33811480270434026400b80ea04fc10b4009812a00242ab80c9001a03bc9e1800b0472004c01380c516b1009e040800b0192004cb2180090aae48ec699400b819200242ab81708013032404a800d0012002ca958026801700a40048095001a0324040803104ce54ac0ba81e7013a03fc2d6807b23fa003400540318052002404a800d0192020411c803100ee01ec30b90e323fa0884111800b97c600340f980c9010200ec00595c1003e04c40654031812a00a4004800d0192020411c952b0062196c0f38268806302c4a448dc68053002404a800d007e03240408239068a4ef4352829f056a018c01380290072014405896430061014606480810472196c9c2826880730ba472480c9007601dc03d80b1023e196c01c84f9002a326c5b580cf11564c5c8c88b2309662c12014c0c904720d1415a93bd010233c4740807b023e452c16f402781024f0c06c80c28013025400680c90012020411c8029004e0094028834500a64f0c6788e8100fe01ec1e5811f18c20b7a029c0c900a20094006803f083a023c018808d24723082018c0c904720d14040872d0d5a1a9401d803105be0bc4181914b00a62274711408f8c5e027a028c025004e00a400681f30192020401d8239011e00546788e8104ce01fc03d81cd0796047c01882df05e20c0c373920100a2239c059956d166902560648009047242dc9838a13012a039601f810901b6005c0634089802e08a2004c03f002a032411c8e4901120104396801f01ca036c009800d00164524951800101a6039c0758da101d2253400486b31bf500260008441010200ec11c872d0012196c873860f02623422004c00929120c5c669848f0cfa2a7c1498ae311c20c12075c0c90026036c00692a301ce00040699149003e08e472480810076099c67891fd29ba184411b91f104aa329a073c08127864b049de8e8081cb0204b218d9d1e3a02240208213095a3a242318e32818f0dc44c340898082020401d803f03e6005404496431e3a12ac06394b715422bdc579811315d9022601f81f301920104040803b01b6004c00680892292365c00094b701a62a8457b8e1b0606166481e40d59a5227a40cb8cea81471cec16f4083962a0af46b68b1881030ab41af952b0f4255c411c90f9001a0ae41918241010224ec00980b701fe189cab792c102ea020c00f8001039207cc1a987ed0ef6028c71a82791c190206ab8823906be43e400682b9064609041c8923b003e02040ba808304760254047810b0b6a0464051408184720d7c87c80150412034cab88301001a06c439680ff1c5e42bc36f81cd11ce033c58e827b010225b2067cb1d04f6151c57f40cb829a3ac2064c3650191017602e801081930d6c008408b870e036c18c906920621c0c380801106ca0cec007808b176a0d9a062d391247102de1ad800b002502be14a8a4d094e2bca04ec9f704cd026e74f819d1ce1019683581991d95004600a80110076003c00e817700ca026c17582c9059604f4347827f04ca01048a480c9015e160c14a8d9709163df204dc03b013a003a032c00f007602740bb80110076003c00e82eb0592019402080c9013602dc07d409b85920074007803b00220194020855d0192026c2c48339047a0c1c3bb84992af1019637c8265037206dc046827f23a21c6438e803d0cc615cc15886bb088e12cc14b86e924950046062801d002200ec00785a906d61be415185570afa03f4065837b035a59c416481731152019408b82b0819709fc5938ae30a8e01945844011818a0074065857f0021032e2d480c48023003c01d82a300220c6419d86c90c8a309493488992b72326ca1040c58076003c062809d0193003c0bb804105d6136c16440c58aae05dc020800f00760a8c00e80af003e0ce41a682eb016e0cc423f81f2816f1cac2c1829502e607cc245865b017e3e2c0628e7a815f155c020800f007600741a4809b0b0602741758295059202bc405909f245e0dcc15f40af89164aac0f9409d92f607ca04dc34305460324175832c812f07cc14582c680d3198c32285a90b5e155c240849b093a593c03488ad27a61c72044d33b2a7205bc0e38012810b1af43648a9680df078498a84810d3e17a4100403f807e07ca031c2b304dd017e09f814100ea09b201fc03f00c60d741c2805f04320d741c287530b0a018e00a835d070a114410c91710076018c14b82bf059617c41664063808206ec5538b1f16461b8c0b24061a16e0712024c2450091)) (q (ReplayFast.packedGroup 6 0x66003801d0012356c01f81f3044e00dc04b4013801e001c00e803f1406001400488a5003e0cd400981090512005c01684810b5d004e3318007003a00fc00288a514061cfc45687b9001e00ec004836f015e07cc9908048801f001c00e8005001200fc1ac81f302b2003c000828b00230124530400f801a0222002c005000e007401f80ec800b07cc003801d007e280c0078701035e06dc00b808d03724cfc99d80010e3a0a3414785e9088e01cc00281fd2736398c0918e21115a216429780bf035200d4764843d1d85003e07e84c9000e007401f872d03e6091c007801700020a2c119858d02f1003e36985af0b5200641708c20800f003c02e8007001e1cb401f807109f1001e0f9800f0e02006c1c18007003e4b7c064803b0d92073c6cf8a46800f003c1a48011007654ac0f98383000e003400b80db063a040405d94f904a60184a7380c6800f003c396807103e6006c007803f0692004401d8351025a08e40008737047a0b7c00980ab015a4f0c30b800723fa0c2c71680bf0586015c7584013825a33c416f40118e5a1be40d882ad10620c947a994c6801f006c322800f0012004400985730a9207cc11383831da258044568349008e2134a8f828b0dde00ec000800d07d622e2009c00f0012006c019800f001200fc5308b4f06b22ad40f98e4905161ecc0008b45001a0faa008c00f001200fc00d8b2314a62c9c3228e49154e07cc115828b0f66080c2418b1f00de2ba2007c011001e004c0178bad0022004c017843b001d004e012801300560dac264843501fa006c27481f31b72199c2a18aa715d21b9c24580bf02ca2c748b2906710da3b3c404845280370b2400d8435007e0a54014800e803700f400d92df0021006e396803d003601c411e403d84fe00f419d401b84fe006c190803d8596037c3708009058e01140f9401b8df209fc16492df000e017401d82bf02e6006c39686ed26220a8403c88ab056200f44b040078afa16e40038002809300740048a5d148e033452893d9149d011e1548232805305b40144033802200fc01d8a6100662d3a022ccef070622b40ec87b926420a52021cab51562573c15f40378516009eb008a60803300540bb80370512168c5f18043006e48742d1858f063e0c6c18e923b21c60fe41f381f3176203f45c5823f02e60a3c05f8e5b1c1a3b2400c847309a6009a021c177006e002400a8039873204b201bc001243a168c01b800d02ee487411c80c901c900de0068987056e467a019c875167900b66ad804b005900c6042872e805b0cd400f4029807e00a400e802b86d60102014c03f02ee122c7c581f324322682009c01306d600a46d585431b5614fc1584029807e0cdc57d836b05ed009600982cb007e05dc001857f0b39004e01f801c80170d1c1c683448007005400980030022009401c8013004a0e341c88003002e002c0db802b0066065c0cd8e6d00023d0c00f93c31c321684018800f003a0174769816d009e58c40458b22804b000c009802b006606740cb800b1e9e07fc00882b9002e4b440008f01001e0234084802f02da40c4064866314a60b24108884f00a9000e0098017005600cc0cd8047000642dc012809b03e60a2c530857314a500960018013005600cc0ce819701323d3a001c013071a002c0dc81b7005600cc0cb819b0052000c9688e6d01ba1a9435682ad1e2d000e009838d0016011c0dc802b0066065c0cd80031cda03749a68a0a8007004c1c8800b0b4a005c05b838d008e06e40158033252200b4012810701860d1431b85310006067c0514033802600cc9688017006e0e44021838d016e4a4401294871071010e01b8033002600e40084037802600cc015809900c900ce015813720d6004c1c6801f0326004c1c890430026005c000908502ae004c49b802b042200dc0198087049209dc1fe83f5267641ec8404037a786393a001c2df2ad2000a018c38504ca0072015cf8f005600c44f08f86806300ac0188f8702363e3a018c099002500ae009838d0722005c00581b9036e163c01586ad1f1a3de40008f8f0b4a00c49688f21008a06842788e7b2786037470f80110066035c01b81cb1f2100c600f8f7905ce077c76c402b80260e341c88017001606e40db85a51f1a3de4000801f02ae00ac01887051f22029c03582231ee63dc4160804905e63c8401c803a806308440ab858f05e2108400a80d300220ae418a87d30fb6460c4178dd91f1210cc70f80d7015100ae00f8f8d0e020d0487b8ed909a61e02014c72b0d621a9c396801300160074046805d005214241e9802b00060d8401883191b9900c6396800f0e560674a1f816d1be637b464f8b230e0a4d3a015c00b002600a4396800f0e5637d46e8837b287d00a6396801d00221cac046838d0142024a009c5a90017002c71980408017002c96892a3002e45240ad817d13820f34009803f005600a49de80ef03c604e4033810707220d1431b863d08fa15646aa803a8053004c00592a32292270411e8017072e0e340148def002a184450b89e9033a0292015c35901c1004e0058013047a056c0be92a3002200c400b813f027200ac083887b03f602f401cc391071a0282018c03103624b4494d89e6806306c406840139c021cac6da400b993a002c008823d0072004c909811d02c6040a009c039193a452400b92a3047a) (q (ReplayFast.packedGroup 4 0x1400e803f001e282c0f98667001a0004005849700723a2433b835b218247f40098e630e7e22ac145800905d200445888069096a008c7738b3480272a9c58f80118f8607c48f7400b83e6199c003801d001e398c002803f14161cfc4578797001a000401c8239051600240088b0b154e01a40d7808d214a1f740b3800a802307cc3338007003a003c7318005007e282c39f88ab001a000414580090a9211cc5698a9f0da601a425a8023036e02340dc81d500b22b6a004c007003a00fc0048010801f0014003801d001e00240098017056e006406d822507f216ba00cc00f000e00740048359007607cc01f801904fe2984a888b3c8033001c00e803f1416003c004822706b200ec3618017072a0d2414480131ab622940f986670b1e1cfc1c1804b097222ac7d790311ae20a1c16e8843061201f200bc00f000e007400482271ab607cc01f800102120a2c04b83491416009a009c00f000e007401f80171416000408483490031003e0f98007003a00fc00781b7002e02340dc800102121c7414580c90bd2111c5308a590f86291a007c007003a00fc5058e4906d241aca6585ae800b001c00e803f000a22940048d5b1406003c01d80130692006c331873f010622ac45491930ec200c41658043070202e200dc007003a00fc004803304fd) (ReplayFast.packedGroup 3 0x15000a000402080070aaa007401f800306790016003801d007e00041ab40038b0e000c8a381ee8003001c00e803f0e5a00140f9800f001a0004145800900720d6c11c800b04fe2c645938ab5026615242a38ae316123a2467886d305c243048fe93c31c41002e003801d001e0034000803906b6007c0f9828b051e0a3401f8a0b06de199c1918e630e7e22ac4579193103e1e5c005828705ba0af41aa82c9057e00844a584b50fd61fb427e83f512b6048417e815528ed002e0f98667000e00740078e63000a00fc505873f115a468400680010072002c20c8e89092e196c33b8011155a01b45554011800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31605 : (runProg 6 (evenMask 217) (s31605,get4 s31605 0) p31605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h91 h96 h108 h109 h114 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31605 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R (R Z7604 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z970,Z4602,Z970,Z970⟩,⟨(R u4 Z1838 4),(R (R Z5300 u87 87) u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2690,(R (R Z6708 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z174 68),Z3839,(R (R Z7841 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1151,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1151,Z1151⟩,⟨Z2030,(R (R Z5481 u91 91) u109 109),Z2030,Z2030⟩,⟨(R Z2881 u64 64),Z6935,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R (R Z4863 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2232,(R Z5687 u114 114),Z2232,Z2232⟩,⟨Z3052,(R (R Z7144 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z707 15),(R Z4314 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1572 15),Z5113,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2435,(R (R Z5817 u109 109) u114 114),Z2435,Z2435⟩,⟨Z3382,(R (R Z7361 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3721,(R (R Z7672 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R Z4682 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z5353,Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z6781,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3877,Z228,Z228⟩,⟨(R u57 Z1239 57),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z5525,Z2071,Z2071⟩,⟨(R u121 Z2932 121),Z6979,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4045 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1444 u91 91),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2255,(R Z5709 u109 109),Z2255,Z2255⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7187 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4365 u91 91),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5191,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2479 u64 64),Z5852,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3489,(R (R Z7443 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3749,(R (R (R Z7726 u64 64) u108 108) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z4727,Z1076,Z1076⟩,⟨Z1977,(R Z5396 u109 109),Z1977,Z1977⟩,⟨Z2753,Z6836,Z2753,Z2753⟩⟩,⟨⟨Z304,(R (R Z3980 u14 14) u78 78),Z304,Z304⟩,⟨Z1299,(R (R Z4819 u14 14) u78 78),Z1299,Z1299⟩,⟨(R u121 Z2117 121),(R Z5555 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2949 57),Z7020,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4193 u87 87) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1496,(R (R Z4895 u14 14) u78 78),Z1496,Z1496⟩,⟨(R u46 Z2350 46),Z5752,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3233 u64 64),Z7245,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4474,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,(R Z5223 u87 87),Z1736,Z1736⟩,⟨Z2581,Z6110,Z2581,Z2581⟩,⟨Z3550,(R (R Z7500 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R Z7782 u108 108),(R u4 Z157 4)⟩,⟨Z1117,(R (R Z4767 u14 14) u78 78),Z1117,Z1117⟩,⟨Z2010,(R (R Z5450 u91 91) u120 120),Z2010,Z2010⟩,⟨(R u53 Z2807 53),Z6906,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4001 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1334,(R (R Z4847 u14 14) u78 78),Z1334,Z1334⟩,⟨(R (R Z2185 u108 108) u110 110),Z5656,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u57 Z3000 57),(R (R Z7081 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4242 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,Z5077,Z1533,Z1533⟩,⟨(R u15 Z2408 15),(R Z5784 u120 120),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3331,Z7294,Z3331,Z3331⟩⟩,⟨⟨Z901,(R Z4560 u109 109),Z901,Z901⟩,⟨Z1805,(R (R Z5269 u87 87) u109 109),Z1805,Z1805⟩,⟨Z2661,(R (R Z6398 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3593,Z7550,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R (R (R Z7626 u64 64) u108 108) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R (R Z4625 u109 109) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R Z5315 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2714 u114 114) u120 120),Z6719,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z181 1),Z3858,(R (R Z7852 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1182,(R (R Z4789 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2036,(R (R Z5486 u91 91) u109 109),Z2036,Z2036⟩,⟨(R u57 Z2916 57),Z6943,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1409,(R (R Z4867 u14 14) u78 78),Z1409,Z1409⟩,⟨(R Z2236 u108 108),Z5692,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3074 u64 64),(R (R Z7157 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4333 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1633 96),Z5137,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z5825 u109 109) u114 114),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3417,(R (R Z7376 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R (R Z7686 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z4689 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1939 46),Z5371,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2736 53),Z6795,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3882,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1251 57),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2080 u120 120),Z5535,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2936 121),Z6985,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,Z4126,Z493,Z493⟩,⟨Z1455,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1455,Z1455⟩,⟨Z2266,Z5724,Z2266,Z2266⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7193,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4382,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1659,(R Z5196 u87 87),Z1659,Z1659⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5966,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3498,Z7455,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R (R Z7740 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R (R Z4754 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1990,Z5411,Z1990,Z1990⟩,⟨(R u53 Z2757 53),Z6867,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R Z3985 u14 14) u78 78),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1310,(R (R Z4823 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2136,(R (R Z5562 u109 109) u120 120),Z2136,Z2136⟩,⟨(R u57 Z2953 57),(R (R (R Z7030 u64 64) u108 108) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4205 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1500,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1500,Z1500⟩,⟨(R u46 Z2356 46),(R Z5761 u109 109),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3255,(R (R Z7256 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z849 65),(R Z4489 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R (R Z5231 u87 87) u120 120),Z1760,Z1760⟩,⟨Z2585,Z6221,Z2585,Z2585⟩,⟨Z3570,(R (R Z7511 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3809,(R (R (R Z7790 u64 64) u108 108) u128 128),(R u68 Z162 68)⟩,⟨Z1124,(R (R (R Z4772 u14 14) u78 78) u87 87),Z1124,Z1124⟩,⟨Z2014,(R Z5457 u91 91),Z2014,Z2014⟩,⟨(R u53 Z2817 53),Z6910,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4008 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1338,Z1338⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R (R Z7094 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4249 u87 87),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u96 Z1541 96),Z5087,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2412,(R Z5789 u109 109),Z2412,Z2412⟩,⟨Z3341,Z7298,Z3341,Z3341⟩⟩,⟨⟨(R Z916 u114 114),(R Z4566 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1815,(R Z5276 u87 87),Z1815,Z1815⟩,⟨Z2666,(R (R Z6491 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3599,(R (R Z7566 u64 64) u128 128),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3686,Z7635,(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R Z4651 u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),(R Z5326 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2718 u114 114) u120 120),Z6748,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3862,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1198,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1198,Z1198⟩,⟨Z2046,(R (R Z5497 u91 91) u114 114),Z2046,Z2046⟩,⟨(R u57 Z2922 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R (R Z4037 u14 14) u78 78),Z440,Z440⟩,⟨Z1418,(R (R Z4871 u14 14) u78 78),Z1418,Z1418⟩,⟨(R Z2240 u108 108),(R Z5696 u114 114),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3087,(R (R Z7172 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4346 u91 91) u114 114),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1638 96),Z5155,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 Z2455 46),(R (R Z5833 u109 109) u120 120),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3425,(R (R Z7397 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R Z7704 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z4696 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,(R Z5378 u120 120),Z1962,Z1962⟩,⟨(R u117 Z2741 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3886,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1271 121),(R (R (R Z4810 u14 14) u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z5542,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2940 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4150,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1472,(R (R Z4887 u14 14) u78 78),Z1472,Z1472⟩,⟨(R u46 Z2299 46),(R Z5730 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3202,(R (R Z7201 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z765 15),(R Z4397 u114 114),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1694 65),(R (R Z5208 u87 87) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6006,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3534,(R (R Z7473 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3783,(R (R (R Z7762 u64 64) u108 108) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R (R Z4759 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2001,(R Z5424 u91 91),Z2001,Z2001⟩,⟨(R u53 Z2761 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,(R (R Z4839 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u46 Z2147 46),Z5570,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2973 121),(R Z7048 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4217 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1518,(R (R Z4903 u14 14) u78 78),Z1518,Z1518⟩,⟨(R u46 Z2365 46),(R Z5770 u120 120),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3259 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z877,Z4506,Z877,Z877⟩,⟨(R Z1764 u114 114),(R Z5248 u87 87),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2635,Z6284,Z2635,Z2635⟩,⟨Z3579,(R (R Z7521 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3828,(R (R Z7807 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1128,(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),Z1128,Z1128⟩,⟨Z2021,(R Z5466 u91 91),Z2021,Z2021⟩,⟨(R u53 Z2821 53),Z6920,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4012 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1347,Z1347⟩,⟨Z2196,Z5671,Z2196,Z2196⟩,⟨(R u57 Z3014 57),(R (R Z7117 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z619,(R Z4281 u109 109),Z619,Z619⟩,⟨Z1564,(R Z5097 u91 91),Z1564,Z1564⟩,⟨(R u15 Z2416 15),(R Z5795 u109 109),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3355,(R (R Z7319 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z935,(R Z4574 u120 120),Z935,Z935⟩,⟨(R u4 Z1822 4),(R (R (R Z5286 u87 87) u109 109) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,(R (R Z6568 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3613,Z7578,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R (R Z7651 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4674 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z5333,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3873,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1219 96),(R (R Z4797 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2060,Z5521,Z2060,Z2060⟩,⟨(R u57 Z2928 57),Z6968,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4041 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1432 96),(R (R Z4875 u14 14) u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2248,Z5701,Z2248,Z2248⟩,⟨(R (R Z3101 u108 108) u128 128),Z7178,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4358 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1646 96),(R Z5170 u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u46 Z2465 46),(R Z5837 u109 109),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3467,Z7428,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R (R Z7717 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),Z4704,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1972 u110 110),(R Z5390 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2747 117),Z6823,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3935,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1288,(R (R Z4815 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u57 Z2099 57),(R Z5547 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2945 121),Z7006,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4178,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1484,(R (R (R Z4891 u14 14) u78 78) u114 114),Z1484,Z1484⟩,⟨Z2308,Z5737,Z2308,Z2308⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4410,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1712,(R (R (R Z5216 u87 87) u91 91) u114 114),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6077,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,(R (R Z7488 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3789,Z7774,(R u4 Z149 4)⟩,⟨Z1113,(R (R Z4763 u14 14) u78 78),Z1113,Z1113⟩,⟨Z2005,(R (R Z5446 u91 91) u109 109),Z2005,Z2005⟩,⟨(R u117 Z2788 117),Z6899,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3993 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1326,Z1326⟩,⟨Z2171,(R Z5575 u114 114),Z2171,Z2171⟩,⟨(R u121 Z2979 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4230 u87 87) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1527 96),(R (R Z5065 u87 87) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2403,(R Z5777 u114 114),Z2403,Z2403⟩,⟨Z3319,(R Z7284 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z887,(R Z4540 u120 120),Z887,Z887⟩,⟨Z1788,(R (R Z5254 u87 87) u120 120),Z1788,Z1788⟩,⟨Z2649,(R Z6330 u108 108),Z2649,Z2649⟩,⟨Z3586,(R (R Z7538 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3832,(R (R (R Z7826 u64 64) u108 108) u128 128),(R u68 Z170 68)⟩,⟨Z1135,(R (R (R (R Z4780 u14 14) u78 78) u87 87) u120 120),Z1135,Z1135⟩,⟨Z2025,(R (R Z5473 u91 91) u109 109),Z2025,Z2025⟩,⟨(R u117 Z2846 117),Z6929,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,(R (R Z4859 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2212,(R Z5680 u109 109),Z2212,Z2212⟩,⟨(R u121 Z3028 121),Z7128,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4298 u120 120),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1568,Z5105,Z1568,Z1568⟩,⟨(R u15 Z2420 15),Z5801,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3375,(R (R Z7352 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z966 u87 87),Z4584,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1831 4),(R (R Z5292 u87 87) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,(R (R Z6600 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3635,Z7588,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R (R Z7617 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R Z4606 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R (R Z5303 u87 87) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,(R (R Z6710 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z175,Z3840,(R (R Z7842 u64 64) u128 128),Z175⟩,⟨Z1153,(R (R Z4785 u14 14) u78 78),Z1153,Z1153⟩,⟨Z2032,(R (R (R Z5482 u91 91) u109 109) u114 114),Z2032,Z2032⟩,⟨Z2882,Z6936,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4028 u14 14) u78 78) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1398,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1398,Z1398⟩,⟨Z2233,Z5688,Z2233,Z2233⟩,⟨Z3068,Z7146,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z708 15),(R Z4316 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1573 15),Z5114,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2444,(R Z5821 u109 109),Z2444,Z2444⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,(R (R Z7677 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R Z4683 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,(R Z5359 u120 120),Z1928,Z1928⟩,⟨(R u53 Z2731 53),Z6787,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3879,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u120 120),(R Z5526 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2933 121),Z6980,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z490,(R (R Z4046 u14 14) u78 78),Z490,Z490⟩,⟨Z1447,(R (R (R Z4880 u14 14) u78 78) u109 109),Z1447,Z1447⟩,⟨Z2256,(R Z5713 u120 120),Z2256,Z2256⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7190,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4366 u91 91),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5192,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2489,(R (R Z5858 u114 114) u120 120),Z2489,Z2489⟩,⟨Z3491,Z7444,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,(R (R Z7731 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1077,(R (R (R Z4751 u14 14) u78 78) u87 87),Z1077,Z1077⟩,⟨Z1982,Z5398,Z1982,Z1982⟩,⟨(R u53 Z2754 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z3981 u14 14) u78 78) u87 87),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1300,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1300,Z1300⟩,⟨(R u121 Z2119 121),Z5556,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2950 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,(R (R Z4194 u87 87) u91 91),Z546,Z546⟩,⟨Z1497,(R (R Z4896 u14 14) u78 78),Z1497,Z1497⟩,⟨(R u46 Z2351 46),(R Z5753 u109 109),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3234 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4477,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,(R Z5226 u87 87),Z1738,Z1738⟩,⟨Z2582,Z6116,Z2582,Z2582⟩,⟨Z3563,Z7501,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R (R Z7786 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1118,(R (R (R Z4768 u14 14) u78 78) u87 87),Z1118,Z1118⟩,⟨Z2011,(R Z5451 u91 91),Z2011,Z2011⟩,⟨(R u53 Z2808 53),Z6907,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4002 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1335,(R (R Z4848 u14 14) u78 78),Z1335,Z1335⟩,⟨(R Z2186 u108 108),(R Z5657 u114 114),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3001 57),Z7083,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4245 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1535,Z5078,Z1535,Z1535⟩,⟨Z2409,(R Z5785 u120 120),Z2409,Z2409⟩,⟨Z3335,Z7295,Z3335,Z3335⟩⟩,⟨⟨Z911,Z4562,Z911,Z911⟩,⟨Z1808,(R Z5270 u87 87),Z1808,Z1808⟩,⟨Z2662,Z6425,Z2662,Z2662⟩,⟨Z3594,Z7555,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3682,(R (R Z7631 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R (R Z4634 u109 109) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z5317 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6721,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z182 1),Z3859,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1186,(R (R Z4790 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2038,(R (R Z5487 u91 91) u109 109),Z2038,Z2038⟩,⟨(R u57 Z2918 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1410,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1410,Z1410⟩,⟨(R Z2237 u108 108),(R Z5693 u114 114),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3075 u64 64),(R (R Z7162 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4338 u91 91) u109 109),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1634 96),Z5146,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2452 u79 79),(R (R Z5826 u109 109) u114 114),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3418,(R (R Z7387 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R (R Z7687 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z4690 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u46 Z1942 46),Z5372,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2737 117),Z6798,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,⟨(R u57 Z1253 57),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2081 u120 120),(R Z5538 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2937 121),Z6986,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z494 15),(R Z4130 u91 91),(R u15 Z494 15),(R u15 Z494 15)⟩,⟨Z1469,(R (R Z4884 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2267,(R Z5725 u109 109),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7194,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4386,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u1 Z1663 1),(R (R Z5200 u87 87) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5974,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3505,(R Z7456 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R (R Z7747 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R (R Z4756 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1995,Z5417,Z1995,Z1995⟩,⟨(R u53 Z2758 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,(R (R Z3986 u14 14) u78 78),Z334,Z334⟩,⟨Z1311,(R (R Z4824 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2138,(R Z5564 u109 109),Z2138,Z2138⟩,⟨(R u57 Z2954 57),(R (R Z7035 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4206 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1505,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1505,Z1505⟩,⟨(R u46 Z2359 46),(R Z5763 u109 109),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3256,(R Z7260 u108 108),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z851 65),(R Z4490 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u114 114),(R Z5232 u87 87),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2613,(R (R Z6232 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3574,Z7512,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,(R (R Z7795 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1125,(R (R (R Z4773 u14 14) u78 78) u87 87),Z1125,Z1125⟩,⟨Z2016,(R Z5461 u91 91),Z2016,Z2016⟩,⟨(R u53 Z2818 53),Z6914,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4009 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,(R (R Z4852 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2191,(R Z5664 u109 109),Z2191,Z2191⟩,⟨(R u57 Z3011 57),(R (R Z7106 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4250 u87 87),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1544,(R Z5090 u91 91),Z1544,Z1544⟩,⟨Z2413,(R (R Z5790 u109 109) u114 114),Z2413,Z2413⟩,⟨Z3351,Z7299,Z3351,Z3351⟩⟩,⟨⟨Z917,(R Z4567 u114 114),Z917,Z917⟩,⟨Z1816,(R (R Z5277 u87 87) u109 109),Z1816,Z1816⟩,⟨Z2667,(R (R Z6492 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3601,Z7575,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R (R Z7642 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4658 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z5328,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2721 53),Z6749,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3864,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1203 u32 32),(R (R Z4794 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2052,(R (R Z5504 u91 91) u120 120),Z2052,Z2052⟩,⟨(R u57 Z2925 57),Z6962,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4038 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1419 u32 32),(R (R (R Z4872 u14 14) u78 78) u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2241,(R Z5697 u114 114),Z2241,Z2241⟩,⟨Z3093,Z7173,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z716 15),(R Z4350 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1640 96),Z5156,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u46 Z2458 46),(R (R Z5834 u109 109) u120 120),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3427,(R (R Z7410 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,Z7709,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1039 53),Z4698,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1963,Z5379,Z1963,Z1963⟩,⟨(R u117 Z2742 117),Z6816,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z277,(R Z3906 u87 87),Z277,Z277⟩,⟨(R u121 Z1279 121),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z5543 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),Z6998,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4151,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1473,(R (R Z4888 u14 14) u78 78),Z1473,Z1473⟩,⟨(R u46 Z2300 46),(R Z5731 u109 109),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7214 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4398 u114 114),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1698 65),(R (R Z5210 u87 87) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6018,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3536,(R (R Z7478 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3784,(R (R Z7767 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1103,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1103,Z1103⟩,⟨Z2002,(R Z5429 u91 91),Z2002,Z2002⟩,⟨(R u53 Z2762 53),Z6885,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R (R Z4840 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u46 Z2149 46),Z5571,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2975 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4218 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5058 u87 87) u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u46 (R Z2370 u14 14) 46),Z5772,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨(R Z3260 u128 128),Z7276,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z879,Z4509,Z879,Z879⟩,⟨Z1765,(R (R Z5250 u87 87) u109 109),Z1765,Z1765⟩,⟨Z2639,(R (R Z6289 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3582,Z7522,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3829,(R (R (R Z7811 u64 64) u108 108) u128 128),(R u68 Z167 68)⟩,⟨Z1130,(R (R (R Z4777 u14 14) u78 78) u87 87),Z1130,Z1130⟩,⟨Z2022,(R (R Z5467 u91 91) u114 114),Z2022,Z2022⟩,⟨(R u53 Z2822 53),Z6921,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4016 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1349,(R (R Z4856 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2198,(R Z5674 u114 114),Z2198,Z2198⟩,⟨(R u57 Z3015 57),Z7119,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4283 u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u15 Z1565 15),(R Z5101 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2417 15),(R Z5796 u114 114),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3357,(R (R Z7331 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z940,(R Z4575 u120 120),Z940,Z940⟩,⟨(R u4 Z1825 4),(R (R Z5287 u87 87) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2675,(R Z6584 u108 108),Z2675,Z2675⟩,⟨Z3620,Z7579,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,Z7657,(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R Z4677 u114 114) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z5336 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),Z6764,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3874,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1222 96),(R (R Z4798 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2061,Z5522,Z2061,Z2061⟩,⟨(R u57 Z2929 57),Z6969,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z476,(R (R Z4042 u14 14) u78 78),Z476,Z476⟩,⟨(R u96 Z1433 96),(R (R (R Z4876 u14 14) u78 78) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2250,(R Z5704 u120 120),Z2250,Z2250⟩,⟨(R Z3102 u108 108),Z7179,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4361 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1649 96),(R Z5171 u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u46 Z2467 46),(R Z5838 u114 114),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3470,Z7431,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,Z7720,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4713 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1974 u110 110),(R Z5392 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2748 117),Z6827,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z291,Z3963,Z291,Z291⟩,⟨Z1290,(R (R Z4816 u14 14) u78 78),Z1290,Z1290⟩,⟨(R u57 Z2100 57),Z5549,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2946,Z7007,Z2946,Z2946⟩⟩,⟨⟨(R Z541 u79 79),Z4182,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1485,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1485,Z1485⟩,⟨Z2313,Z5744,Z2313,Z2313⟩,⟨(R Z3209 u110 110),Z7235,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4414,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1726,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6097 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3542,Z7493,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3791,(R (R Z7775 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1114,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1114,Z1114⟩,⟨Z2007,(R Z5447 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2789 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3994 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,(R (R Z4844 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2182,Z5579,Z2182,Z2182⟩,⟨(R u121 Z2982 121),Z7071,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4234 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1528 96),(R Z5066 u87 87),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2404,(R Z5778 u114 114),Z2404,Z2404⟩,⟨Z3321,(R (R (R Z7286 u64 64) u108 108) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z888,Z4543,Z888,Z888⟩,⟨Z1789,(R Z5255 u87 87),Z1789,Z1789⟩,⟨Z2658,(R (R Z6346 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3587,Z7540,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,(R (R Z7831 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1137,(R (R (R Z4781 u14 14) u78 78) u87 87),Z1137,Z1137⟩,⟨Z2026,(R Z5476 u91 91),Z2026,Z2026⟩,⟨(R (R Z2857 u87 87) u120 120),(R (R Z6931 u64 64) u128 128),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4023 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1364,Z1364⟩,⟨Z2214,(R (R Z5681 u109 109) u114 114),Z2214,Z2214⟩,⟨(R u121 Z3036 121),Z7134,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4303,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u15 Z1569 15),(R Z5107 u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u15 Z2421 15),Z5809,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3376,Z7353,Z3376,Z3376⟩⟩,⟨⟨(R Z967 u91 91),Z4594,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5296 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,(R (R Z6626 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3637,(R (R Z7596 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R (R Z7622 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),Z4614,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R Z5304 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2701,Z6716,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z176 1),Z3841,(R (R (R Z7847 u64 64) u108 108) u128 128),(R u1 Z176 1)⟩,⟨Z1154,(R (R Z4787 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2033,(R (R Z5483 u91 91) u109 109),Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z6937,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4029 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1403,(R (R Z4865 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2234,(R Z5689 u120 120),Z2234,Z2234⟩,⟨Z3072,(R (R Z7151 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z709 15),(R Z4321 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1583 96),(R Z5130 u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5822 u109 109),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3413,Z7367,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R Z7679 u108 108),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z4684 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u46 Z1935 46),Z5362,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2732 53),Z6790,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3880,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1248 57),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,(R Z5528 u120 120),Z2078,Z2078⟩,⟨(R u121 Z2934 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4048 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1450,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1450,Z1450⟩,⟨Z2259,Z5715,Z2259,Z2259⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7191,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4374,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5193 u87 87) u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5954,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3493,Z7450,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R (R Z7732 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R (R Z4752 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1984,(R Z5403 u114 114),Z1984,Z1984⟩,⟨(R u53 Z2755 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z3982 u14 14) u78 78) u87 87),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1302,(R (R Z4821 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z5557,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4198 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1498,(R (R Z4897 u14 14) u78 78),Z1498,Z1498⟩,⟨(R u46 Z2353 46),(R Z5757 u120 120),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3235 u64 64),Z7248,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4481 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5227 u87 87) u109 109),Z1743,Z1743⟩,⟨Z2583,(R Z6150 u108 108),Z2583,Z2583⟩,⟨Z3566,Z7502,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3805,(R Z7788 u108 108),(R u68 Z160 68)⟩,⟨Z1119,(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),Z1119,Z1119⟩,⟨Z2012,(R Z5453 u91 91),Z2012,Z2012⟩,⟨(R u53 Z2809 53),Z6908,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4004 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,(R (R Z4849 u14 14) u78 78),Z1336,Z1336⟩,⟨(R Z2187 u110 110),(R Z5659 u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3002 57),Z7086,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4246 u87 87),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u96 Z1537 96),(R Z5080 u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u15 Z2410 15),Z5786,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3337,Z7296,Z3337,Z3337⟩⟩,⟨⟨(R Z913 u114 114),Z4564,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1813,(R (R Z5273 u87 87) u120 120),Z1813,Z1813⟩,⟨Z2663,(R (R Z6489 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3595,(R (R (R Z7560 u64 64) u108 108) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R (R Z7632 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z4642 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),(R (R Z5319 u91 91) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2716 u114 114),(R (R Z6730 u64 64) u128 128),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3860,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1189,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1189,Z1189⟩,⟨Z2040,(R Z5492 u91 91),Z2040,Z2040⟩,⟨(R u57 Z2920 57),Z6949,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),(R (R Z4869 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2238 u108 108),(R (R Z5694 u114 114) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3076,(R (R (R Z7166 u64 64) u108 108) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z713 15),(R Z4342 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1635 96),(R Z5151 u114 114),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z5827 u109 109) u114 114),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3420,(R (R (R Z7391 u64 64) u108 108) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,Z7688,(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R Z4692 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1951,(R Z5374 u109 109),Z1951,Z1951⟩,⟨(R u117 Z2738 117),Z6800,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R u121 Z1268 121),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2082 u120 120),Z5539,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2938 121),Z6989,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z499 15),Z4134,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1470,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1470,Z1470⟩,⟨Z2268,(R (R Z5726 u109 109) u114 114),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7197 u108 108),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4393,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u65 Z1689 65),(R Z5201 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5978,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3530,Z7458,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R (R Z7753 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z4757 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1998,(R Z5419 u91 91),Z1998,Z1998⟩,⟨(R u53 Z2759 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3987 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1312,(R (R Z4825 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2140,(R Z5566 u114 114),Z2140,Z2140⟩,⟨(R u57 Z2955 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4210 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,(R (R Z4901 u14 14) u78 78),Z1507,Z1507⟩,⟨(R u46 Z2360 46),(R (R Z5764 u109 109) u120 120),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3257,Z7262,Z3257,Z3257⟩⟩,⟨⟨Z864,Z4494,Z864,Z864⟩,⟨(R Z1762 u114 114),(R Z5233 u87 87),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2623,Z6260,Z2623,Z2623⟩,⟨Z3575,Z7513,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3826,(R (R Z7796 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1126,(R (R (R Z4774 u14 14) u78 78) u87 87),Z1126,Z1126⟩,⟨Z2018,(R Z5462 u91 91),Z2018,Z2018⟩,⟨(R u53 Z2819 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4010 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1340,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1340,Z1340⟩,⟨Z2193,Z5665,Z2193,Z2193⟩,⟨(R u57 Z3012 57),Z7107,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4274,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1551 u78 78),(R Z5092 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2414 15),(R (R Z5792 u109 109) u120 120),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3352,Z7304,Z3352,Z3352⟩⟩,⟨⟨Z922,Z4570,Z922,Z922⟩,⟨Z1817,(R Z5283 u87 87),Z1817,Z1817⟩,⟨Z2668,Z6500,Z2668,Z2668⟩,⟨Z3602,Z7576,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7644,(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4662,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z5329,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2722 53),Z6753,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3866,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z4795 u14 14) u78 78) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2056,(R Z5507 u91 91),Z2056,Z2056⟩,⟨(R u57 Z2926 57),Z6964,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4039 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1420 u32 32),(R (R Z4873 u14 14) u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2243,(R Z5698 u120 120),Z2243,Z2243⟩,⟨(R (R Z3099 u108 108) u128 128),Z7176,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4353 u91 91) u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1643 96),(R (R Z5168 u109 109) u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2459,(R Z5835 u109 109),Z2459,Z2459⟩,⟨Z3462,Z7421,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,Z7712,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),Z4700,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1966,Z5381,Z1966,Z1966⟩,⟨(R u117 Z2744 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3910,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5544,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z6999,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,(R Z4166 u114 114),Z517,Z517⟩,⟨Z1475,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1475,Z1475⟩,⟨(R u46 Z2302 46),(R Z5734 u120 120),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3206 u128 128),Z7217,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4402,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1700 65),(R (R (R Z5214 u87 87) u91 91) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6022,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3538,(R (R (R Z7482 u64 64) u108 108) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3786,(R (R Z7768 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1105,(R (R Z4761 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2003,(R Z5430 u91 91),Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z6886,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1319,Z1319⟩,⟨Z2151,(R (R Z5573 u114 114) u120 120),Z2151,Z2151⟩,⟨(R u121 Z2976 121),Z7053,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4226 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5059 u87 87),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u46 (R Z2371 u14 14) 46),Z5773,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨(R Z3261 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z882,(R Z4529 u114 114),Z882,Z882⟩,⟨Z1782,(R Z5251 u87 87),Z1782,Z1782⟩,⟨Z2645,(R (R Z6292 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3583,Z7523,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R (R Z7817 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1132,(R (R (R (R Z4778 u14 14) u78 78) u87 87) u114 114),Z1132,Z1132⟩,⟨Z2023,(R (R Z5469 u91 91) u120 120),Z2023,Z2023⟩,⟨(R u117 Z2843 117),Z6923,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z387,(R (R (R Z4017 u14 14) u78 78) u109 109),Z387,Z387⟩,⟨Z1358,(R (R Z4857 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2204,(R Z5676 u120 120),Z2204,Z2204⟩,⟨(R u121 Z3026 121),(R Z7123 u108 108),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4289 u114 114),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1566,Z5103,Z1566,Z1566⟩,⟨Z2418,(R Z5798 u120 120),Z2418,Z2418⟩,⟨Z3359,Z7340,Z3359,Z3359⟩⟩,⟨⟨Z942,Z4579,Z942,Z942⟩,⟨(R u4 Z1827 4),(R (R (R Z5288 u87 87) u109 109) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2677,Z6592,Z2677,Z2677⟩,⟨Z3632,Z7585,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R (R Z7659 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z4678 u114 114) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5338,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z6776,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3875,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R (R Z4799 u14 14) u78 78) u91 91),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2065,Z5523,Z2065,Z2065⟩,⟨(R u121 Z2930 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z482,(R (R Z4043 u14 14) u78 78),Z482,Z482⟩,⟨(R u96 Z1438 96),(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2252,Z5706,Z2252,Z2252⟩,⟨(R (R Z3103 u108 108) u128 128),Z7180,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4362 u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1653 96),(R Z5182 u114 114),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u46 Z2469 46),(R (R Z5839 u114 114) u120 120),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3471,(R (R Z7433 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3745,(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4714 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u110 110),(R Z5394 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2751 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z297,(R (R Z3977 u14 14) u78 78),Z297,Z297⟩,⟨Z1293,(R (R Z4817 u14 14) u78 78),Z1293,Z1293⟩,⟨(R u57 Z2102 57),(R Z5551 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4189 u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1487,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1487,Z1487⟩,⟨Z2321,Z5745,Z2321,Z2321⟩,⟨Z3211,(R (R Z7237 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z811,Z4418,Z811,Z811⟩,⟨Z1729,(R (R Z5219 u87 87) u91 91),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3543,Z7495,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3792,Z7779,(R u4 Z151 4)⟩,⟨Z1115,(R (R Z4765 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2008,(R (R Z5448 u91 91) u114 114),Z2008,Z2008⟩,⟨(R (R Z2805 u114 114) u120 120),Z6901,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3995 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1329,Z1329⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5582 u120 120),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z2998 u114 114),(R Z7077 u108 108),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4237 u87 87) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1530 96),(R (R Z5069 u87 87) u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u15 Z2405 15),(R Z5779 u120 120),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3323,(R (R Z7291 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z890,Z4546,Z890,Z890⟩,⟨Z1790,(R (R Z5260 u87 87) u109 109),Z1790,Z1790⟩,⟨Z2659,(R (R Z6348 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3589,Z7544,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,(R (R Z7832 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1146,(R (R (R Z4782 u14 14) u78 78) u87 87),Z1146,Z1146⟩,⟨Z2027,(R Z5478 u91 91),Z2027,Z2027⟩,⟨Z2878,Z6933,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4024 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1366,(R (R Z4861 u14 14) u78 78),Z1366,Z1366⟩,⟨Z2215,(R (R Z5683 u109 109) u120 120),Z2215,Z2215⟩,⟨(R u121 Z3037 121),(R (R Z7136 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4305,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u15 Z1570 15),Z5108,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2432,(R Z5812 u120 120),Z2432,Z2432⟩,⟨Z3378,Z7356,Z3378,Z3378⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z4597 u114 114),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u4 Z1836 4),(R Z5297 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2683,(R (R (R Z6685 u64 64) u108 108) u128 128),Z2683,Z2683⟩,⟨Z3641,Z7599,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R Z7624 u108 108),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R Z4624 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z5311 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6717,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3854,(R (R (R Z7848 u64 64) u108 108) u128 128),(R u1 Z180 1)⟩,⟨Z1155,(R (R Z4788 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2035,(R (R Z5485 u91 91) u109 109),Z2035,Z2035⟩,⟨(R u57 Z2914 57),Z6938,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4032 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1404,(R (R Z4866 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2235,Z5691,Z2235,Z2235⟩,⟨(R Z3073 u64 64),Z7156,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4330 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5135,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z5823 u109 109) u114 114),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3415,(R (R Z7369 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R (R (R Z7681 u64 64) u108 108) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z4686 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z5365 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2735 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z251,Z3881,Z251,Z251⟩,⟨(R u57 Z1250 57),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2079 u120 120),Z5531,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2935 121),Z6983,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4122 u87 87),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1453,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1453,Z1453⟩,⟨Z2264,Z5723,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7192,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4378,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5194 u87 87),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5962,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3495,(R (R Z7452 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,Z7738,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1088,Z1088⟩,⟨Z1986,Z5410,Z1986,Z1986⟩,⟨(R u53 Z2756 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R (R (R Z3984 u14 14) u78 78) u87 87),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1305,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1305,Z1305⟩,⟨(R u121 Z2125 121),(R Z5559 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),(R Z7028 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4200 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1499,Z1499⟩,⟨(R u46 Z2354 46),Z5759,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3237,Z7254,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z845 65),(R Z4482 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,(R Z5228 u87 87),Z1749,Z1749⟩,⟨Z2584,(R (R Z6166 u64 64) u128 128),Z2584,Z2584⟩,⟨Z3568,Z7510,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R Z7789 u108 108),(R u68 Z161 68)⟩,⟨Z1123,(R (R (R Z4770 u14 14) u78 78) u87 87),Z1123,Z1123⟩,⟨Z2013,(R (R Z5456 u91 91) u109 109),Z2013,Z2013⟩,⟨(R u53 Z2810 53),Z6909,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4006 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,(R (R Z4850 u14 14) u78 78),Z1337,Z1337⟩,⟨(R (R Z2188 u108 108) u110 110),Z5660,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u57 Z3003 57),(R Z7090 u108 108),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,(R Z4248 u87 87),Z599,Z599⟩,⟨(R u96 Z1539 96),Z5081,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u15 Z2411 15),Z5787,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3339,Z7297,Z3339,Z3339⟩⟩,⟨⟨(R Z914 u114 114),(R Z4565 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1814,(R Z5275 u87 87),Z1814,Z1814⟩,⟨Z2665,(R (R Z6490 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3596,(R (R Z7565 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3684,Z7633,(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4644 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z5320 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2717 u120 120),Z6742,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3861,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1192,(R (R Z4792 u14 14) u78 78),Z1192,Z1192⟩,⟨Z2044,(R Z5493 u91 91),Z2044,Z2044⟩,⟨(R u57 Z2921 57),Z6957,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z436,(R (R (R Z4036 u14 14) u78 78) u120 120),Z436,Z436⟩,⟨(R Z1417 u32 32),(R (R (R Z4870 u14 14) u78 78) u114 114),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2239 u108 108),(R Z5695 u114 114),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3078 u64 64),(R (R Z7171 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4345 u91 91) u114 114),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1637 96),(R Z5153 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,(R Z5830 u109 109),Z2454,Z2454⟩,⟨Z3422,(R (R Z7396 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R (R Z7696 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u53 Z1036 53),(R Z4694 u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1954,(R Z5376 u114 114),Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z6804,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3885,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z5540,Z2083,Z2083⟩,⟨(R u121 Z2939 121),Z6990,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z505 15),Z4142,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1471,(R (R Z4886 u14 14) u78 78),Z1471,Z1471⟩,⟨(R u46 Z2296 46),(R (R Z5728 u109 109) u120 120),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R Z3180 u64 64),Z7199,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z758,Z4394,Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5205 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6002,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3531,(R (R Z7460 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R (R Z7758 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R (R Z4758 u14 14) u78 78),Z1100,Z1100⟩,⟨Z2000,(R Z5421 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2760 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3988 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R (R Z4838 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u46 Z2141 46),(R Z5568 u120 120),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2956 57),Z7038,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4214 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1509,(R (R Z4902 u14 14) u78 78),Z1509,Z1509⟩,⟨(R u46 Z2362 46),(R Z5766 u109 109),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3258 u128 128),(R (R Z7264 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z875,(R Z4498 u120 120),Z875,Z875⟩,⟨(R Z1763 u114 114),(R Z5234 u87 87),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2634,(R Z6273 u108 108),Z2634,Z2634⟩,⟨Z3577,Z7514,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3827,(R (R Z7802 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1127,(R (R (R Z4775 u14 14) u78 78) u87 87),Z1127,Z1127⟩,⟨Z2020,(R (R Z5465 u91 91) u109 109),Z2020,Z2020⟩,⟨(R u53 Z2820 53),Z6917,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4011 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,(R (R Z4854 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2194,Z5670,Z2194,Z2194⟩,⟨(R u57 Z3013 57),Z7108,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z618,Z4275,Z618,Z618⟩,⟨Z1553,(R (R Z5094 u91 91) u109 109),Z1553,Z1553⟩,⟨Z2415,(R Z5794 u109 109),Z2415,Z2415⟩,⟨Z3353,(R (R Z7306 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z926,(R Z4573 u120 120),Z926,Z926⟩,⟨Z1818,(R (R Z5285 u87 87) u109 109),Z1818,Z1818⟩,⟨Z2670,(R (R Z6566 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3603,(R (R Z7577 u64 64) u128 128),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,Z7650,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4668,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z5330,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2723 53),Z6761,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1208 u32 32),(R (R Z4796 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2058,(R Z5508 u91 91),Z2058,Z2058⟩,⟨(R u57 Z2927 57),Z6965,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z464,(R (R Z4040 u14 14) u78 78),Z464,Z464⟩,⟨(R u96 Z1431 96),(R (R Z4874 u14 14) u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2245,Z5699,Z2245,Z2245⟩,⟨(R Z3100 u128 128),Z7177,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4354 u91 91) u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1644 96),(R Z5169 u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2461,(R Z5836 u109 109),Z2461,Z2461⟩,⟨Z3465,(R (R Z7422 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,Z7715,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z4702,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u110 110),(R Z5382 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2745 117),Z6818,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,(R Z3914 u91 91),Z281,Z281⟩,⟨(R Z1282 u91 91),(R (R Z4814 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2097 57),(R Z5545 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2944 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,(R Z4174 u120 120),Z523,Z523⟩,⟨Z1476,(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),Z1476,Z1476⟩,⟨(R u46 Z2304 46),Z5736,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7220,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4406 u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1706,(R (R Z5215 u87 87) u91 91),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6033,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3539,(R (R Z7487 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3787,(R Z7771 u108 108),(R u4 Z147 4)⟩,⟨Z1108,(R (R (R Z4762 u14 14) u78 78) u114 114),Z1108,Z1108⟩,⟨Z2004,(R Z5443 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2787 117),Z6898,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,(R (R Z4842 u14 14) u78 78),Z1320,Z1320⟩,⟨(R u46 Z2154 46),(R Z5574 u114 114),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2978 121),Z7065,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4229 u87 87) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5061 u87 87),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2401,(R (R Z5775 u114 114) u120 120),Z2401,Z2401⟩,⟨Z3263,(R (R Z7282 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z885,(R Z4538 u120 120),Z885,Z885⟩,⟨Z1787,(R (R Z5252 u87 87) u114 114),Z1787,Z1787⟩,⟨Z2646,Z6318,Z2646,Z2646⟩,⟨Z3585,(R (R Z7530 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3831,(R (R Z7822 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1134,(R (R (R Z4779 u14 14) u78 78) u87 87),Z1134,Z1134⟩,⟨Z2024,(R Z5471 u91 91),Z2024,Z2024⟩,⟨(R u117 Z2844 117),Z6924,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R (R Z4858 u14 14) u78 78),Z1361,Z1361⟩,⟨Z2210,Z5677,Z2210,Z2210⟩,⟨(R u121 Z3027 121),(R (R Z7127 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4290 u114 114),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u15 Z1567 15),Z5104,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2419 15),Z5800,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3373,(R (R Z7342 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4583,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u4 Z1828 4),(R (R Z5290 u87 87) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,(R (R Z6597 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3633,(R (R Z7587 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R (R Z7666 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z4680 u114 114) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z5339,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z225,Z3876,Z225,Z225⟩,⟨Z1235,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1235,Z1235⟩,⟨Z2067,(R Z5524 u109 109),Z2067,Z2067⟩,⟨(R u121 Z2931 121),Z6973,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4044 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1439 96),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2254,Z5708,Z2254,Z2254⟩,⟨(R (R Z3104 u108 108) u128 128),Z7185,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4363 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5189 u120 120),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2472,(R Z5842 u114 114),Z2472,Z2472⟩,⟨Z3472,(R Z7439 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3746,(R Z7724 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z4722,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u110 110),(R Z5395 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2752 117),Z6831,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z3978 u14 14) u78 78),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1296,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1296,Z1296⟩,⟨(R u121 Z2112 121),Z5552,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2948 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4190 u87 87),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1495,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1495,Z1495⟩,⟨(R u46 Z2349 46),Z5750,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3232 u64 64),Z7238,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4473,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,(R (R Z5220 u87 87) u91 91),Z1734,Z1734⟩,⟨Z2576,(R (R Z6100 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3546,Z7499,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3794,(R (R Z7781 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1116,(R (R Z4766 u14 14) u78 78),Z1116,Z1116⟩,⟨Z2009,(R Z5449 u91 91),Z2009,Z2009⟩,⟨Z2806,Z6902,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3996 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R (R Z4846 u14 14) u78 78),Z1330,Z1330⟩,⟨(R (R Z2184 u108 108) u110 110),Z5586,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z2999,Z7079,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4238 u87 87) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1531,Z5076,Z1531,Z1531⟩,⟨Z2407,Z5781,Z2407,Z2407⟩,⟨Z3325,(R (R Z7292 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z895,(R Z4558 u109 109),Z895,Z895⟩,⟨Z1799,(R Z5265 u87 87),Z1799,Z1799⟩,⟨Z2660,Z6350,Z2660,Z2660⟩,⟨Z3591,(R (R Z7545 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3837,(R (R (R Z7836 u64 64) u108 108) u128 128),(R u68 Z173 68)⟩,⟨Z1150,(R (R (R Z4783 u14 14) u78 78) u87 87),Z1150,Z1150⟩,⟨Z2028,(R Z5479 u91 91),Z2028,Z2028⟩,⟨(R Z2880 u64 64),Z6934,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4025 u14 14) u78 78) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1367,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1367,Z1367⟩,⟨Z2230,(R Z5685 u109 109),Z2230,Z2230⟩,⟨(R u121 Z3039 121),Z7137,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4306,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1571,(R Z5111 u120 120),Z1571,Z1571⟩,⟨Z2433,Z5814,Z2433,Z2433⟩,⟨Z3380,Z7359,Z3380,Z3380⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z4599 u114 114),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5298 u87 87) u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2684,(R (R (R Z6686 u64 64) u108 108) u128 128),Z2684,Z2684⟩,⟨Z3642,Z7602,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31605 ok31605)
