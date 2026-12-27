import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s14421 : Store4 := (node (node (node (node (node (lf 155659) (lf 9002857885867424645268) (lf 8523817079) (lf 140754333827084)) (node (lf 1812127763) (lf 630853) (lf 17249042680) (lf 1022413883576811558)) (node (lf 158331889188880) (lf 14430134467) (lf 3375461) (lf 1153011673955860492)) (node (lf 103915460010125) (lf 23623090208) (lf 119858445107246) (lf 1153018272636338212))) (node (node (lf 1646745) (lf 1531963) (lf 1693419988264484920) (lf 1022435872601735188)) (node (lf 10201784466) (lf 1646665) (lf 3178773) (lf 140752723509296)) (node (lf 10847144907794660253730) (lf 135804653084887) (lf 3391859) (lf 140751448162318)) (node (lf 131404458762415) (lf 8121032807) (lf 8043699252721969889338) (lf 1153043562209460272))) (node (node (lf 1207006482650996746) (lf 68723570810925) (lf 1024123) (lf 140754333909014)) (node (lf 10805780631) (lf 15638143177) (lf 3277089) (lf 1022424880303865918)) (node (lf 7046832169) (lf 119311374549144) (lf 3473789) (lf 936853186030321684)) (node (lf 97318524526737) (lf 1958059) (lf 139652607492186) (lf 1153049061109858372))) (node (node (lf 3288473613) (lf 8523341883) (lf 1720444884832141406) (lf 1022424878290599968)) (node (lf 981886983751221386) (lf 14027432133) (lf 3342663) (lf 17181728976)) (node (lf 12550774955) (lf 6376087639) (lf 1785946) (lf 6493974574551758274586)) (node (lf 33538930286629) (lf 2023669) (lf 1022398488668962828) (lf 33538930286629)))) (node (node (node (lf 1335435) (lf 7986421799) (lf 1040503) (lf 1022424877082640398)) (node (lf 10403111059) (lf 13691846853) (lf 3211529) (lf 1022424878693253158)) (node (lf 12013838499) (lf 5973254165) (lf 3506533) (lf 1153024868095590412)) (node (lf 8707709976289488486540) (lf 7046996005) (lf 9371864819434403758126) (lf 936853187104063524))) (node (node (lf 1812045835) (lf 105016045559963) (lf 141303956283609) (lf 140754333892628)) (node (lf 1253401) (lf 5973286981) (lf 3293461) (lf 1022424879901212728)) (node (lf 1035923583082487970) (lf 9076798002144061571270) (lf 3252619) (lf 6789077440436839301140)) (node (lf 7010555477762724118670) (lf 136355080093864) (lf 9371909862027747311674) (lf 999913478834339896))) (node (node (lf 13758734477) (lf 12685107381) (lf 2072827) (lf 1022420479841370138)) (node (lf 12416393365) (lf 6107537483) (lf 3309861) (lf 124808530001988)) (node (lf 12416524455) (lf 1794139) (lf 3408255) (lf 140751448211476)) (node (lf 97318457376912) (lf 1663147) (lf 9150566957436944203852) (lf 1044953874765250648))) (node (node (lf 14026940559) (lf 17047216314) (lf 141304358953199) (lf 1044959918857977888)) (node (lf 12684845197) (lf 8707800064226900869260) (lf 3408207) (lf 140753059471464)) (node (lf 1417261) (lf 8523604055) (lf 2080894) (lf 140751448260634)) (node (lf 101716973740197) (lf 2023651) (lf 1022407284762116108) (lf 101716973740197)))) (node (node (node (lf 106663500726410) (lf 11511308765289616048152) (lf 16712130791) (lf 1022405086275698708)) (node (lf 14161240211) (lf 118210990497987) (lf 3178765) (lf 1044959919260631078)) (node (lf 3557138469) (lf 52232775721031) (lf 3285391) (lf 1153049057351761932)) (node (lf 26941189349391) (lf 57731273252903) (lf 138550545711156) (lf 936853187238281254))) (node (node (lf 10403045515) (lf 9224227824150620029082) (lf 141303956185305) (lf 1022421579084578838)) (node (lf 5972893719) (lf 14027399367) (lf 3277079) (lf 1044959920468590648)) (node (lf 1384489) (lf 729175) (lf 3449251) (lf 6493974571253223391252)) (node (lf 8781505959783715618958) (lf 136355079848104) (lf 126457528238156) (lf 1044949475376562236))) (node (node (lf 95667176464522) (lf 16980091067) (lf 2072701) (lf 1044959918455324698)) (node (lf 14564139161) (lf 14698504331) (lf 3277113) (lf 124808530018374)) (node (lf 15637749925) (lf 14967070875) (lf 1409068) (lf 1153006177068728342)) (node (lf 483379) (lf 17114718439) (lf 9372062994310682837068) (lf 483379))) (node (node (lf 14027071633) (lf 13624713411) (lf 9445881521099734106334) (lf 1022413883442593828)) (node (lf 12684894349) (lf 114912656949392) (lf 3391835) (lf 936831195260567564)) (node (lf 33538393350157) (lf 8523604055) (lf 102266124582956) (lf 936849888300695584)) (node (lf 101716973625493) (lf 1859795) (lf 1022420478901846028) (lf 101716973625493)))) (node (node (node (lf 1253521) (lf 136351858458792) (lf 16577781975) (lf 1022420479438716948)) (node (lf 12147925139) (lf 126457260597442) (lf 3293453) (lf 1022424879364341808)) (node (lf 94569275629730) (lf 122610110882003) (lf 3457393) (lf 936845489046159374)) (node (lf 105015240155307) (lf 9076843046387410583718) (lf 119859250413626) (lf 1153024870511509552))) (node (node (lf 13624369291) (lf 1548349) (lf 9445854497302812360920) (lf 1022435872735952918)) (node (lf 3825475609) (lf 14564270277) (lf 3244315) (lf 124808529936444)) (node (lf 3288670245) (lf 8120901705) (lf 3375485) (lf 1153011674492731412)) (node (lf 3288719401) (lf 1941707) (lf 126458199326806) (lf 999913479236993086))) (node (node (lf 1140973581) (lf 16980091053) (lf 17249050813) (lf 1022413883174158368)) (node (lf 14698111123) (lf 182524098199564) (lf 3277117) (lf 140752723689542)) (node (lf 3959791659) (lf 2072795) (lf 1523770) (lf 1153018271696814102)) (node (lf 12550824099) (lf 3014760) (lf 9372062999808240975958) (lf 12550824099))) (node (node (lf 1543675923) (lf 14161633475) (lf 141304359002361) (lf 124808529739812)) (node (lf 1548437) (lf 1728595) (lf 3375457) (lf 6493974566855176880140)) (node (lf 97318390243469) (lf 17047478490) (lf 138550008840236) (lf 1044949473497514016)) (node (lf 9002857885867424759972) (lf 16980582645) (lf 124808529543180) (lf 9002857885867424759972))))) (node (node (node (node (lf 286731) (lf 4228325415) (lf 8121147479) (lf 1022405085873045518)) (node (lf 10134659219) (lf 112163609419970) (lf 3416479) (lf 1022418281623388198)) (node (lf 10805772432) (lf 14430134419) (lf 3391845) (lf 936845488911941644)) (node (lf 6936768500368374268044) (lf 1892579) (lf 136351119769646) (lf 936849888569131044))) (node (node (lf 1646761) (lf 34638710399003) (lf 1693419988264353848) (lf 1022439171136667668)) (node (lf 117657945956498) (lf 4899528773) (lf 3195157) (lf 140754334122032)) (node (lf 127005338443943) (lf 122610110881943) (lf 3424627) (lf 1153043559927758862)) (node (lf 131403519221903) (lf 991337) (lf 9150503897146556252218) (lf 936852088934596664))) (node (node (lf 1207006484530069517) (lf 1423171021246464044) (lf 1040507) (lf 1022407285701640218)) (node (lf 12416393367) (lf 8560262142083443769540) (lf 3195173) (lf 124808529952830)) (node (lf 7046897705) (lf 136354006220952) (lf 3506557) (lf 1153029266679037972)) (node (lf 797232803100295312) (lf 1859787) (lf 136354877866086) (lf 140751448621126))) (node (node (lf 3288604689) (lf 8523341871) (lf 1720444884832141374) (lf 1022425977802244128)) (node (lf 10805797005) (lf 15906513101) (lf 3375437) (lf 1022439175700070488)) (node (lf 11611234443) (lf 778331) (lf 1884262) (lf 1153009475872096282)) (node (lf 33538930286613) (lf 2007267) (lf 1022399588180606988) (lf 33538930286613)))) (node (node (node (lf 1597579) (lf 4228177943) (lf 7986798679) (lf 124808529559566)) (node (lf 12013723795) (lf 1630279) (lf 3227913) (lf 124808529756198)) (node (lf 11476983971) (lf 186922882973764) (lf 3424615) (lf 999913475881549836)) (node (lf 8707709974640019669132) (lf 23891607620) (lf 102266661453876) (lf 140751448342564))) (node (node (lf 1812062219) (lf 103916399648923) (lf 141303956283577) (lf 1022405086409916438)) (node (lf 1677910037) (lf 7047028805) (lf 3162391) (lf 1022425979412856888)) (node (lf 126455112851618) (lf 9076770979996205891734) (lf 3375481) (lf 1153003977911222292)) (node (lf 8781505959783715651750) (lf 128108541313192) (lf 9371927876426256826426) (lf 140751448506424))) (node (node (lf 1215997189231337482) (lf 139100906021045) (lf 2089211) (lf 1022424877887946778)) (node (lf 14563877013) (lf 745547) (lf 3211559) (lf 1022435875822960708)) (node (lf 15637749927) (lf 12765696389844703002698) (lf 3441023) (lf 1153043560330412052)) (node (lf 97318323159184) (lf 9224444023323630321834) (lf 9371927886321861476428) (lf 140752388227166))) (node (node (lf 11879456909) (lf 17047216302) (lf 141304358953151) (lf 140752723378208)) (node (lf 1269901) (lf 6375923727) (lf 3473749) (lf 5903597691702104670220)) (node (lf 26941055131661) (lf 1040479) (lf 136353804124246) (lf 1153043560733065242)) (node (lf 101716973740181) (lf 2023635) (lf 1022408384273760268) (lf 101716973740181)))) (node (node (node (lf 204817) (lf 136901614280873) (lf 16712130775) (lf 1022407285298987028)) (node (lf 7748434236364146507923) (lf 127008023060679) (lf 3195149) (lf 140752723427366)) (node (lf 10773132750418941878306) (lf 52232775720983) (lf 3375473) (lf 6493974567954688507918)) (node (lf 34637904994343) (lf 1612353544764842022) (lf 8043699249423435006004) (lf 1044949473900167206))) (node (node (lf 11476787339) (lf 9224227824150619963546) (lf 141303956185273) (lf 1022424877619511318)) (node (lf 2214797333) (lf 14564270279) (lf 3326231) (lf 140752723574840)) (node (lf 2751782949) (lf 8120901719) (lf 3506553) (lf 6789122476433113088020)) (node (lf 8781505959233624260750) (lf 199019792515114) (lf 136353133035596) (lf 140751448539196))) (node (node (lf 11678122127) (lf 12685058221) (lf 25502392442) (lf 140752723329050)) (node (lf 1269787) (lf 981896882577490058) (lf 3309881) (lf 1022435875957178438)) (node (lf 12416589993) (lf 9224371956382669815962) (lf 1425454) (lf 6789122477532624715798)) (node (lf 12550840499) (lf 16040911023) (lf 9150566962934502342742) (lf 12550840499))) (node (node (lf 14027202705) (lf 14161584323) (lf 9445881521099734106302) (lf 1022418281489170468)) (node (lf 1319053) (lf 14027423888) (lf 3473755) (lf 1153003977374351372)) (node (lf 33538124849165) (lf 140202699612375) (lf 112161729380396) (lf 1153029267484344352)) (node (lf 134702591025317) (lf 1859763) (lf 1022421578413490188) (lf 134702591025317)))) (node (node (node (lf 1384593) (lf 136351858458776) (lf 2039929) (lf 1022421578950361108)) (node (lf 12147957909) (lf 1035945575462789314) (lf 3162383) (lf 124808529838128)) (node (lf 98967322140834) (lf 119311441748167) (lf 3482023) (lf 1153018271159943182)) (node (lf 105015240155303) (lf 9076870067985174806694) (lf 126456320278586) (lf 1153030368069730352))) (node (node (lf 7453250302387237781643) (lf 33539064504365) (lf 9445854497302812360888) (lf 1022439171270885398)) (node (lf 5972959257) (lf 15638012101) (lf 3178785) (lf 1022435875286089788)) (node (lf 3825541157) (lf 136903762043081) (lf 3391869) (lf 936849887495389204)) (node (lf 3288703017) (lf 1941675) (lf 138552827412566) (lf 8560262132181328658494))) (node (node (lf 2214731791) (lf 1135011022429913260) (lf 16980484285) (lf 1022418281220735008)) (node (lf 12550627467) (lf 1495237412451287052) (lf 3309885) (lf 124809066971224)) (node (lf 3959808043) (lf 2072781) (lf 119859250413626) (lf 936849887629606934)) (node (lf 12550824083) (lf 3014704) (lf 124807724097604) (lf 12550824083))) (node (node (lf 1812111379) (lf 8338874188302428700867) (lf 141304291885304) (lf 1022435873675477028)) (node (lf 1548429) (lf 712787) (lf 3408225) (lf 936836692818788364)) (node (lf 103915728511117) (lf 17047478486) (lf 102266258800686) (lf 140751448309792)) (node (lf 9002857885867424759956) (lf 16712114357) (lf 1022435872064864268) (lf 9002857885867424759956))))) (node (node (node (node (lf 548899) (lf 4228325399) (lf 991351) (lf 1022407284896333838)) (node (lf 12013707411) (lf 13423386818) (lf 3514795) (lf 1022420480646676518)) (node (lf 2617548835) (lf 981902380672499858) (lf 3424613) (lf 1153018271025725452)) (node (lf 8707709976289488486564) (lf 1859779) (lf 138550143057966) (lf 936852087592419364))) (node (node (lf 109962438312080) (lf 94905178124558541550665770) (lf 141303956299961) (lf 1044959918052671508)) (node (lf 117657945956498) (lf 5973286983) (lf 3227925) (lf 1022420481854636088)) (node (lf 127005338427555) (lf 119311441649815) (lf 3473779) (lf 1153049057485979662)) (node (lf 105015105904807) (lf 8121032777) (lf 9371864826031473524794) (lf 936853188446240824))) (node (node (lf 11610988683) (lf 1423205656064065580) (lf 1007707) (lf 1022408385213284378)) (node (lf 14563877015) (lf 1663051) (lf 3227941) (lf 1022435875420307518)) (node (lf 11342766245) (lf 1117012018962432152) (lf 3359103) (lf 999913476418420756)) (node (lf 97318457409704) (lf 1859755) (lf 139653412798566) (lf 1153049061244076102))) (node (node (lf 9731956877) (lf 140200551866543) (lf 14093884496544902398014) (lf 124808529707040)) (node (lf 1319067) (lf 14027432077) (lf 3457357) (lf 1044959922616074328)) (node (lf 12550791339) (lf 8523604059) (lf 2031736) (lf 1153018271965249562)) (node (lf 31339638464533) (lf 2007251) (lf 1022401787203895308) (lf 31339638464533)))) (node (node (node (lf 1597587) (lf 1515577) (lf 974951) (lf 1044959917650018318)) (node (lf 14161207443) (lf 5839069255) (lf 3260681) (lf 1022435873809694758)) (node (lf 12013854883) (lf 186922480205844) (lf 3457383) (lf 140751448145932)) (node (lf 8707709976289488437388) (lf 23891607588) (lf 112162266251316) (lf 1153018272770555942))) (node (node (lf 9597722763) (lf 105015911276699) (lf 136905641238745) (lf 1022407285433204758)) (node (lf 2214797335) (lf 7047159881) (lf 3211543) (lf 124808529903672)) (node (lf 126455515512999) (lf 9076798001593970114710) (lf 3408249) (lf 936833394820726804)) (node (lf 8781442908838841073806) (lf 1117020816129196200) (lf 117661435084876) (lf 936853188714676284))) (node (node (lf 95667176464522) (lf 12685107373) (lf 2056411) (lf 124808529657882)) (node (lf 12416458905) (lf 14698520779) (lf 3244337) (lf 1044959921273897028)) (node (lf 11879653541) (lf 12765696389844703002650) (lf 3473791) (lf 1153049057888632852)) (node (lf 1466419) (lf 16980484269) (lf 9150621000632472748108) (lf 140753059315816))) (node (node (lf 14026940557) (lf 4765294659) (lf 141304358887615) (lf 140754333990944)) (node (lf 1548443) (lf 183624750678030) (lf 3490133) (lf 6493893502061884063756)) (node (lf 33538393350181) (lf 6376087639) (lf 139652607492186) (lf 936845490254118944)) (node (lf 99517816152213) (lf 2023603) (lf 1022413881831981068) (lf 99517816152213)))) (node (node (node (lf 598033) (lf 136901614280857) (lf 17114783975) (lf 1022413882368851988)) (node (lf 1220629) (lf 127008023044291) (lf 3244301) (lf 1022418282294476848)) (node (lf 99517413499043) (lf 48934106488855) (lf 3408241) (lf 936836692953006094)) (node (lf 26941189316623) (lf 9076870068535266394310) (lf 112162668904506) (lf 140751448358950))) (node (node (lf 13624270987) (lf 9224218816401005428890) (lf 141303956054201) (lf 1022425977131155478)) (node (lf 3825410069) (lf 15638012103) (lf 3162395) (lf 140754334187576)) (node (lf 3288670247) (lf 8120901719) (lf 3187075) (lf 1153009475469443092)) (node (lf 1450033) (lf 1958125) (lf 139651667968076) (lf 936856487383826494))) (node (node (lf 11678113930) (lf 139100905971885) (lf 208915598884924) (lf 1022407286104293408)) (node (lf 1270064574753816586) (lf 1679437) (lf 3359035) (lf 1022439174492110918)) (node (lf 15637815465) (lf 16980336845) (lf 102266661453876) (lf 1153009475603660822)) (node (lf 12148170915) (lf 17114718383) (lf 9371927891819419615318) (lf 12148170915))) (node (node (lf 7674638256168252850316) (lf 13624729795) (lf 9445881521099733975230) (lf 1022420480512458788)) (node (lf 1548449) (lf 14027391120) (lf 3490139) (lf 936833394283855884)) (node (lf 103915728511147) (lf 139652943790294) (lf 117659287601196) (lf 1153030366995988512)) (node (lf 134702591025301) (lf 1728691) (lf 1022424876948422668) (lf 134702591025301)))) (node (node (node (lf 1646737) (lf 136351858360472) (lf 66527500640313) (lf 1022424877485293588)) (node (lf 98966248267922) (lf 126458200129735) (lf 3211535) (lf 1022435874480783408)) (node (lf 98967590576290) (lf 119311441748119) (lf 3506545) (lf 1153022669206519822)) (node (lf 97318524477583) (lf 1908841) (lf 138550948364346) (lf 999913478297468976))) (node (node (lf 1155085) (lf 68723570860085) (lf 9445854497302812229816) (lf 1044959918186889238)) (node (lf 5973155865) (lf 14564335817) (lf 3211553) (lf 1044959920737026108)) (node (lf 7046766629) (lf 136903762043033) (lf 3416479) (lf 1153022669609173012)) (node (lf 11215841098488869093392) (lf 1958115) (lf 136354072559706) (lf 1153030369411907652))) (node (node (lf 3288473615) (lf 1564735) (lf 9445872513900345131196) (lf 1022420480244023328)) (node (lf 14698111115) (lf 182524098150412) (lf 3350935) (lf 124809469624414)) (node (lf 11745468587) (lf 16913219788) (lf 1671244) (lf 936853186164539414)) (node (lf 837768498751226002) (lf 24696913968) (lf 124809066274904) (lf 837768498751226002))) (node (node (lf 3422724115) (lf 1613893) (lf 17249059068) (lf 1044959919126413348)) (node (lf 846764701211852940) (lf 745555) (lf 3490145) (lf 1153009474932572172)) (node (lf 130304812916909) (lf 6376071201) (lf 8043618181331607306286) (lf 1153043561135718432)) (node (lf 9002839869819446395028) (lf 16980549813) (lf 1044959917515800588) (lf 9002839869819446395028))))) (node (node (node (node (lf 1204363) (lf 3825524759) (lf 8523800663) (lf 1022413881966198798)) (node (lf 14161191059) (lf 13691822274) (lf 3178761) (lf 1022421580158320678)) (node (lf 11208532131) (lf 5973368901) (lf 3457381) (lf 1153022669072302092)) (node (lf 8707655931444491223180) (lf 1859747) (lf 139649654702126) (lf 1153024869706203172))) (node (node (lf 1006739467) (lf 105016045559987) (lf 136905775325369) (lf 140752723279892)) (node (lf 14362542231) (lf 7047028807) (lf 3277077) (lf 1022421581366280248)) (node (lf 95668787273890) (lf 122609976533143) (lf 3506547) (lf 5903633724897170210836)) (node (lf 105015105872015) (lf 136355080093896) (lf 8043744288718243676218) (lf 972891881070067768))) (node (node (lf 11611021453) (lf 103916399665325) (lf 1007675) (lf 1022413882771505178)) (node (lf 10805780629) (lf 630859) (lf 3260709) (lf 1022425980218163268)) (node (lf 11879653543) (lf 136354006106264) (lf 3383707) (lf 1044949472692207636)) (node (lf 97318457409680) (lf 2056395) (lf 139654889193596) (lf 999917878491463768))) (node (node (lf 11879456911) (lf 12819316910) (lf 1720444884831944766) (lf 1022435873407041568)) (node (lf 1269909) (lf 13758931085) (lf 3490125) (lf 1044959923018727518)) (node (lf 12550758563) (lf 778327) (lf 2064508) (lf 1044949473094860826)) (node (lf 33538661720085) (lf 2007219) (lf 1022405085738827788) (lf 33538661720085)))) (node (node (node (lf 1597603) (lf 8120639541) (lf 17114800375) (lf 140754333843470)) (node (lf 12013756563) (lf 12027736550504451858498) (lf 3326217) (lf 1022439172344627238)) (node (lf 1351717) (lf 1761367) (lf 3457387) (lf 1153043559793541132)) (node (lf 1433647) (lf 23891312676) (lf 126455917625396) (lf 936849888703348774))) (node (node (lf 10403029131) (lf 9224227824150620029098) (lf 136905641107641) (lf 1022418280549646358)) (node (lf 3825410071) (lf 13490512069) (lf 3227927) (lf 1022435875017654328)) (node (lf 126455515504802) (lf 1777753) (lf 3424633) (lf 1153006176934510612)) (node (lf 8781505959783715651726) (lf 1117020816129196200) (lf 119860458373196) (lf 999913479102775356))) (node (node (lf 9664848010) (lf 139100906021037) (lf 2056379) (lf 1022435873004388378)) (node (lf 14563942553) (lf 14698504387) (lf 3227961) (lf 140752723673156)) (node (lf 12416524453) (lf 14967070923) (lf 3506559) (lf 936833394954944534)) (node (lf 3959857203) (lf 15906480301) (lf 9371981929517390020684) (lf 3959857203))) (node (node (lf 11879587985) (lf 13356277955) (lf 141304358756543) (lf 1022408385884373028)) (node (lf 1319061) (lf 14027423944) (lf 3359067) (lf 5682263784414951669772)) (node (lf 26941055082509) (lf 8523604059) (lf 98967589650476) (lf 1153018272367902752)) (node (lf 103916265447589) (lf 2056419) (lf 1022418279878557708) (lf 103916265447589)))) (node (node (node (lf 1188989886728962064) (lf 101716906541208) (lf 17114783959) (lf 1022418280415428628)) (node (lf 1243022086067363858) (lf 117661167575234) (lf 3260685) (lf 1022420481317765168)) (node (lf 99517413531813) (lf 52232641372183) (lf 3441009) (lf 1153009475066789902)) (node (lf 34637770711055) (lf 9076870068535266394278) (lf 117660227125306) (lf 1153022671488221232))) (node (node (lf 11476885643) (lf 9224227823600260169882) (lf 136904835801273) (lf 124808529625110)) (node (lf 5972893717) (lf 14027399365) (lf 3195163) (lf 1022424880169648188)) (node (lf 7046766631) (lf 991321) (lf 3219847) (lf 936838892378947604)) (node (lf 3288719405) (lf 1941731) (lf 119861129461846) (lf 972891881472720958))) (node (node (lf 1187857) (lf 16980091061) (lf 141304224719037) (lf 1022408385615937568)) (node (lf 12550627475) (lf 182524098199620) (lf 3244349) (lf 1044959921408114758)) (node (lf 15637881001) (lf 1794253) (lf 1474612) (lf 936839992024809494)) (node (lf 12148170899) (lf 139654017630382) (lf 9150621006130030886998) (lf 12148170899))) (node (node (lf 1204243) (lf 14161600707) (lf 9408965512754617893054) (lf 1022424878559035428)) (node (lf 1220749) (lf 114912656949392) (lf 3318163) (lf 1153006176397639692)) (node (lf 103915728511141) (lf 14967062742) (lf 126455380754476) (lf 999913477223727136)) (node (lf 6936804533563976614036) (lf 9224480056518695862450) (lf 1022425976460066828) (lf 6936804533563976614036)))) (node (node (node (lf 1384601) (lf 1116994424494424216) (lf 1693419988264484952) (lf 124808529608724)) (node (lf 1252047977019793426) (lf 126458200121538) (lf 3244303) (lf 1044959919931719728)) (node (lf 6912598055) (lf 122610110881991) (lf 3359091) (lf 999913476015767566)) (node (lf 105015240155279) (lf 860263) (lf 139650460008506) (lf 140751448440880))) (node (node (lf 1206988890464952330) (lf 68723570860077) (lf 9187586568371679461560) (lf 140752723296278)) (node (lf 10268893333) (lf 15638077641) (lf 3244321) (lf 140752723607612)) (node (lf 3825606697) (lf 136354006221000) (lf 3441021) (lf 936852086518677524)) (node (lf 97318524526761) (lf 1958091) (lf 138553095848026) (lf 999913479639646276))) (node (node (lf 2214731789) (lf 4228341807) (lf 2089087) (lf 1022421579755667488)) (node (lf 14698373275) (lf 14027432139) (lf 3211591) (lf 127558584238184)) (node (lf 11611234467) (lf 1826911) (lf 1753174) (lf 140751448227862)) (node (lf 1482805) (lf 1666398940255895602) (lf 1022395190134030348) (lf 1482805))) (node (node (lf 5570207763) (lf 598085) (lf 17249059064) (lf 140752723410980)) (node (lf 1318945) (lf 14698602707) (lf 3514795) (lf 936838891842076684)) (node (lf 130304007577741) (lf 23623090264) (lf 112161863598126) (lf 1153049058693939232)) (node (lf 9002857884217955877012) (lf 2023543) (lf 140752723214348) (lf 9002857884217955877012))))))
set_option maxRecDepth 524288 in
private def p14421 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54c0e448b780f6019245ac02300360bd2459c2a7091522c601181c8909f0ee41e481848a3f02fc427450d8a1a147a047c08f07ed22be084811a828b051409343af886e0eba264c01b07550c9e19382968973000402044b5899212a2257c82f0939124604080d5013e12bc25c4065805200fc06a84b50921013e0168065009d22b60b0884b049a074c0ec8189031622ae0a6811a8b23053c08c457980de1f92120c2410b2215e411d859c9153123c29548a780ba016c3b648a5819207fa451c6d30d1a0e4437248a189ee152a44fc105022522760bc81189137079c33c48978c4a079c33e4867833e019c0e14231846a219c118489382c2225c449489982c208ca44bc3e70469225600c81c885b70b2416d4893879a093c22e422f82c209341174891879a11720e7c23d039d223e1fe845c911b11bc0d9488b82ba0622444c15d035d221e0ae83ca869b0bf41a6488585020e3a3fec2490ff9133626684cf0421220e2078474910300b4008487f88220e6a285c50b072521f626b84a5012d1306260810090f70f240c44879818a029a40ac149025911b6236846b102a1fda43bc01d020521d6066821c90e7006417b487183a607ea425c24d109521be251848890db00641a3430b85f60c2a435c161045d21a60e983f690cf0594135486582c21ff2431c1150309218620a83d108e1217e2a2846090bb0f4c1ca485b89da150a42cc33105f60a0418582d709ca13aa42bc3d1082a0e6c1ca814b07612156050832a90a7052c093485180620132427c083014121360ab83aa9097058411a4849849208d2423c153042d21160b2822e908700c402a4805900a1152241c48308a5202e018804e90130f543f6c40f08e11fae03480528fc30cdc1bf457186860dfa2a3c155075514f6165834a8a6f0cdc20f453185020e2a297c06700a514a616487d08a4f11144044525889e1f8228dc1530fd5073e22381ce8a33054c2b845118186085a1e7c3cf1015140e0a787ec82f701ac0bd44ff8a7a140a247c547091d131e28884c6892f144424b44af8a5212ba252c529094913b627f84ec89cf13fc27343b38a360eca282c51b0a3113de298852e89c314c428244dd89ba138226dc4f709b5132627b84c8896f14dc25b43df8a4e0f7a28fc52507bd123e28f83de802f123c00b44898912005a243c487002d0896223822488a71104229434b888a0d2a1a6c445069913f622584fc90030514400481382c2204a3fec44f0ff91fee0a287fa8fcf055c3f34475889611d2239c44b08e511c6225847088ef112c23b4237889e08da1a9c44d06a509ee1c2827a87370e0c1cd439987060e621cbc383072d0e561c18394845f113c1174231889e08c2119c44f046508d6227823488bb112422e470182e205b43804797802e025c25184888f1b1e343cb82070eb1210614d838504ee0fda41fc3f7012620ea41ec3010606004241dc3c5078600ec4084839801a001c1694035806a013a40cc0d1042d0e4e20683928a77206429d4393823e0e4a41bc2cb0fa111562208454839f056c0e7483583ba0fda416c1330d21162e41a801689f3005c41a804289df13bc2a384f906fd14d640382d68a0f146c283448b8a52122c00b44ab8a6a12aa2b8c0cd1059148629e852107bd09061208571047a15ba120c23f0482162a251c537094520d64178488906701e404f483186ce17523ffc0c50141124e3ff84928a4714c429183de893714d424d482f8a6e124a416c06f004920ae15e8438905301c40124827892614dc25644c58a521312412c0690049208e0688024902f112c1ea88169043112c20a83d108e51196223826108c91f663ec84ee903f01bc081450d8a36143226ac4d50a71207601181ca9037113c22e83e7045d206629e84fa8a1f019c02744b58a6a12d2260c4c10403080400b44cf8a52133a269c4f709a50ece28783b289fb105c2384483890614ea246c44f02ca09941ea822f07da11da242c54709dd119e221846688cb10242324343890a13f219fc017091a08420e3c33f00420d0a0e2c1c700360712231c4430812098c231481784ca11ca094c383070e04a227ac48509e913c629e84f085e70bcc278481587ee00e413c80910021204e12783cd0309142e285854a90230e141c3801086e3101c1b8846089cb146c27245138a8a144a407c44308c5142e298850a901b01ac0e4480b8092062a230c44308c120261a582d9100f13bc2a384e2900b13bc2a385389007020c04e4801824e0f4c3f1448d89a20806288848c83ef07dc1f382008fff14dc25e408780be0402042c087010a0fda3fec1d3045d0ca61f683f506510c8618c832107ed1fee08381188ff3051c0a281848fef113c0b083ca8feb052401247f384ce0f5413447f1856a00920bdc17b03951fbe10e821707f607fa3f6c1ef042d1fae21987e9843a00841d747e7857e10cc1d744c38a6e130a3f1c1450fc51f9606681028fc7041c09547e182c2062c07582348fbf0afc01247dd80320d023edc2ff089a0d4c167829889ab151c26a421b84360dfa3ecc54709f10bce241854885df0bbc00e82f28faf074c0ff47d5807a043c0c547d386620dfa10dc54509f1073e0e78224822304441c742198436007c10c47d1888a0bf41a547cf84de0abc14245458a8e151214fc275053d0ea600c801f03950e9e1d380230751) (ReplayFast.packedGroup 6 0x1f7615e82f68dcf09cc14346e5862a027a353c07b03ca025a051c0c50646028a347c00f02351a1e00e87dc8ce710d40e3463180e61f7a30dc02b0095173626c88a307220df434744d98dca0df4373424580622042054c3c509b101de12283cd07c6096422e80a908f20f141f9838508a20d6c14385cd00ee062c455861b01ce07c404d809910960e0c3f186310ad113be17e84ee8c63028413486730d4e1a1c10386308f2f06cc0e4461b81fe0fcc1f180fd03f610d43cb881101b6186a3cbc0d70c3709a430d86c58ad219ce13085588c37186c36083090d89191604480a080ef0e1414385cd07e20fcc1f1816901d6011407b817903fe19cc4858811012601dc0a9851080ef0f8c1f981ff0f2e02cc1c28287102201dc04b84a7098e21bc4168919122e191444f867490df0f8c1f981ff0f2e0e0c2a382bf0d72247c3564797870a0a1c2c6861c8ce705e430b84330f2d185e48486730d4a079c30b479782f21e5c312861d0712184a3cbc3e307e607fc1f487971176008401182bd042e10fa3cbc89b0d7117361e2838702d206240c280eb008a03dc48585cd11b623ac08d868110ea008c40888bb00ee187c02787970d5a078c35c47978166025c25382010ca3016c30545cd87e60f8c0ef81fb041a10cc21a886f0d02129443a85cd0ca21a64325806300f61e5a43ac2a111762412328c4a50b9a136c184864e8b9b1854031891a89b701ec43e4245879a09641e2824501e60624122806f079a09641f184db07e603bc3f281fa89b70f1407984d9831622ac0c444998c2202dc333424586b61262054c35b0152091424cc2ef0cc909161e683e304b20f141f980f301de062c0c4814d115621d40fd421f83c602d404b40a9879a09641ad8385050e0f141c1816908a202a41d3821f031622ac24c80e703e2091435e86490d6e17c435282ab00be244c05c81430b1509161e68259078a087c0c580a9115611441ad849901ce077c1c2828702d2136c32585f500be00a4122803f092e136226dc45102d209640548383079a0e9c1e2821f03160534455835b0932039c0f885cd122a194224cc1df07060e9c1c2828702d2248c26d84990b9a17d224cc385050e12642e6861c89331264059805f007e000443e44db85de1b7a24cc4db0931248e1c183a70d7a0e1414385cd0d6d248615e88bc921b141427945cd87060e8c140839f0b99087e1c183e304b202a41d3835b070a0a1c1f9816908a203ac02280f702f207fc486821f1232247c35e86b7071219d248fc917123b01dc408491991be1ac2322c6850c8a01ec48b490d870a0a1c30e83e307e607fc10f86171212163210fc3f107e6054c10f80c3120f024c4084905920a1b7a416c907105a19f23f4c1e7113d02a61e683e304b20d6c1c28287078a0fcc1c1816908a206240c280eb008a03dc48580a911d605443f481fa894b02ec0598620815312944378681015224643588625029e2432054c0a9017602cc3108347057a187a48cc9190c2e187430a88db0556018c0ef891b8916135e26b824492332434011801f029e0d1c35483090d5d24361c3811b03be204403b887c89b7136c122490b878a0e0c1c387f9025521be35e86970d4a192430c86b70282018c46d80b300f60aac0ef8796894b0fcc1c383e3041a07ec08d8023003e04c4408834700ee129430c86b706121aea252c0b9041a21bc252890b11762432252c24509ae133c2528211012e1074310486f81721a7c36686250dca018c0f18097055221ba48bc0b3121221f643e8244922b1af41f9838707c6077c0fc8245113a13642fe84971227017c488c029007d22ae1c388aa921f032c1a3490d8c3e078c18486b692171abc35d81e30c412426484861903c2184a484c1e303ca19d2452c219114a0872483c13d026e19ba482c2ab0d91240e25284d69203017c2fc48ff85ce0a1a47ec06711e7067c0e448dd83e2236a348c3c507060e14158829b1176062c0c4814f00e62374479802480a300b402846818d021a7c09a86908d03050409b868091f7199436ec6db06fa1b7247cc39f0b851636140858c91b70e1c46d48f78712198247ac0ad013d23ce06188f187d20fc41c1838505320caa477c383070e04aa476c46f08fd23ae1c38151023523a633083090ccd239e1c2828491cb20bc01f48e385c20adc14148e1840e18aa46fc67307121aa246ec0d1004a054c0a7818685e301b4178482b87d20f8c15f882a91b7053c08d463b8daa1b8c18a863a91b30e0c010801f0755235e03982f481b3037406c801090a710044074345818a0c941598344900701c417847e1829204aa05fc083017e029229ec0bf10050e660a38155073110ae1cd885307291096212842b07ed14ae204880e884714ac21144ef89de14f23ecc7d90fc123561b9847691a70e8c20f48c5918a0e320e1c14d03852346462841e919f0b5c466c4e70a112016402853c9197139c28e48c987da07e227fc4ff0a2910861d1838d118a1082463c3a30715231627f852c9187075c04c81fa90ff06340c4811502c6004211ec23d08a9144e289846082270794089408d814a022e046808b07ed07661d5887f0761059e0ec8167046904861c8812091830afc17b48bf83e202721d7c2c1075d12ce26e84b28f370f4423b471b8f360bac38d48bd80e60bda45dc06d05e9225600f88949173)) (q (ReplayFast.packedGroup 6 0x179240bc04503151aae33a869702de17c2341c68307221aaa3e9c383070a0c9414d466f8cde0e24344478b923208d230ac8f70ca907ce0a881f303b30b040ec45ff83ca19ea2ecc61506121a622dfc67f0d4205bc2ff44c98706007600e84c882ef0e1c0bb859d829a046229bc6610bea192c02f80b30a6d091621e82c10a8d022604482448b2f08fc4374397857e0e5a2adc05f0166040229cc2bd1049108e3cf878b02de1c32200c40106ca0cdc42f842286530fb4194448592960efc46a43fd85620a6a168c2cd089a0f0c168891687f703bc0ff43e1889a24ec1a943ad85fa148a1d2c06d11810e5e1c183ac87170984295429787360e5c13a829686db054408c4333866e0cc42ec430b86c620c2166c2cd061624242298539090a0db2185c817059a0ccc1d2830b07150e9640b83fd126e156c2ae42cd8b2e157c42d859d059a0dcc1d2818f07f60ff41f0894d01be099a2cec90908a615062a084e5119a15722cbc5610b6e24222adc3570b7d14561128596890708942ad43a590b6205c1fd83fd07c20e942c287d3044a16721d2c3d9102d0e2e2ae83570ac109fe13f83a507150f661d183d909061452450c0fb05d1216e2b4836b11410c2e140845310b60c2a450c817066e2282179c2f3115124261fe8566914310044b088a111a514d617e8281061914a614082c90a6a14a2232c40908c9205e1fd85648fa7120440b453b88a614ec3e9428380f602cc14143b1856a05441d84863828a045c43148d1844a166a454c36f08c121661638858910f104c21f486d857e2422166c2cd129520d620784768fe7009c025426f85aa09ba045c0a70142104c045431d885e0c741fb45bb80d6072a16dc53105020b6a2dbc4530a7212144a0454384d608ba29bc58b122513de16483b288eb0fcc4a8423d8892221a0fac24f0479042608481f488db113c236444184be154a1cac41507290e8623887f308e9089643682fb088216ec2db8225080a0cdc229853f0a8613dc1a1853707420dfc4a385b88b7716dc22888348b6f110443682fb05fa16ec1ac85b690db0cdc20281d1088e22a22e3c2fd05f61752220c441044a08844a2841b06b2120211fc01d10d90896468823f0b8e10140e8822491a30d64220c8d1080a074422082250b7d1106468844092a7031448dc08b0141110619b840508820d6c2d748d1880a07441d18537123614b2454c8a911a5231e1e6847f12ad11960e8844706ca0bf4232485380c6130212ac3cd04a908fe13081d1047d14361b5837e872714341c9483588361202220c281118d0896220845312c6150429f850709ee089226ac295073508fe4ac8852844b0e8c41a415982b208fc4a984d50449231e1d188d1118d11964ae846492c7148c29f845292c31004230495f888a11844aec5230a95256e1d386e892b30e8c20084430a9a152c28384f7106a148a4abc3fd04ae11724aac3c10311037606e82d106a5254e11f845492a30f8c3fd81f8923f017448f4949882e0fda4a2c9490fe625124a7c0ed06a52536240847492970bfc1b9835291ab105c46a480f8a46152c4074949882e0dcc23a48b1803a22c24a3c35f10c125161b984fc928711bc11b442b852a10aa435c24f10d51f661b187d9128121161328844872b0f441ca4887879a01dc443494186c620da465c2d911960f6a49fc183127b03dc0fb493b87860fda48bc88f07ed21260e98848919b0a0448b43e787ce0fb421f436d86da20da41ac41f060e231a276c00d001e20d216bc2810592139416b42db919a0b6a1efc4ed07bd24e6010801f076124de1d189358502231c27fc4ff07b1218e1cb8863073524ce1e88415072d21961dc83c90315091e08a818a8467091c432416584ca0594119427184e20a1a498c15304390a1615c8284852b0a54008492f877e0d4a496c155039524ae21583bf04f524a603981ca8fff09e4182432986521ffc196491b888a0bf429048c980ce072a431c2b50761210e1f088c880ab057c4314033908601540198234914b22940fc481b83a6212a348c161030917360ab83b0852f0ad414b423d879a058440d41cf847a13540e7428b851617321e3c3b70d2103861e380e083d703240f5480586c62012293c2c90a4d0ebe0ab83ae8fd30f4448d46a7816a1a9a372c0b10dc904ce09987e8824304dc09041138276044a493c06b124d07d60a781f4913f04cc44f40a9876e02a245fc0c9117d0c9e15883269127093c449489d829a2272419c0ab106505ee0a9817a90030ae4473479b882a1e6a083c1071001246e20a842a81c3023c01c80e0911f075c48d425584aa223a411c1531045249e0a68179039524960aa83b0901701a4405492382a6225410e491f832a186a318c1550c6100de01c80370795246e0ea8010828b041c0a24829818220a2434c44f10d1246606d80d71021245e16382d683630ac414c41a983620f040d44091905e242a047c091011d200e01380590081109e16a8802877700ac0568363092106361598024810b109c21780848307060c1dd818c90fb0b041a342af89660a3a141c87d012d09be13782af0505245615c8340921700a4020490982ae009244dc0cf020521f62518875897a04020f9c1510fe107a60f981e907ed200e15e880290df0af417a41f583d2046a0f5c09d03d607d41fb42bb85760a123efc1970095) (q (ReplayFast.packedGroup 6 0x1f8c34482070c66012c06086608097004c325807b00061aa401881df012a0fcc1f181fd016a025c25184bd12c21a6403181008063000c009864b00f61aa405a8031012e12a4269804b042225741d186cc80a300a4030803e8063004c32580030d52012c05a809507060e1c1c281e503c619dc35b8961023623ac08e81810d32008c36681690bea018448880310929004e00980e50cc1004e009805b10161822009c0030d5202d4009810080970e0c09881430d9a0afc1d5401380061aa42ed84bf000a19dc02581df0025012e00186a9012a258434c813f016a0e0c1c3838511d6046c3668023006322cc036401380061aa404a85db000a19dc4b08699027e12fc26784bd094602d404b821100f201fc03e8405091618cc290833912c614b420f4005897e133c25e84a3016a04ec0f28097042201fc03e84050916123c280827e80071b3c00180130d920e0c3f386cd0d320f141db838301d603b42fa8189000a0e7c2bb402f830e096a001c0130006128c1c380310bea00bc44e80e90cee1adc0f380e3016d00c63648003105e029c0188609004e012c01f403180a2004c00184a3006215e405bc6610166247404b40a780be15e4330405183be236c33b81e70d6e03b4009404b82d2216a009c0a700a21984001882f0c96012c2fa807b0d92128c04b8013016e242c21386ca814f014433081df11b619dc0f380f50d6d0146325804b0bea1b24001882f122605a4002885b0d31012e325807b0d92000c25180f10cc202cc04b81df11b619dc028804b027a167c36640518d920e0c1c282a100a2029c36682a700db0a64363405180da1b2c4848051054a1b3406186c702ae1fc2078c1210d3203c44ac807b0006128c04b81df03ce236c33b40f1819a1b240368003098602dc05586cb0c660af43fa88290d12053c33b80f10d6e05b409941218d9201ec00184a302a6048404b80b701561b2c31982bd105104861c3889d0cee079c4ac404b8c9601ec00184a30cc202cc04b81df11b619dc0f386b7009605ec34c404b8cc202cc32580630916127c02786090c3606544748688800b0e1c0b4816f0b2219da001c8e90d9200140c78689000618cc0558967095a065c244805700f2012c45d85f500c222e434c404b895a0af415881ad0d950016364804b0bea12b400181970c661a2426584df11760af415882bf0d961b1c366831502420e44002828e835b1b9436341978c660e0c1c282a10d92014405386cd054e1b1c14d8193861e20ca053c157086e0e5a028c2a107d20fcc1f7838307c6029c365404b8d12000c31980ab12ce0fa41f983ef07060f8c028804b0042034406686cb0cc2017c24480a7854a23c43ef4051893a015c36480690fe61822025c689000618cc055896700f2012c34c806109120a8425683e907e60fbc1c183e3013e0c3c420828d0d8d012e24e804b03261822025c05100961b02028c6890006082c319404b82a6067c10b886704ce214440d40038186000c36080510d32029c0cb85f5009618240cf804d000e02820cbc0510d32054c061809507e60e1c44e817b0fdd012e24e804b032701643f940a780e61b22028c3bd078a06d402881ad0326030c1938689026a029c33080b3032e1222053c0c302050146053805700c201742fa80510c11029e34481350186029c0cb8489016608ca0cbc3830542258c42686cc814f030c00d821d0d12000c36080c3077a065c366896312d202dc3658435014e09ac19184fc832f10cc367404b81861a240c7804b0d32065430480a1000e01340c9c0690d91012e0c780030d82012c0c9846f0d9d064e0a9868907d20ef41c184710a36259447b81c90d9a1b2c02b80b712d1012e0c7826a80071a24001818f032e064c304869900ce22e2001c6c90d9e1a240d98699026a0ef41e2825d0356030c1f483830fce1b344b1800308ee012c244832780ae018c119c1030cc1012e05980b70cc21b2c21a88f7043211ec0a783fa8007132c24e8385064e1fac363860902420174001804a83670974061868907d20ef41e2838302a608cc2b484730a36259436688f7026e1b2c05b848900ae072c0e486c902d206cc405804f103e14da119c6cf02a6097406186890706146c36682170d92216c0d882330d8e0e44130859a83630e0c1c281b092cf04dc4b386cc92d304dc244496787061b3c21983a692cb0e0c15089630a8e1b324b1c2a112120a9c3e986c681830304081496187e60f8c0bb81fb1155257620d895092b303c435b495187060e9a3efc8410d8d06be0d9894d035d065e1c18387031e065c4a8404b87060e1c02587df031e254609786888c0f016c0318606902f0f141db8816848b0fa41c183e3048a10ea4a6c383070e051c09548e191c2196a496c4c91259251e025849b128b12ec08048e191c2195a49dc021004608721fdc3f307c6095c1fd491792761b42331c9170cc50ab636f82ad0db5238e1c288e292771b7c1c8868a922f195c1c8866892130aac15686ca91ef034421a821c91d30e0c1c387e08c2719ec184861291ab17d4454c5fb0612178242fc45908f9216e0a989288c2323a430848318dd21b3c1c4867e904b0a042da469d8c2a19a22ecc5d90d391e2e1e283f30f15167e1c1882484bf097c2cf4825857e21322e8c5d1044a16922cec3870b39191e08c81ef0311190e321864702de) (ReplayFast.packedGroup 6 0xa9c3e1431d8eda017c3814059863a1c4c02c86f8865302e4056872880b7016c3904327914e1c6218ec05f00b61bb20dec3a30ac904fe09f80b503790c5e3b482830ef506f626681bc80bb017438a431582821302189c05d00c21baa188c4bd0ab50c3613185868327121c255819306810c2e1db83c305d109fe16681ed07ed090e0f18242843b076c10e40f181e21c0413f42f587a608f215fc50b08c5068e297837b0346067c239421b857e0bd20eec33106e20da410d400980120772095c10d02550bee1ba82af0f710b9e2d483610b550b4622f836b06f21ee20eec00703b90b3e0a58024816f0bec1ef80b685930d7c3f642bb8436119a00fc023003e0d02157c36b06150ab61ce83e6854b0b3c16842178032085a14dc2c90502233c4424021804221ca0abc15102ae065a14cc16f1225053e0a9814f0305087e0eb81d5024d01e603c821e852f0a5c1ec8584852f0e8c49a87d90afe0d542c0426384c609842bd428d8196245209ac31f06e904ce22284f680a3018409a858b00a1025e09981e7098e129c04b416d82e205b437f427f8e1205bc3c3403980720b4a125c44b129108ce209831c844711141d6421d87ea0ca20d6c2bf035907fe1df8296812f02ac04b4113859a044a0fec2cd10e107ee166886883f30b3446141d7859a07e20d9c2cd03fd067616681fa820b003c49540e18786038204bc079012d015e0828056832f0b340fe4181866e0cc42b5414386d60d8c2b64005816a017c0028086827b017c485413788060cd446941298186022c166821682430b340eb81fe8227092c3eb411180e618c4411843a82070ed41e0818a81e31e6438281730f01038e46688071281031e16687d681830d9c29d40a3804e016405187f281270a040884057822612d4353402d881a0e4a009c01301ee004c0758013002a000413e83f107e60e1c049802d00ae180c02e86650cb22274074869c80af03cc009402d870e0e144404013802a000413e802d00c203c4009865901de1762009c013005a016400a8057000209f407480c1129a1f9431586030cd2195c105865f033e1854428817711ba03f2060c01301e200544a688e10182207a03ec3e907e201f419540c1929a03a4063896101c6030431e40e381c60004309830907121892071c6af040e1a32009c02d00c2016400a80570cca18dc305869b00261a2c3f280e281e3022400a8665019e015c08140e3840e1ab2060c00104fa0e2433788df040e18b2044c2bd00ae0bd203ec2b111e100b600a85e7005a015c44d804d91520002016c01501de179a00ac0150002017c02d80e3005a24042ef80e9002617f42f581b10bee09b41c8804d0bc6202c2f2808100fa022414784b311e902260d885f7061e0c542fd82bd01960d0203ec02d00be01342f180151202016c2ef80e3002617ac07485fd036217dc1c8800104da015c2f0807d062a17ec15e8823040e17ba03ec2af1065013602f802d00b6177c044802d00be038c02d85df002617ac48080e90bfa06c42fb8391078a0fcc1c185e5009a17c411a859b044617cc0cf87ea809b00b402f80e3120203a42fe800102ee0e242f4402d81c6015c1e283f3070e0f8c44e80f10ca203ec33c802d0d7203ac3268235018201f402681ff0c3e1b0c0f382230aa903060788651005a030440840f180b603c400080e301d218341c3889d07121812078c02d0a1e038a026c19f009903061f883f3018103a615f80e881c7181c0278196818303dc0494003826205040a1813d01e21a52000c00310020002020c2a70401000600180c101c6010409b800311c61a2c474800081e30f141db83870ce2191c46d40e38006238c36d800311c6038c1c280f111fe2402078c0e30006238c156804101760e14244882f050e000c471812901c61b7405d83e907e20b5417385f90242200c1a8860b01120cac1bb409181221222020c00311c61b7a000c0030002238c1c2828705ce17e2000c0e30302000c47182ad0dbe067430f80f10d5e00043e786d28003050c071805f000622cc24a848909460e1c1c288e7050e008c16a804109f200040b48097023217fa078c0e30006238c36f805f07d20f8c21f818107e20e0c356841d0286048409486d11166125419880f111ce182c011808911de0cac48b85d682531f3c001412181c6000c471805f0c9a04840148385116612540948040833b038c02f81810006238c1c282870f9e0b54073864d0052010424a819d11661b420d6c383075504e60a08139027e19f446e86b0833b050c09e86ad11ba19e20cbc06300be17b20cac0bb015a18e20c0c0bb02f702e4357413b88b21202094c2d5050d038e00180e30006239c010887682431f3c36840f1870a0a1c16a82e7100617e2074c3830a8d038e471866481830e1415d40b785f60c32053c63b014e0c441898634814f1b4c18b8638814712bc01f403185661f4a001c0030c3a147c31980030c3a039c077864b00621982041c4ab128900c605680030c3a03e407b86b70bea017c018891300ff20bc43a407d81062042036c0830145012e1c1838507f900c60b4817302e219dc2ce86988007000c3644013828e0674094400380061aa405a809507e60e0c1f180130c9601ec01881df03fa025c4b084a10d32126c02586090fc6247c344404b80d2000c3548031012a0fcc1f181fd0706)))) (q (q (ReplayFast.packedGroup 6 0x1d543bd88bb00821be43b08731106612b44178089039e242a020c7630dfa018437e87350efe20cc0558141095a12c40c98041105e0aac3ba890b04de1dca05fc0750396022407c833b039622ec05f41e7897612f4255882f0972027a0e5c15900c61e7a05fc30f017e1bcc04186f6817f02fc1878083015a040425d84ab10661cba05fc751039602fc0e7c2d505dd05663bd830f0ed21d7c041c0ad0102020a03ac0f500e9037e06f8832810f02d410580870201037e413890a810f12ec25e84ab105e021c09e874f10661cb2043c6f50de2020447a407590be112c214833d0826246c42f8459047201d41b980de80eb1164209823900ea0cb417f80de80eb217c11c84590852079c07d80ed040e0c6c1258087039a097419e833b0472159c0ac845504a6073c29f80750ac61f6c20682230ac1081e24280de83cf0bbc1ab8459037f08e406f41b7805212420d7c4830ac9063620b844b12a5014e40a805282eb051c1b5412f877a06ba096c22d08d9044615e81108123017c0484119883210aa085c41909a9037e2b3856105fa2012065c0590c821ad435180af0c0219b4013860e818f1c6c3d040c180d221ba047c45708521202042c4ff071901760e081bf0049014e0a2812f03aa075a019c39f0b6100ae28983da801f071c01580c1001e032c0198809054100ce00780c100561fb4065805300660b041a0405381ee0a3402e4033801e039c060802b0fda0ef4225840f01f203dc11383b500a60efc0198085117e03c40854033831a10ea007c00f00660304015800f009e21840f3817e80a70fe422e403385ca0bba007c1c700560304225840f0fda0f041de8175059a014c1d081fb03a608d4047800f00ba09cc06f400f881e05d4166802b01821fb41de844b00a604b41d083c103a608d404780c703f6084c0198119001e037e06f8304806700ac06087ed076a103c0ba805307420f040e98809006621840f38189116222f40bfc7c30f960bac390412d80560304430817500a6103c166843b03ee023616081510755014e060802b101205d420787ed077a0b34046805300ba0ae4430801f0d0e21bc1a080d1025a081a046c44b018a0232029c17501ea094c060802b101207140ef80ed05de082c029417582fe030401587ed00ba0ae40ba8809045505d60bf802b01821fb41e083b502ea062402e828505722024430801f068204b406881b682eb030401587ed02fe093402ec3bf076a05d4174405980ba0162126c24d050b0314052800d05090936060802b10c205fc15c888304ba20241ad801f068203440e7824d025a06de0db878c854322c41a0417f818200ac0bf8809116208ae44a834082ff00ac060817f0fda0f041da880901da06240db8396839702cc056872a834f0aac15387bc834702cc05c873c82ff0304015817f07f21fb41df818d87ca0d4c1ae417f803e2064060802b003e103c21d82c1068203144048861025a0bbc103417d911e06ca0bac68710dd00ae015835106ed042e2b988590ae903560858126817f0404249813c80570634015407b87c60fcc1f8883e80bb018c189403b864e0172015c1c70076030400f8687017e072c015805b87f22242015c01f0d0e02fc0e48879039605741ea889b0076112c03d80cb06820b04225803b0d0e226c05f801f039607241ea815d018221e403d80cb06820a84207847306d623cc3ee835d06921dec3b4875f0f2a1f34390805b015a02044b4802b096e035203dc0fd06ba01140bf834f00f502fe05f835906ed02fe34387dd113603040be80cb017e0d0415082c10ef61e7c3af87cd00c605d20bec03b06ba1a1c3ee889b018208ac027817d086e1dec3d987490f56016c0f1831682fb1a1c44d803b06ba08ac02787dd01821dec193817d059a10bc3d987490f56078c2ab417d8d0e226c06087dd0ef6103c21d887901a20d04150875f0f3e1f340bac0ad0629014e18b87488077071c07c8687003e103c0608377069e014c0d180fb0896072c0e4817d02ea0f5401d887900f70dec1e5406587aa08f2029c0f506ee0d241778687081e030407d83ad00a60f5443c8473034e082c3a487690e1a081c03d806501a2140c21143ad8182082c3cf877b0e921c8438680b3004d0e5e177879e840f1d7c3ca82070f5505662b3855102b21562060c1c708f203021c9c35106b90e4607b830a831b0d5c1bb4075872a24cc09181a700ea0632095c7e30256065a0d7c3c5035d0dee1f983f1120d03062af80c10acd0dc630b858c86d7066c0e4422b86a2226c07e41cf8ab2154c2ab81cf0acd00fe03f803e845308ac1f983bd07c208a441a422b88960fdc043822b125e20d219fc0b9067d0da60a3812a86cf0edc1e2818a863b0edc1e2818885670ee443d4227876a255205ac2270169079e159829c83cb23144694191873e166a0b5c16b0322028a0f0c1e103ce1cfc0f2878483c3079c0f181e10e6d079e3c1873b03ce1e8a105c31d041502d605a8727015e1cca18ec0630639082e18e80610df506de2a981b70aa10816000869f071219c2101c2030f4a1d741038790840708143ad82030ead0816102820b0f1d0d561c284ec86530e8c47c432780c60c9a02ec05d064d020e04188f4844f02cc1944087889611ac11383f6804f009c0438947097a06dc4724339873e163a05ac0b5016602ac3a943358f9a) (q (ReplayFast.packedGroup 6 0xf141f9823501920fa41db83e30872117407488e9009a014404c824080a321b4034883a809b000435d8649017617c433a86970d0a0aa40b78050805f000c46e80010dc210cc36f83890cf1004e0bc800080070634001800107e60e0c0618433002601dc22c81a903660d6c48c80210b1a225c0c8823b00bd0086000867507121af2009c0c30866000c00980eb07d20e0c1c383e301da0084039815308fa027c0e480a9078e08543f0864500fa00bc05385b911460a2c1be86d4805f0ef41e2880b1119008600180ed01d60f141db8189035200843c5817a8043000435d83090c31000e0018077005e06a4009835b01fa22ec011802107e61fba017c00306b60e0c00983e907c6116400e84388007004c00180fd05ca0bbc00940038026064c1f483e301f6000c074817711d220b404f816905de0b540d8818d002a000413e814109f22352001c0fb0026064c061806105de063416a8433000209f401784d91212000c021837d0c9e02442fd40438002188c18486e2805f0b5421983c507e60e0c1c3812f046e00bc0f787e1105a06c40a08489105e013402180910c85018600a865900c2179a097c46f08f9030e00983e907060f8c21c882b1099004e009800104fa0f0c1db88fb0dc20d4407582e9072611e41bc4013836e054c1c3801301fa22740dc83f303661ae41e282350482205c1bd80c30fdd004e37088fb036e054c22c80fb0bf2004c09782530a21004e0bb843311d220b40a981990326004c244882f037605a4097c47d038a2324237812e8377244432641b980ee16ea0dbc6e1086623a434081a70332064c260866483530e1c2c841a7802a1992017c3c5076e236c0174141828200020d2c0eb05d216320d1c3c507e608d40cac2410d7102ee32e80bb0d7505ee1f981b3078a0edc0c282408163065405840b9817205ec33341a1870e23ac129836c8333000415486da8327129424c418d800209f430841798caa0e2433440bd85ca0e9205cc0bd0176196a058c667016218aa057c179038502b6056865b015e18aa056c0ad017218ba0bfc4410ab105d644c846f112505662ab820f0ac9050615182a90da504f614a8398820f222408381a882770cf419d8024826301dc0b083cd044e0acc1e5410d8036085a080c0d10681037e11285bc81bb0a5c2c140d587460792065c17502aa24ca063c4070816171201cc275007102fe1278898816b000413e830a81570c7413f8182813f24a442d8155087d023e1f183e9087d022e04088ba810f0a2414380230d1d020e28a856a81030adc158827a80c7052406a405f850215ca00ec01d118101660af801080af2254423402786ca0bf44af401780020aac15186d68013015c22c8009004e1b82004c05708b2005c02b825900b2104c1fc835b0892071402f831900120c8202fc01700ae096402c81c5004e20241ac805e8013095c128844908b60d641bc83d508e60d54020800905a5015e00b81bf05fe018c047847d0902105c1b9822906760cf402b82a5077e096c41a805d04cd018e0df80270692005c031830f0ef60204191875f015a03b407d8769036e1c32040c01700c61dec17f80dd0a1e1c843e5830f01da1da41dd875f064a05fa031c0cf103d017e1bc81430f9501661d4823f103a0d1a02bc2ff129d01060cc81a10795009e00b82bd11ad005e0768027002e116423e83c3129606fa018c8a106b9005e01380f5002e03b4009830f0ca619ac041863e802f009c02086e101ea0af445d800110020c3c01880f90d421ba433586270db2018c00181a70166005a020c0ed004e0e0c46c82c109920b3c1de81f3075e03e407d86b30d2619fc32986270b7e015a013c0f501da0104013813a808303ec020802710fa031402082c1004e243c43e80d1061e017c16a802100b101d6131825f0619017e05a830f00be1dbc37e8061017d017e03a87590e0a1d9402f808280eb018c040807502010206031872b0ea21bcc0c9890a80eb12ec2558833013e079c04086ee804f03b4020842d00ea009c19e808706ba11240454087889a022a03ac02705de010421880fb01550166105875f0ef6020c3b4402780ea010416088bb05aa10b421880f901da0d5c0438075018e0104160835701da03e416f82e311760b5419e8539086210dc06580b500b20b041d5842d061e02fc013831f06420de441083d103b20f2c08681a50fd1009e4308143004d031e45a807585aa0104216843101f203ec076835700ea021e191818d010d01d602080fb041603b407c82d5086e10c41878075017f1cd437e876301be1d5203ac2d500e902261b184ee810f050c043877c804f01643d0870f004e1c8a043c74b0e1e04f43b54075861e021a020c0410b2e03ec05f8041068a01d407c80f501121dea05fc0fb00ea03b407a80ab8416056203ac13b008303d403a804106460c9405580bf0efa1dd41758716817f03043bd4017802e13740a040ab81560bbc19d80ab117601d40208325064602fc06080c6817f03e41708325067a02fc388874d0f8a1f0405982a310a604c40dc81bb0a72028c392413d827a064e4178310817f0b8407c80be828309b41cf828e817f02fc05981a30c521d0c119810907121ce205fc141064a069c42940ab80ea010419280f901f6022619a87490166082c3e683150f3d0106076807501f20cf419d830f017e) (ReplayFast.packedGroup 6 0x58416681d30ffa206c12a802f022a1492033c5b306b216b403383610b5d019e2d680670a6604da036c26103a2203a034c1dd0b59019e1988570808704540214061916222f202fc145043d01660b1805880af0b34452405191a2170a026c24903f9010e209883d00850006000827e80970004212404180020102024c001025100de0008036808700040fd403f800207a2018c00103d500be000812c805300043fb402180020f2a00ec00107ed005e1b782f3106d005613084630af9004e0e2881b00ad003e2bf82bf0b61002600d80ca800b093c0ba400383c604fa000c00306b60014177800107060ca436f4003801200041c1800280130004240400580022542001c32912b50006001800100e221bc0048003000201c410d808e800300143c580030002033c40f800301e602d407783c507e60edc0c4800f033a1ae401f8240801f0f141db81890039000600283f30012000c077819d01e602d4000808f11d60dc2004c003019a207c00180f3000a03bc1e283f3076e06240d481b3021a1f92002c0f50007000c0108015001200141f980e701ee004c0eb81f9029a167441d80670276000c00b8077001e11f2009c0210006001400480f7078a0fcc0738235002e10c41c180a900260d6c49086df0d7200a4021823b032100a62c6800080270084001853d001200544a688ab002e10c441680ad000a03dc00980a9078a0fcc07382350052248416a824100021af42f8864905560242014c0050152068a010c0090042000c490835b002a0024001801708620014010892105ca1e2c4b083670c2e0fcc0cb804c804300841ad8021002a0024002896107e6065c1e2878b079e0652010c00907e60014000801512c200ba00bc009048a005600b8003086a10dc00a401780120e1c00283f3002e06cc44e83b707c6000c21a80d1000209f41f483c3004204441744021800a0edc1f18003086a1174004838707e6005c0d9889d0051005e004800301a2211a004c009000a000c20d83c5076e012417280610312012c01884310042077c23a86810362005c02880170d0201841c18069067e1a5435885ef0d06017a034c3830cb2179c331805f82e215da028c65d067e1a92010c00906b6002402482e5000a000c0188431070e0f141db8189023a00843c582408063001402583c5076e002402482e503120fa41f9838707c6117421d836d03ae0144073803080a30fcc0eb83b7078a062430b80f10add012e00283c5076e002402482e50312000c00ec435086e0072024c009000a000413e83f3009601241c8819c8093012c00480b500a201240d44051800a000413e83f3072206ca025c009016a0e1c02580490239012e02583b7000a00241e2818500be185c1ad805080bf000413e839080a3000c3708431000a002405a83c507e603ac11a804d8706090419c86bc80970f141db800511b60614001843507c6117400480b507e603ac018c23504821afa004c2ef0006002400284350862106c000827d070e069c482803100ee00fc07b86650086012c08e87fb03be1a0419f86ac809708140b680208087017c000403f80ee00041f98387033a04741b8403180060024218800104fa24140d38005086a106c1f483f1078a0fcc1db838707c600c407380f706ba06241f0803f023a1fec0ef868100da02b410084d104221ab201fc3f3078a0edc0c4823503ae09040104031800a0fcc0018009086a06741f483f1070e0e141f1835d0062047408d831d008a007c06c837b06460f82018c0030012001421a800107e600be0ce837080530014017400980120fa41f180290876005646e80148053002400283b707c61174001843700020f141f983b7070e039c11a80f703120db40eb82410cea1a5c2f8816f00bd0026004800307d20f8c21d86e1057a0edc00283c505e200a2017c387070a0d7406c80fc8053062400ec1a900290026002800300020fcc21b819d005e0dc2002c0f901f603b4001800500120af4060801c800b000c0028009001d001601483e907c6001442f843a805f0e0c0464029800610c4370401d87d20fbc1a080c500f50056000827d106100160018005057a00240804005800610d437040038006039c00240038006005404783f3033a23ac30b8383005203a405e801d0f160d6c1e283b7030a05ec355856e8053000c00a808f07e606744758617000a000413e83c3076e069200ac0ed000b000c04783c507e60edc1c1802f046a00140d680e9017a052c0a8801d031201340eb835b04810016001808f00520014496866502d217e405c801500fe06ea014c3c5005e000c05c808f076e0e1c0d386b9000a06242fc836d0cca193433c802902e600fa002c0f7000900be07c80058006023c002802f017a03f2017c003011e0fcc0ce88eb0c2e06340d3861f05061932002c003011e0f8c1f4843d08b200bc05e818d011e0f141db81ad02a203a40c383f302ae0f8c1f4843d000a010c1e283f304b6250c23e400586fa177431086af0cf600142fd402f87c60fa4001843d08b2023c000827d07860edc018834901f60684017892d02d217e433280150c3e22dc326402f800617e4332861f0c9a19e435686a70d36129c24b82988007000c0738003005e03e407b88dd06ce0144219885b040a004c09c80610a3e02c403e804b02821302028c003005e03dc46e80f906ce))) (q (ReplayFast.packedGroup 6 0x62c02e804501e6223c1778011055e0dd43bb82690d8a0232008c3f507da0a44024832a800f000c0078215079a09640d981d502260484006800506b6077c0b4826b024e01d4008800700c20092003c4510f5a1e440038788802300140078003022609640d9807503aa0034093826b042a04841ad8169014a004c45888bd0021004e0018259036604840078215014a0014089807503aa0034093826b079a0fd40b48183030a213c02c808b00231d043ae87ad0f22025c3c4400f80060014463400d800a0f34001895704b2045c00681f7042611fa006c01b00060d6c1e6802305ee045c12c800506b2255c16680e701ee026440d818b10ca060c0a7815d00b205540eb884304d611fc03a843f07ea0a2413d8009826a050c3dc400580060f3412c808f000a0024007835b082e071c4ab846908d60fb41d3801102ba08f40d5827103820a7c009819d12760bdc00640138136017417782c2802309640478005000600241d383cd082e071c4ab846b005e05fc19481810f750026002800304b2023c1e68009001f014c3f1815d030a1fe41b48056801b0ca40c087c880130f3412c8003011e00341ad8359005e255c0b4800910ca0acc08b800f11da23f4133818f035e0d8c04f400f90720bbc432811705660b340708011001e00640508202801f0efc1e480350f2d00260018259011e00bc1ad800500ca0e9c177800901ba047c028400d81ee03ac0798259011e00141d3800306b6077c0b4845106520bbc3a387790f621d9c05984da80130ca43c94007913e131426b400584b2023c001841507a20014499839b056a173449283b1127d00161e884150006096404783cd000a001c02a8863024e060c0a4893c800f22544988038800b00143cd835f07a20f340018259011e0d64017835b0892057417a82c50012003c0c5800d05a6001c01b801301fe0e040d784fb09e21f42009c1b5058a1e6c1af841501fa026c000805d05f21ffc149885d073a06bc1a5890d07b900460f8893b0a3203f2006c1b502461e6c1af84150892003413c8275000200fc03c8857073a0b0449c885507ba14741a1807e801f011407b892702fa07dc13a893b10ad002617a815d000a0f3412c888b030a041c0238034800b10541e6800304b2023c1ac802f06b61124002815d05ea0024092819b111600f4022800f072a09d403e82f9107a019c0d7808306c2149a007c35b073a029a004c3d1082a24cc1cd82b5076224940c2400587a2105412c808f079a000c2248005001224cc1cd82b50b9a249449f40098012075c0fb803907ea03dc05540099246018c0c240058006096404783d1082a218a001c3cd0102000c007825900e605841ac84490012001407581310316053400888af045d00461e8841504ca0082004c3cd0102000c00783d100521054035835904b211242468477001204c4409804501d605140b3810b03fd00261e8841500e601ac0048895008e01bc04e802101f9003e040800304b2023c10c807302c20f340078691031603cc075800502ca22c444a82ef068e0042007c08100060964047821900e60584035822102d21124007884510d608d407280eb01ce04c44588895117a02841a3801111da1d243af87ab00e21eca008c15900ed003e001808104b2023c0398359089222bc0a68131007a00ea001c041008a00f40018091010201cc035835904b20f3407580f71096059c44980bf07da11fc12e800f036a017c458880d00260bc40aa83e7065e007c09e83d700520b1446581e10b260d9415d400f8102010407580bf112611fc035804504b2212c001803d012201cc1ac83cd1026003c457810902a2007c1f3400f84ba059c00883f507da021c00782950209003e1eb8029058a003c16c814300f6138a007c033001d010612c8081000611240988161079a062c0a688af0a8500ee19480a68007020403582590146059c02d847f046202b4022801101ee03cc05f825d0836063c048807306b205a4177814306f2013c233854d0082204c01d81090f5e1d143ce80030f51010604083cd089201041628275043a02a2056c081079a22b2054c07304b20f3405680688147020412c844901b603ac098850f06b201cc07583790286063c0b4809f85de1c2c051871e80b702040c7825902d2112402d889303ea03ac098819f0432056438380a30e39024603983590b8216d40a1852881030204048809f012202041ad80e30b69024612c808f01220d6405487d901bd02a63ec859881230d6c12c808f0b660d6412c808f01c616f2040c3590102024416580a8815b141427282d907b600f40da888a81530e2c2a484f108be050c3e8409186b616bc054815d04b20f341c580910a9902a61ad85af04c2117c22181430b02119c163815b07661532040c3590b320d941ad82fd05960d2c27a84f109e6147427482ed0b2a149c1ed816b026500960c18185109e011c022815f00b2009441e808080ef01dc3b840a78aba0b6c2b0409f86b21702048c2810a0e139444287d505b9023e23c805a80ef01dc3d4408d8f720df43db407f83020dfa004c009039101f6166888f003901ee2a2846680f306741f6803910ba04aa03bc37d0f4d01ce1ab835b0ace16dc2b040718486240c03c406b83b6035c425405f80d602ba01cc14700bd00862278161004208b4292814500720e6a017c24f079a) (q (ReplayFast.packedGroup 5 0x1592000c0010aa201cc2ae80050a1214c4049855712ae0d641da85610a520b240de400580e600242ae400380e615741b2852880030f3412c800701ee00141ac835b00020574445818b0006043c44285090013139c4664003836a050c2da8409005500061e682590006001c07b801901ce206c04c800d000a0d641ad8127001207c4000887f036a002c03a826b116222f43d2879102860824015400b8006001c04c8259079a03dc000887f06b60a1c073881b000a01d413588b1117a20943da4001801e0044005800300120f3412c800701ee0064073881b012a00141ac835b0892004c03a826b00020bbc41e82fa8027104c20880168023001c001800903da043c1e6825901ce206c1ac835b059a11240088301003a0ffc2098013002a0cdc06a40158b46074400a4009801a0f3412c8003000e03dc00c812701ce206c04c809b012a00141ac895706b611240c581830206058c02c801b05de002441e82770736005c03a826b05a1002600180070132112412c83cd12ae026c07b8183003600c41ad80190206062c02c816310ca039c40d800506b211fc03a826b1162007c08c8289059a002413d401f85de0bea004c2ef053a151c004888680370fb41f58843009624c200cc15f048d005e00c85c7002d006600c82e70a5216aa00cc1d1088e00642ea8281018e02da00cc2d709d614d200bc5cb0b4a173c2c481d1088a0e7c01640118006001c073881b06b20d6c03481dd110a0a6c28085a70a8a0e2a003c00304b2001c0fb810f033a0134002835906b6004400b85cb0ba20224042832f0559005e001835b00220d6412c8007009a06740fb81cd021e00562218409004e16841c5854d0a96153c283852306860e3c183850c802300440018259000e07dc087804d079a0d64009c88505020a6c280850909c21514273851705ba0f6c01e81b511160054295401184b2000c1ac8005000e07dc2e0810f0535001e0018007021e04540848011002600141e6800312ae11fc1e6800312ae0964224804b107a0c04181804510fe06d41ed851709c22212009c003079a255c00280070022005c0848115021e09641ac835b059a1124009801905f220f41808303008a21fc23f82150812110c00d806d0b41006e022836508c21524278834d01a6207c07e4019841a007402583ff0032100423285a2803310842e4401782c2212406d804308fd004e1ad80050b6900461e6800312ae19cc0038109000a0d641ad82cd08920bbc15783750e8a1f1c1ba82af066e0cc418487bf0dce007402583ff0666005c2e94007801a00141e6800312ae0d641ad8259089206cc089800f086a0854003815d030a) (ReplayFast.packedGroup 1 0x2159c22980730a8100061ac85610002000c2b4400180e615740008479126e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14421 : (runProg 6 (evenMask 217) (s14421,get4 s14421 0) p14421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h64 h78 h79 h91 h96 h103 h106 h110 h112 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u27 := (R (R (R (R (R Z4953 u15 15) u32 32) u79 79) u91 91) u96 96)
  have u39 := (R (R (R (R (R Z4980 u15 15) u32 32) u79 79) u96 96) u103 103)
  have u42 := (R (R (R (R (R Z4981 u15 15) u32 32) u79 79) u96 96) u106 106)
  have u48 := (R (R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96) u112 112)
  have u50 := (R (R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96) u114 114)
  have u56 := (R (R (R (R (R Z4987 u15 15) u32 32) u79 79) u96 96) u120 120)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have u55 := (R u56 (R u53 (R u39 Z2809 39) 53) 56)
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have good : Claims4 f s14421 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1340,(R u57 Z3000 57),(R Z6028 u64 64)⟩,⟨(R u1 Z398 1),(R u50 (R u42 Z1729 42) 50),(R (R (R Z3316 u96 96) u112 112) u120 120),Z6402⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R u121 Z2123 121),Z3775,(R Z6805 u64 64)⟩,⟨Z1119,(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R (R Z5239 u32 32) u96 96),(R Z7511 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z1447,(R (R Z3074 u58 58) u64 64),Z6150⟩,⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z1818,Z3412,(R Z6490 u64 64)⟩,⟨(R Z940 u3 3),Z2221,Z3835,(R (R Z7026 u40 40) u64 64)⟩,⟨Z1164,(R u56 Z2671 56),Z5524,(R Z7686 u64 64)⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),Z1518,(R u57 (R u53 Z3110 53) 57),(R Z6232 u64 64)⟩,⟨(R u68 Z577 68),(R u68 Z1864 68),Z3472,Z6570⟩,⟨(R u4 Z989 4),(R (R Z2290 u106 106) u112 112),Z3877,(R Z7139 u40 40)⟩,⟨Z1211,(R u117 Z2745 117),(R (R Z5631 u32 32) u96 96),(R Z7817 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R u27 Z1566 27),(R (R Z3232 u55 55) u64 64),Z6318⟩,⟨(R Z651 u79 79),(R u110 Z1961 110),Z3651,(R (R Z6670 u40 40) u64 64)⟩,⟨(R u117 Z1058 117),(R u48 Z2402 48),(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96),Z7295⟩,⟨Z1299,(R u121 Z2930 121),Z5958,Z1299⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u27 Z1350 27),(R u57 (R u27 Z3012 27) 57),Z6070⟩,⟨(R u65 Z424 65),(R (R (R Z1764 u66 66) u106 106) u114 114),Z3352,Z6418⟩,⟨(R u65 Z845 65),(R u42 Z2151 42),Z3782,(R Z6847 u64 64)⟩,⟨Z1126,(R u50 Z2576 50),Z5257,(R Z7533 u40 40)⟩⟩,⟨⟨(R u1 Z180 1),Z1476,Z3090,(R Z6168 u64 64)⟩,⟨Z546,(R u4 Z1833 4),Z3418,Z6502⟩,⟨(R Z966 u67 67),Z2236,Z3854,Z7042⟩,⟨Z1176,(R (R Z2714 u114 114) u120 120),Z5558,(R Z7720 u40 40)⟩⟩,⟨⟨(R u78 Z274 78),(R u78 Z1532 78),(R u121 (R u117 Z3136 117) 121),Z6254⟩,⟨(R u68 Z586 68),(R u53 Z1879 53),Z3495,(R Z6606 u40 40)⟩,⟨(R u68 Z1004 68),Z2295,Z3882,(R (R Z7162 u40 40) u64 64)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u117 Z2751 117),Z5684,(R Z7835 u40 40)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z1602 u79 79) u91 91) u96 96),Z3242,Z6342⟩,⟨(R u78 Z686 78),Z1973,Z3682,(R Z6710 u64 64)⟩,⟨Z1076,(R u48 Z2407 48),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96),(R (R Z7387 u40 40) u64 64)⟩,⟨Z1316,(R u121 Z2936 121),Z5974,Z1316⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z1420 u32 32),(R u121 Z3027 121),Z6110⟩,⟨(R u65 Z431 65),Z1793,Z3372,Z6442⟩,⟨(R u50 Z882 50),Z2194,Z3823,(R Z6883 u64 64)⟩,⟨Z1132,Z2623,(R (R Z5350 u32 32) u96 96),(R Z7599 u40 40)⟩⟩,⟨⟨(R u65 Z212 65),Z1496,Z3095,Z6198⟩,⟨(R u4 Z555 4),(R u68 Z1851 68),Z3427,Z6526⟩,⟨Z970,(R u48 (R u42 Z2243 42) 48),Z3861,Z7070⟩,⟨Z1180,(R (R Z2718 u114 114) u120 120),(R (R Z5593 u32 32) u96 96),(R Z7757 u40 40)⟩⟩,⟨⟨(R (R Z330 u67 67) u103 103),(R u78 Z1536 78),Z3158,Z6286⟩,⟨(R u68 Z592 68),(R u117 Z1917 117),Z3585,(R Z6630 u40 40)⟩,⟨(R u68 Z1012 68),(R u110 Z2325 110),(R (R (R (R Z4908 u15 15) u32 32) u79 79) u96 96),(R Z7187 u64 64)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u117 Z2843 117),Z5706,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R u65 Z1692 65),Z3258,Z6354⟩,⟨(R u78 Z692 78),(R (R Z2078 u103 103) u112 112),Z3735,(R Z6758 u40 40)⟩,⟨Z1090,(R u39 Z2418 39),(R (R Z5102 u32 32) u96 96),(R Z7438 u40 40)⟩,⟨Z1328,(R u121 Z2942 121),Z5990,Z1328⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z1442 u91 91) u96 96),(R u121 Z3039 121),Z6130⟩,⟨(R u78 Z472 78),(R (R Z1814 u67 67) u103 103),Z3378,Z6462⟩,⟨(R (R Z913 u66 66) u114 114),Z2216,Z3829,(R Z6976 u40 40)⟩,⟨Z1157,Z2663,(R (R Z5513 u32 32) u96 96),(R Z7651 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z1500,Z3099,Z6214⟩,⟨(R u4 Z563 4),(R u68 Z1859 68),Z3445,(R Z6546 u40 40)⟩,⟨(R u4 Z982 4),(R u42 Z2256 42),Z3873,(R Z7094 u64 64)⟩,⟨(R u56 Z1189 56),(R u117 Z2740 117),(R (R Z5620 u32 32) u96 96),(R Z7784 u40 40)⟩⟩,⟨⟨(R u4 Z335 4),(R u78 Z1546 78),(R u110 Z3200 110),Z6302⟩,⟨(R u78 Z632 78),(R (R (R Z1948 u40 40) u46 46) u54 54),Z3602,(R Z6650 u64 64)⟩,⟨(R u53 Z1032 53),(R u110 (R u78 Z2384 78) 110),(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96),(R Z7237 u64 64)⟩,⟨(R u121 Z1279 121),(R (R u56 (R (R (R Z2880 u40 40) u54 54) u55 55) 56) u64 64),Z5815,(R u121 Z1279 121)⟩⟩,⟨⟨(R u1 Z389 1),(R u65 Z1703 65),Z3291,(R Z6378 u40 40)⟩,⟨(R u110 (R u78 Z697 78) 110),Z2083,Z3758,Z6781⟩,⟨Z1114,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R Z5125 u32 32) u96 96),(R Z7477 u40 40)⟩,⟨Z1336,(R u121 Z2973 121),(R Z6006 u40 40),Z1336⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u27 Z1346 27),(R u57 Z3002 57),Z6042⟩,⟨(R u65 Z415 65),(R (R Z1760 u66 66) u106 106),Z3331,Z6406⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R u121 Z2125 121),Z3776,(R Z6823 u40 40)⟩,⟨Z1123,(R u121 (R u117 Z2544 117) 121),(R (R Z5244 u32 32) u96 96),(R Z7516 u40 40)⟩⟩,⟨⟨(R u68 Z173 68),Z1450,(R (R Z3075 u58 58) u64 64),Z6158⟩,⟨(R (R Z541 u67 67) u79 79),(R u4 Z1822 4),Z3413,(R Z6492 u64 64)⟩,⟨Z950,Z2222,Z3837,(R Z7035 u64 64)⟩,⟨Z1165,(R u56 (R u50 Z2677 50) 56),Z5529,(R Z7691 u40 40)⟩⟩,⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z1521 u14 14) u32 32),(R u57 (R u53 Z3116 53) 57),Z6238⟩,⟨(R u68 Z580 68),Z1865,Z3489,(R Z6578 u40 40)⟩,⟨(R u4 Z990 4),(R (R Z2291 u106 106) u112 112),Z3878,(R Z7151 u64 64)⟩,⟨(R Z1229 u96 96),(R u117 Z2747 117),(R (R Z5644 u32 32) u96 96),(R (R Z7822 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R u27 Z1571 27),(R (R Z3233 u55 55) u64 64),Z6322⟩,⟨(R u78 Z680 78),(R u110 Z1964 110),Z3671,Z6678⟩,⟨(R u117 Z1059 117),(R u48 (R u39 Z2403 39) 48),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96),(R Z7306 u64 64)⟩,⟨Z1300,(R u121 Z2932 121),Z5962,Z1300⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u27 Z1358 27),(R u57 Z3013 57),(R Z6078 u40 40)⟩,⟨(R u65 Z427 65),Z1765,Z3353,(R Z6426 u40 40)⟩,⟨(R u65 Z849 65),(R (R (R u42 Z2157 42) u46 46) u58 58),Z3787,(R Z6871 u40 40)⟩,⟨Z1127,(R (R (R u50 (R Z2581 u49 49) 50) u54 54) u58 58),(R (R Z5327 u32 32) u96 96),(R (R Z7556 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z1479,Z3091,Z6174⟩,⟨(R u4 Z548 4),(R u4 Z1834 4),Z3422,Z6506⟩,⟨(R (R Z967 u67 67) u91 91),Z2239,Z3858,(R Z7052 u64 64)⟩,⟨Z1177,(R (R Z2715 u114 114) u120 120),Z5565,(R (R Z7722 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z302 u3 3) u15 15),Z1533,(R u121 (R u117 Z3142 117) 121),Z6262⟩,⟨(R u68 Z587 68),(R u53 (R u39 Z1885 39) 53),Z3500,Z6610⟩,⟨(R u68 Z1006 68),(R Z2316 u46 46),Z3883,(R Z7171 u64 64)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u117 Z2752 117),Z5686,(R (R Z7841 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z1604 u79 79) u91 91) u96 96),Z3244,(R Z6346 u64 64)⟩,⟨(R u110 (R u78 Z687 78) 110),(R u39 Z1995 39),Z3712,Z6716⟩,⟨Z1079,(R u48 (R u39 Z2409 39) 48),(R (R Z5026 u15 15) u79 79),(R Z7396 u64 64)⟩,⟨Z1317,(R u121 Z2937 121),Z5978,Z1317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z1435,(R u121 Z3028 121),Z6114⟩,⟨Z436,Z1799,Z3373,(R Z6446 u64 64)⟩,⟨(R Z885 u2 2),Z2196,Z3826,Z6934⟩,⟨Z1134,(R (R Z2635 u49 49) u55 55),Z5355,(R Z7621 u40 40)⟩⟩,⟨⟨(R u65 Z213 65),Z1497,Z3096,Z6202⟩,⟨(R u4 Z557 4),(R u68 Z1853 68),Z3430,(R Z6530 u64 64)⟩,⟨(R u4 Z973 4),(R u42 Z2245 42),Z3863,Z7071⟩,⟨Z1181,(R (R (R u53 (R Z2736 u49 49) 53) u54 54) u55 55),(R (R Z5595 u32 32) u96 96),(R (R Z7758 u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),(R u78 Z1543 78),(R (R (R (R Z3179 u46 46) u54 54) u58 58) u64 64),(R Z6290 u64 64)⟩,⟨Z599,(R Z1919 u103 103),Z3586,Z6634⟩,⟨(R u68 Z1013 68),Z2347,(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96),Z7191⟩,⟨(R u121 Z1268 121),(R u117 Z2845 117),Z5793,(R u121 Z1268 121)⟩⟩,⟨⟨(R u68 Z379 68),(R u65 Z1694 65),Z3259,Z6358⟩,⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z2080 u103 103) u112 112) u120 120),Z3738,(R Z6763 u64 64)⟩,⟨Z1093,Z2439,(R (R Z5115 u32 32) u96 96),(R Z7467 u64 64)⟩,⟨Z1329,(R u121 Z2943 121),Z5994,Z1329⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z1443 u91 91) u96 96),Z3052,Z6134⟩,⟨(R u78 Z478 78),(R Z1815 u67 67),Z3382,(R Z6470 u40 40)⟩,⟨(R (R Z914 u66 66) u114 114),Z2217,Z3830,(R Z6981 u64 64)⟩,⟨Z1160,Z2665,(R (R Z5516 u32 32) u96 96),(R Z7672 u64 64)⟩⟩,⟨⟨Z225,Z1505,Z3100,Z6222⟩,⟨(R u4 Z564 4),(R u68 Z1860 68),Z3469,Z6550⟩,⟨(R u4 Z984 4),Z2276,Z3874,(R Z7122 u40 40)⟩,⟨(R u56 Z1195 56),(R u117 Z2741 117),(R (R Z5623 u32 32) u96 96),Z7789⟩⟩,⟨⟨(R u4 Z339 4),(R Z1548 u96 96),(R u110 Z3204 110),Z6306⟩,⟨(R u78 Z633 78),(R (R Z1949 u46 46) u54 54),Z3603,(R Z6654 u40 40)⟩,⟨(R u53 Z1038 53),(R u110 (R u78 Z2394 78) 110),(R (R Z4971 u15 15) u79 79),(R Z7242 u40 40)⟩,⟨(R u121 Z1280 121),(R (R u56 (R (R (R Z2883 u40 40) u54 54) u55 55) 56) u64 64),Z5923,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z392 1),Z1706,(R (R Z3313 u96 96) u112 112),Z6382⟩,⟨(R u110 (R u78 Z698 78) 110),(R u57 (R u42 Z2086 42) 57),Z3759,(R Z6787 u40 40)⟩,⟨Z1116,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z5222 u32 32) u96 96),(R (R Z7478 u40 40) u64 64)⟩,⟨Z1337,(R u121 Z2976 121),Z6010,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u27 Z1347 27),(R u57 (R u27 Z3003 27) 57),Z6046⟩,⟨(R u65 Z421 65),(R (R (R Z1762 u66 66) u106 106) u114 114),Z3337,Z6410⟩,⟨(R u1 Z814 1),(R Z2131 u106 106),Z3778,(R Z6828 u64 64)⟩,⟨Z1124,(R u121 (R u117 Z2550 117) 121),(R (R Z5245 u32 32) u96 96),(R Z7525 u40 40)⟩⟩,⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z1469,Z3085,Z6162⟩,⟨(R (R Z543 u67 67) u91 91),(R u4 Z1827 4),Z3415,Z6494⟩,⟨Z956,Z2224,Z3839,(R Z7036 u64 64)⟩,⟨Z1166,(R u50 Z2680 50),Z5531,(R Z7699 u40 40)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z1526 u14 14) u32 32),(R u57 (R u53 Z3122 53) 57),Z6242⟩,⟨(R u68 Z581 68),Z1871,Z3491,Z6582⟩,⟨(R u68 Z999 68),(R Z2292 u106 106),Z3880,(R Z7160 u40 40)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u117 Z2748 117),(R (R Z5646 u32 32) u96 96),(R Z7832 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z1594,(R Z3234 u64 64),(R Z6326 u40 40)⟩,⟨(R u110 (R u78 Z682 78) 110),(R u110 Z1965 110),Z3675,Z6682⟩,⟨(R u117 Z1064 117),(R u48 Z2404 48),(R (R (R (R Z4988 u15 15) u32 32) u79 79) u96 96),(R Z7342 u64 64)⟩,⟨Z1302,(R u121 Z2933 121),Z5966,Z1302⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1394,(R u57 (R u27 Z3014 27) 57),Z6094⟩,⟨(R u65 Z428 65),(R u39 Z1770 39),Z3355,Z6430⟩,⟨(R u65 Z851 65),(R (R (R u42 Z2161 42) u46 46) u58 58),Z3789,(R (R Z6873 u40 40) u64 64)⟩,⟨Z1128,(R (R (R u50 (R Z2582 u49 49) 50) u54 54) u58 58),(R (R Z5340 u32 32) u96 96),(R Z7577 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z1485,Z3092,Z6178⟩,⟨(R u4 Z551 4),(R u4 Z1838 4),Z3424,(R Z6510 u40 40)⟩,⟨(R (R Z968 u67 67) u91 91),Z2241,Z3859,(R Z7062 u40 40)⟩,⟨Z1178,(R Z2716 u114 114),(R (R Z5589 u32 32) u96 96),(R Z7735 u40 40)⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),(R u78 Z1534 78),(R u121 (R u117 Z3148 117) 121),(R Z6270 u40 40)⟩,⟨(R u68 Z589 68),(R u117 Z1905 117),Z3547,Z6622⟩,⟨(R u68 Z1008 68),(R Z2318 u46 46),Z3884,(R Z7172 u64 64)⟩,⟨Z1235,(R u117 Z2788 117),Z5699,(R (R Z7842 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R u1 Z1663 1),Z3246,(R Z6348 u64 64)⟩,⟨(R u110 (R u78 Z688 78) 110),(R (R (R u39 Z2001 39) u40 40) u55 55),Z3713,Z6719⟩,⟨Z1087,(R u39 Z2412 39),(R (R Z5035 u15 15) u79 79),(R Z7428 u40 40)⟩,⟨Z1322,(R u121 Z2938 121),Z5982,Z1322⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z1436,(R u121 Z3036 121),Z6122⟩,⟨Z440,Z1805,Z3375,Z6450⟩,⟨Z895,Z2198,Z3827,(R Z6940 u40 40)⟩,⟨Z1135,Z2660,(R (R Z5509 u32 32) u96 96),(R (R Z7622 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z1498,Z3097,Z6206⟩,⟨(R u4 Z560 4),(R u68 Z1854 68),Z3441,(R Z6532 u64 64)⟩,⟨(R u4 Z976 4),(R u48 Z2248 48),Z3866,(R Z7081 u64 64)⟩,⟨Z1182,(R u117 Z2737 117),(R (R Z5597 u32 32) u96 96),(R Z7770 u40 40)⟩⟩,⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),Z1544,(R (R (R Z3181 u46 46) u58 58) u64 64),Z6294⟩,⟨(R (R Z621 u14 14) u15 15),Z1924,Z3589,Z6642⟩,⟨(R u68 Z1015 68),(R u110 Z2382 110),(R (R Z4938 u15 15) u79 79),(R Z7201 u64 64)⟩,⟨(R u121 Z1270 121),(R u117 Z2847 117),Z5795,(R u121 Z1270 121)⟩⟩,⟨⟨Z384,(R u65 Z1698 65),Z3260,Z6362⟩,⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z2081 u103 103) u112 112) u120 120),Z3739,(R Z6773 u40 40)⟩,⟨Z1104,(R (R Z2448 u103 103) u112 112),(R (R Z5118 u32 32) u96 96),(R Z7473 u64 64)⟩,⟨Z1330,(R u121 Z2944 121),Z5998,Z1330⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z1445 u91 91) u96 96),Z3072,Z6138⟩,⟨(R (R Z490 u66 66) u106 106),(R (R Z1816 u67 67) u103 103),Z3384,Z6474⟩,⟨(R (R Z915 u66 66) u114 114),Z2219,Z3831,(R Z6991 u64 64)⟩,⟨Z1161,Z2666,(R (R Z5519 u32 32) u96 96),(R Z7675 u40 40)⟩⟩,⟨⟨Z228,Z1507,Z3101,Z6226⟩,⟨(R u4 Z566 4),(R u68 Z1862 68),Z3470,Z6562⟩,⟨(R u4 Z986 4),Z2278,Z3875,(R Z7127 u64 64)⟩,⟨(R Z1203 u32 32),(R u117 Z2742 117),(R (R Z5629 u32 32) u96 96),(R Z7802 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z1553,Z3206,Z6310⟩,⟨(R u78 Z634 78),(R (R (R Z1950 u40 40) u46 46) u54 54),Z3613,(R Z6662 u40 40)⟩,⟨(R u117 Z1053 117),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96),(R Z7259 u40 40)⟩,⟨(R Z1282 u91 91),(R (R u56 (R (R Z2885 u40 40) u54 54) 56) u64 64),Z5935,(R Z1282 u91 91)⟩⟩,⟨⟨(R u1 Z395 1),Z1712,(R (R (R Z3314 u96 96) u112 112) u120 120),Z6394⟩,⟨(R u78 Z699 78),(R u57 (R u42 Z2089 42) 57),Z3762,(R Z6792 u64 64)⟩,⟨Z1117,(R u48 Z2461 48),Z5227,(R Z7487 u64 64)⟩,⟨Z1338,(R u121 Z2979 121),Z6022,Z1338⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u27 Z1349 27),(R u57 Z3011 57),Z6054⟩,⟨(R u65 Z422 65),(R (R (R Z1763 u66 66) u106 106) u114 114),Z3351,Z6414⟩,⟨(R u65 Z840 65),(R u42 Z2138 42),Z3780,(R Z6838 u64 64)⟩,⟨Z1125,(R u121 (R u117 Z2551 117) 121),(R (R Z5246 u32 32) u96 96),(R Z7530 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z1474,Z3088,(R Z6166 u64 64)⟩,⟨(R (R (R Z544 u67 67) u79 79) u91 91),(R u4 Z1828 4),Z3417,Z6498⟩,⟨(R (R Z964 u67 67) u91 91),Z2233,Z3840,Z7038⟩,⟨Z1172,(R (R Z2713 u114 114) u120 120),Z5551,(R Z7718 u40 40)⟩⟩,⟨⟨(R u78 Z268 78),Z1531,(R u57 (R u53 Z3123 53) 57),Z6246⟩,⟨(R u68 Z583 68),(R u53 (R u39 Z1874 39) 53),Z3493,Z6602⟩,⟨(R u68 Z1002 68),(R (R Z2294 u106 106) u112 112),Z3881,(R Z7161 u40 40)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u117 Z2749 117),(R (R Z5652 u32 32) u96 96),(R Z7834 u40 40)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z3235 u55 55) u64 64),Z6330⟩,⟨(R u110 (R u78 Z685 78) 110),(R u110 Z1968 110),Z3677,Z6702⟩,⟨(R u117 Z1067 117),(R u48 (R u39 Z2406 39) 48),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96),(R Z7386 u40 40)⟩,⟨Z1305,(R u121 Z2934 121),Z5970,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u27 Z1398 27),(R u121 Z3026 121),(R Z6100 u64 64)⟩,⟨(R u65 Z430 65),(R Z1789 u3 3),Z3359,Z6438⟩,⟨Z864,Z2189,Z3806,(R Z6882 u64 64)⟩,⟨Z1129,(R (R (R u50 (R Z2585 u49 49) 50) u54 54) u58 58),(R (R Z5347 u32 32) u96 96),(R Z7582 u40 40)⟩⟩,⟨⟨(R u65 Z206 65),Z1495,Z3094,Z6190⟩,⟨(R u4 Z554 4),(R u68 Z1848 68),Z3425,Z6514⟩,⟨(R (R Z969 u67 67) u91 91),Z2242,Z3860,(R Z7067 u64 64)⟩,⟨Z1179,(R Z2717 u120 120),(R (R Z5590 u32 32) u96 96),(R Z7756 u40 40)⟩⟩,⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),Z1535,(R u121 (R u117 Z3149 117) 121),Z6274⟩,⟨(R u68 Z590 68),(R u117 Z1914 117),Z3583,(R Z6626 u64 64)⟩,⟨(R u68 Z1010 68),(R u110 Z2323 110),Z3885,(R Z7182 u40 40)⟩,⟨(R u57 Z1242 57),(R u117 Z2789 117),Z5701,(R u57 Z1242 57)⟩⟩,⟨⟨(R u68 Z377 68),(R u65 Z1689 65),Z3247,Z6350⟩,⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z2077 u103 103) u112 112) u120 120),Z3733,Z6732⟩,⟨Z1088,(R u39 Z2415 39),(R (R Z5075 u32 32) u96 96),(R Z7433 u64 64)⟩,⟨Z1325,(R u121 Z2939 121),Z5986,Z1325⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z1441 u91 91) u96 96),(R u121 Z3037 121),Z6126⟩,⟨(R (R Z461 u2 2) u14 14),(R (R Z1813 u67 67) u103 103),Z3376,Z6454⟩,⟨Z901,Z2207,Z3828,(R Z6945 u64 64)⟩,⟨Z1146,Z2661,(R (R Z5512 u32 32) u96 96),(R Z7642 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z1499,Z3098,(R Z6210 u40 40)⟩,⟨(R u4 Z561 4),(R u68 Z1857 68),Z3443,Z6538⟩,⟨(R u4 Z980 4),(R u48 (R u42 Z2254 42) 48),Z3868,(R Z7089 u40 40)⟩,⟨(R u56 Z1186 56),(R u117 Z2738 117),(R (R Z5617 u32 32) u96 96),(R Z7782 u40 40)⟩⟩,⟨⟨Z334,(R u78 Z1545 78),Z3197,Z6298⟩,⟨(R u78 Z631 78),(R (R (R Z1945 u40 40) u46 46) u54 54),Z3601,Z6646⟩,⟨(R u68 Z1016 68),(R u110 (R u78 Z2383 78) 110),(R (R (R (R Z4939 u15 15) u32 32) u79 79) u96 96),(R Z7221 u40 40)⟩,⟨(R u121 Z1271 121),(R (R Z2857 u103 103) u120 120),Z5808,(R u121 Z1271 121)⟩⟩,⟨⟨Z387,(R u65 Z1700 65),Z3263,Z6370⟩,⟨(R u110 (R u78 Z696 78) 110),(R (R Z2082 u112 112) u120 120),Z3756,(R Z6778 u64 64)⟩,⟨Z1113,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z5122 u32 32) u96 96),(R Z7476 u40 40)⟩,⟨Z1335,(R u121 Z2945 121),Z6002,Z1335⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z1446 u96 96),(R (R Z3073 u58 58) u64 64),(R Z6146 u40 40)⟩,⟨(R (R Z515 u3 3) u15 15),(R (R Z1817 u67 67) u103 103),Z3385,Z6486⟩,⟨(R u27 Z935 27),Z2220,Z3833,(R Z7024 u40 40)⟩,⟨Z1163,(R u56 (R u50 Z2667 50) 56),(R (R Z5520 u32 32) u96 96),(R (R Z7677 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),Z1509,Z3102,(R Z6230 u64 64)⟩,⟨(R u68 Z574 68),(R u68 Z1863 68),Z3471,(R Z6566 u64 64)⟩,⟨(R u4 Z987 4),(R (R Z2289 u106 106) u112 112),Z3876,(R Z7131 u40 40)⟩,⟨Z1209,(R u117 Z2744 117),(R (R Z5630 u32 32) u96 96),(R Z7805 u40 40)⟩⟩,⟨⟨(R u4 Z345 4),(R u27 Z1564 27),Z3211,Z6314⟩,⟨(R u78 Z635 78),(R u110 Z1952 110),Z3644,(R Z6666 u40 40)⟩,⟨(R u117 Z1056 117),Z2401,(R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96),(R (R Z7282 u40 40) u64 64)⟩,⟨Z1288,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z5954,Z1288⟩⟩,⟨⟨(R u1 Z396 1),(R u50 (R u42 Z1726 42) 50),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z6398 u64 64)⟩,⟨Z758,(R u121 Z2121 121),Z3763,(R Z6800 u40 40)⟩,⟨Z1118,(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R Z5235 u32 32) u96 96),(R Z7488 u64 64)⟩,⟨Z1339,Z2999,(R Z6026 u64 64),Z1339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14421 ok14421)
