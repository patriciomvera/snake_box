import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s33910 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 990899676335702084) (lf 90117)) (node (lf 88255274414891845003001860) (lf 1035953267547095140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 8265123247394833252438) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 140752723869788) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879637135) (lf 138546787287084) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192777) (lf 140754333827084) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 6789077440436839301140) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1026919677798285319) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 8043618185729653817398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126020867820241098) (lf 1022413883174158368) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153056760913395896) (lf 855768596964950042) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14698373275) (lf 1144027564110495822) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 8265123232001670463546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 1022421581366280248) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 140750106165284) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 15503532199) (lf 1135039056419192944) (lf 15503532199) (lf 15503532199)) (node (lf 14564270277) (lf 8412724223781565628506) (lf 14564270277) (lf 14564270277)) (node (lf 1941733) (lf 8117360102938608271372) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1080987063388209196) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 140752723230734) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 1153018271562596372) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879251) (lf 1035927976698888197) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 1135007169977679926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980386013) (lf 1130524463487221792) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690716) (lf 846773497706709024) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14832607393) (lf 138547525812308) (lf 14832607393) (lf 14832607393)) (node (lf 1564855) (lf 1035941170838667342) (lf 1564855) (lf 1564855)) (node (lf 135805324288167) (lf 12617277520) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293463) (lf 855787295105073200) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3211609) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 1144013269854748716) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 9298185957018279116896) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 1153002877996924942) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695887) (lf 100064484048940) (lf 1695887) (lf 1695887)) (node (lf 3691405347) (lf 837768492375031860) (lf 3691405347) (lf 3691405347)) (node (lf 65426780905495) (lf 140752723279892) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 140747421122580) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 981886982408585274) (lf 5972893717) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 8855446061760190873654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576329145255411790) (lf 1022438072698765348) (lf 1576329145255411790) (lf 1576329145255411790)) (node (lf 1153061709118554302) (lf 7969849211738563002400) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12819062935) (lf 1144031962157006934) (lf 12819062935) (lf 12819062935)) (node (lf 14161584323) (lf 8412724217184495861838) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 124807321092158) (lf 15638257893) (lf 15638257893)) (node (lf 3195173) (lf 855787295641944120) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598057) (lf 3391845) (lf 598057) (lf 598057)) (node (lf 3959775267) (lf 1080966172666970156) (lf 3959775267) (lf 3959775267)) (node (lf 44535523106831) (lf 1022395190134030348) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107210014896) (lf 1153022669206519822) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879456909) (lf 138546786959365) (lf 11879456909) (lf 11879456909)) (node (lf 11363446580124630417428) (lf 8412697181293080428596) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 53332287348821) (lf 1022405086678351898) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001657) (lf 828744800177422358) (lf 17249001657) (lf 17249001657))) (node (node (lf 50031738707979) (lf 981897974504865797) (lf 50031738707979) (lf 50031738707979)) (node (lf 833265998702641304) (lf 8855364999165921312826) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709823844512) (lf 1022418282294476848) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326211) (lf 1153040262600785952) (lf 3326211) (lf 3326211))) (node (node (lf 15100813465) (lf 1144034160575987719) (lf 15100813465) (lf 15100813465)) (node (lf 56630687948871) (lf 1008926169741606996) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 140752723689542) (lf 892971) (lf 892971)) (node (lf 3391797) (lf 990910677894529112) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 140750776565830) (lf 155659)) (node (lf 1026913085091496068) (lf 1135032459483644004) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416071) (lf 9371927891819419615318) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 639588118269378572) (lf 1663147) (lf 1663147))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 16040468623) (lf 1026938369496236076) (lf 16040468623) (lf 16040468623)) (node (lf 101553901350691461298454544) (lf 1022407284896333838) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 6493974571253223391252) (lf 2007219) (lf 2007219))) (node (node (lf 10182981044251920580612) (lf 1080962875541815348) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424645268) (lf 9297996782744185028662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126020317460381850) (lf 124807187529760) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056315) (lf 1044919782925271066) (lf 2056315) (lf 2056315))) (node (node (lf 14832378011) (lf 119855827861588) (lf 14832378011) (lf 14832378011)) (node (lf 16980091061) (lf 9371927876426256826426) (lf 16980091061) (lf 16980091061)) (node (lf 128108474179749) (lf 138001057972280) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293455) (lf 8117540260117842952228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 1144046255808168048) (lf 15503646887) (lf 15503646887)) (node (lf 5302214723) (lf 9371954915616207143002) (lf 5302214723) (lf 5302214723)) (node (lf 8523751535) (lf 8117423153333391573004) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155211) (lf 3473789) (lf 1155211) (lf 1155211)) (node (lf 7583703085) (lf 1080989262411497516) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610181) (lf 1130491477332590612) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852564565) (lf 828743700665794580) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282159251) (lf 1135007170581987382) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 8412679167994082541622) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510305367) (lf 140754333990944) (lf 6510305367) (lf 6510305367)) (node (lf 141304224522429) (lf 1153018272367902752) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832607373) (lf 139647037456468) (lf 14832607373) (lf 14832607373)) (node (lf 4228325425) (lf 8043744299713359953998) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394310) (lf 124809066807384) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244315) (lf 882802289357127728) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 981884780365135916) (lf 15637749927) (lf 15637749927)) (node (lf 14832672909) (lf 9371981940512506298464) (lf 14832672909) (lf 14832672909)) (node (lf 62129454063665) (lf 693632413309550606) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473615) (lf 5637505029) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 7896134304032744914996) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1022407285433204758) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 1153006177068728342) (lf 2089207) (lf 2089207))) (node (node (lf 10268893333) (lf 1035930177802911802) (lf 10268893333) (lf 10268893333)) (node (lf 3825655861) (lf 8855464076158700388406) (lf 3825655861) (lf 3825655861)) (node (lf 6510321697) (lf 1022413883576811558) (lf 6510321697) (lf 6510321697)) (node (lf 17249067249) (lf 7305793446681575456800) (lf 17249067249) (lf 17249067249))) (node (node (lf 87971266216078) (lf 1026940570734198874) (lf 87971266216078) (lf 87971266216078)) (node (lf 1613893) (lf 9371954909019137376334) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 140754334236734) (lf 15638257833) (lf 15638257833)) (node (lf 3211559) (lf 882806687403638840) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3539301) (lf 1384583) (lf 1384583)) (node (lf 1400971) (lf 963883575726948396) (lf 1400971) (lf 1400971)) (node (lf 5302181903) (lf 1022407284762116108) (lf 5302181903) (lf 5302181903)) (node (lf 1153054011597586608) (lf 882783597659455502) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1543675923) (lf 139646432804871) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741415444) (lf 9371927873127721943092) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12691792317210438467608) (lf 103364428587034) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248985321) (lf 1153025968278323222) (lf 17248985321) (lf 17248985321))) (node (node (lf 1270064576834265098) (lf 1008919575289135182) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 32439015923739) (lf 981886979388637242) (lf 32439015923739) (lf 32439015923739)) (node (lf 827491) (lf 1022424879364341808) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 6789149506826970382372) (lf 3383707) (lf 3383707))) (node (node (lf 87650737709102135901454371) (lf 1026943869403299936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821735768226848774) (lf 1135026961187029076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 124809334456400) (lf 811051) (lf 811051)) (node (lf 3522869) (lf 882809985938522174) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 990910671452045392) (lf 1204357)) (node (lf 1368103) (lf 1144039658738401380) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 9371954913417183887446) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 5903633720499123699724) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 3391859) (lf 9597722763) (lf 9597722763)) (node (lf 16040386703) (lf 1008926169741606956) (lf 16040386703) (lf 16040386703)) (node (lf 6107603027) (lf 138001326915598) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 8117288049742616723476) (lf 2023603) (lf 2023603))) (node (node (lf 12147925139) (lf 837769595174993974) (lf 12147925139) (lf 12147925139)) (node (lf 65425170178103) (lf 8265069186607118663734) (lf 65425170178103) (lf 65425170178103)) (node (lf 68725718605909) (lf 1130511269347491872) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007675) (lf 1153049058291286042) (lf 1007675) (lf 1007675))) (node (node (lf 12684845197) (lf 125351037140999) (lf 12684845197) (lf 12684845197)) (node (lf 8523341883) (lf 9371954898024021098554) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 140752723574840) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 855787294433984550) (lf 3227925) (lf 3227925)))) (node (node (node (lf 303109) (lf 3260753) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 1144052852877934716) (lf 3288670247) (lf 3288670247)) (node (lf 6107521035) (lf 8855473103149164445786) (lf 6107521035) (lf 6107521035)) (node (lf 8523735119) (lf 140746884251660) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593089371192508422) (lf 3383707) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 1144040757645852716) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632900) (lf 124807187431444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007269) (lf 855765298430066708) (lf 2007269) (lf 2007269))) (node (node (lf 7896026202252887867526) (lf 1144014369970962486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841255) (lf 8265123229802647207990) (lf 105015642841255) (lf 105015642841255)) (node (lf 8523620439) (lf 103365099675684) (lf 8523620439) (lf 8523620439)) (node (lf 9445872513899808129212) (lf 8560118000500578123808) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282853200012) (lf 1008923973335646294) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 175926021652528) (lf 9298122896727891165262) (lf 175926021652528) (lf 175926021652528)) (node (lf 1908841) (lf 138003474776156) (lf 1908841) (lf 1908841)) (node (lf 3178785) (lf 8560181059691454447664) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598023) (lf 3342685) (lf 598023) (lf 598023)) (node (lf 12416589993) (lf 1080963973643681836) (lf 12416589993) (lf 12416589993)) (node (lf 120959836651660) (lf 9371981942711529554020) (lf 120959836651660) (lf 120959836651660)) (node (lf 13577312605488242360368) (lf 8117288046444081840142) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5435957261) (lf 123151745122309) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 9371873829932193398836) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 124807187447830) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 8560009908611962896406) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 1144016568389681157) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 9371981917422762115126) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800657) (lf 1022424878693253158) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050849) (lf 8117459193125526880288) (lf 17249050849) (lf 17249050849))) (node (node (lf 104463940632718) (lf 1080983766262743130) (lf 104463940632718) (lf 104463940632718)) (node (lf 11953940559313576148996) (lf 9371981930616901648462) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241449) (lf 1044959921273897028) (lf 15638241449) (lf 15638241449)) (node (lf 3375405) (lf 990896384243367998) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384581) (lf 3178857) (lf 1384581) (lf 1384581)) (node (lf 11068262641749675245580) (lf 1080977167783411756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 113813011087502) (lf 124807187365900) (lf 113813011087502) (lf 113813011087502)) (node (lf 958515) (lf 8560181040999756775438) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 837768495663366196) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 9371954894725486215220) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384969) (lf 124804905173018) (lf 14564384969) (lf 14564384969)) (node (lf 16443580601) (lf 140747555340310) (lf 16443580601) (lf 16443580601))) (node (node (lf 1794203) (lf 1035941173053407310) (lf 1794203) (lf 1794203)) (node (lf 11585104749883086422042) (lf 1135009369000935482) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876195) (lf 1022438073504071728) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 7231916400593078714404) (lf 3260681) (lf 3260681))) (node (node (lf 12013854883) (lf 1135030259721961477) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 1080987063388209236) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 17181728848) (lf 1941731) (lf 1941731)) (node (lf 3211577) (lf 990896377800818750) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 140753058463824) (lf 1204359)) (node (lf 10847144912192706764806) (lf 1135033558256893959) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7047159881) (lf 9371981935014948159574) (lf 7047159881) (lf 7047159881)) (node (lf 16175177957) (lf 8117288045344570212364) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 1071953479747289230) (lf 1135026961187029036) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14430134419) (lf 137998239399950) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 7231862348601457147924) (lf 1859795) (lf 1859795))) (node (node (lf 10256632912558071889926) (lf 963870384741597238) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93694038668630720082395158) (lf 9371873831031705026614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101305051) (lf 137999447359520) (lf 15101305051) (lf 15101305051)) (node (lf 2056379) (lf 7010510433512864399392) (lf 2056379) (lf 2056379))) (node (node (lf 12684894357) (lf 131950455947348) (lf 12684894357) (lf 12684894357)) (node (lf 12819325111) (lf 9372080998813587701818) (lf 12819325111) (lf 12819325111)) (node (lf 57731273252903) (lf 107764756799556) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 1153042462026727462) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3473749) (lf 1351813) (lf 1351813)) (node (lf 3825541157) (lf 1008905279020367916) (lf 3825541157) (lf 3825541157)) (node (lf 1663115) (lf 9372026973210245202010) (lf 1663115) (lf 1663115)) (node (lf 1974511) (lf 5903624714399380570126) (lf 1974511) (lf 1974511))) (node (node (lf 13892722831) (lf 3539327) (lf 13892722831) (lf 13892722831)) (node (lf 3691421747) (lf 8264961099116549947444) (lf 3691421747) (lf 3691421747)) (node (lf 5973401671) (lf 124804502519828) (lf 5973401671) (lf 5973401671)) (node (lf 16443547829) (lf 8117450179329202356244) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410071) (lf 102263507550266) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 9298140897932261146678) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523571279) (lf 1022424878559035428) (lf 8523571279) (lf 8523571279)) (node (lf 14093884496544902529086) (lf 972880884343177248) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805764239) (lf 1135024762768031830) (lf 10805764239) (lf 10805764239)) (node (lf 175925618933792) (lf 8486484171881704013902) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454227497) (lf 17181728956) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326241) (lf 8117540266714912718896) (lf 3326241) (lf 3326241)))) (node (node (node (lf 335889) (lf 3318163) (lf 335889) (lf 335889)) (node (lf 1400875) (lf 102260219002924) (lf 1400875) (lf 1400875)) (node (lf 129757137633420) (lf 9372081023002843512934) (lf 129757137633420) (lf 129757137633420)) (node (lf 141303419347177) (lf 1153012773601722382) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956877) (lf 126450682658821) (lf 9731956877) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 1144013269855010868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076770979996205891734) (lf 137998776270870) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 792716003158392854) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942553) (lf 113258623828046) (lf 14563942553) (lf 14563942553)) (node (lf 12416639145) (lf 7896134307331279798330) (lf 12416639145) (lf 12416639145)) (node (lf 141302345474265) (lf 1022435873809694758) (lf 141302345474265) (lf 141302345474265)) (node (lf 3187075) (lf 990879885126402080) (lf 3187075) (lf 3187075))) (node (node (lf 1297089471455625232) (lf 1135026961187028999) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15369543875) (lf 981902372551442516) (lf 15369543875) (lf 15369543875)) (node (lf 909421) (lf 138001997496390) (lf 909421) (lf 909421)) (node (lf 3522861) (lf 140750777450566) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646737) (lf 3342697) (lf 1646737) (lf 1646737)) (node (lf 11068532859376786243596) (lf 119852807913516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071970524325265550) (lf 137998105182220) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811091) (lf 1153040261392826382) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 98964972666932) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 9372080995515052818484) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 140752723329050) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248755897) (lf 8117288053041151606810) (lf 17248755897) (lf 17248755897))) (node (node (lf 12550627475) (lf 1135020364855738446) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 8486466146488078221370) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 140749300523056) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 846777896021721124) (lf 3195149) (lf 3195149))) (node (node (lf 29140078370853) (lf 1144037459580928096) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 1135033558256894036) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 1044959922616074328) (lf 1958115) (lf 1958115)) (node (lf 3359035) (lf 1153042463637340222) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 1044942872669454404) (lf 90119)) (node (lf 125906229436579) (lf 1035953267681312868) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 8486484176279750525014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 140754334482524) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 16040468647) (lf 139646433132588) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192721) (lf 1022398488803180558) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056437) (lf 675621313334919188) (lf 2056437) (lf 2056437))) (node (node (lf 46732801122323) (lf 1026919680147488820) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 8264979114614571089974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020867820241050) (lf 1022418281220735008) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1108019664322756792) (lf 1153025968546758682) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10805797013) (lf 117656670355540) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 8486484160886587736122) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076773038304280612) (lf 1022424879901212728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 1153025969217847332) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 1144046255204073477) (lf 12282290339) (lf 12282290339)) (node (lf 15638012101) (lf 8486511200076538052698) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 1153018271025725452) (lf 2072813) (lf 2072813))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288703017) (lf 1135030259721961516) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 140754333843470) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 7010591491709087449108) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282175639) (lf 1035927978779656246) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091763) (lf 1144014369366638646) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843421) (lf 1044959918857977888) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347548) (lf 7231916398394055458848) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684796045) (lf 139646433132549) (lf 12684796045) (lf 12684796045)) (node (lf 17114325175) (lf 1080977167783460942) (lf 17114325175) (lf 17114325175)) (node (lf 128108608413863) (lf 15235252304) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326231) (lf 140750106263600) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3227993) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 927841584031383596) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 9371972933313251541088) (lf 14698504331) (lf 14698504331)) (node (lf 2089199) (lf 5903633721598635327502) (lf 2089199) (lf 2089199))) (node (node (lf 1187857) (lf 102263507337260) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 8043618184630142189620) (lf 3959840803) (lf 3959840803)) (node (lf 103367511405016791359471638) (lf 140754333892628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798679) (lf 1153040261795479572) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 1008908577555300357) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651826838) (lf 9298167919530025418806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1044959919126413348) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678910) (lf 8117423164328507850784) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12819062927) (lf 1008926172224684122) (lf 12819062927) (lf 12819062927)) (node (lf 13624729795) (lf 8486511193479468286030) (lf 13624729795) (lf 13624729795)) (node (lf 128108608659625) (lf 138001460625470) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227941) (lf 140750106329144) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 1135009369000722476) (lf 3959775243) (lf 3959775243)) (node (lf 7449747535) (lf 1022398488668962828) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919587504) (lf 140750105985038) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879587985) (lf 138547391594540) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741530148) (lf 8486484157588052852788) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287332377) (lf 1130491477735243802) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577798361) (lf 8117396137233185439766) (lf 16577798361) (lf 16577798361))) (node (node (lf 1270046982567772170) (lf 981897977390645326) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1531963) (lf 9298086856935755857978) (lf 1531963) (lf 1531963)) (node (lf 140752589652128) (lf 103365904982064) (lf 140752589652128) (lf 140752589652128)) (node (lf 3416479) (lf 8560280130087163756576) (lf 3416479) (lf 3416479))) (node (node (lf 15100813457) (lf 1144034161180262490) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 1026940568519524436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 140754334302278) (lf 909411) (lf 909411)) (node (lf 3424565) (lf 140751985410136) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 8560280150977884684358) (lf 548875)) (node (lf 8412526037914533249156) (lf 1144039658134208517) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 8486511197877514797142) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 1152999579327774732) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 11476983951) (lf 1080981565829988396) (lf 11476983951) (lf 11476983951)) (node (lf 12396716473473078722576) (lf 1022413881966198798) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056439) (lf 6789122476433113088020) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840614172431630340) (lf 1135006071070359604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 9371783759039157452854) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 138001327063072) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 140747823775770) (lf 1024123) (lf 1024123))) (node (node (lf 10403094669) (lf 123154228576340) (lf 10403094669) (lf 10403094669)) (node (lf 138551150198964) (lf 8486511182484352008250) (lf 138551150198964) (lf 138551150198964)) (node (lf 134705543946405) (lf 1022435875017654328) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326223) (lf 1153042461892509732) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 1144052852273938437) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 8486529214475047567450) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 1153025967607234572) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187981) (lf 3506557) (lf 1187981) (lf 1187981)) (node (lf 7583703081) (lf 1135032458745249836) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 1022407285298987028) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 1153022669609173012) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642899) (lf 1144014369366392837) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 8855401025763917086774) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510305359) (lf 1022408385884373028) (lf 6510305359) (lf 6510305359)) (node (lf 9445872513900345131228) (lf 846777895753285664) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 846764701211852940) (lf 981902375437156438) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228325409) (lf 8265105228598277226574) (lf 4228325409) (lf 4228325409)) (node (lf 9076870068535266394278) (lf 138003206340696) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 7969876242132420296752) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 1008906378532012076) (lf 11879653541) (lf 11879653541)) (node (lf 15906414733) (lf 9298240000213807661152) (lf 15906414733) (lf 15906414733)) (node (lf 13577312605488510992464) (lf 1153006176531857422) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 8926167084) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 8043708256622689763380) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1022408384944848918) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 6493974572352735019030) (lf 2023655) (lf 2023655))) (node (node (lf 10805780631) (lf 1135009369000722437) (lf 10805780631) (lf 10805780631)) (node (lf 31339772813353) (lf 9298185933928534933558) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288977) (lf 1022418281623388198) (lf 6510288977) (lf 6510288977)) (node (lf 17249067233) (lf 882793493264105504) (lf 17249067233) (lf 17249067233))) (node (node (lf 104464343318678) (lf 1026940570868416602) (lf 104464343318678) (lf 104464343318678)) (node (lf 55531042021443) (lf 8486529207877977800782) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175145189) (lf 1022425980218163268) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 990893079265935416) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3359079) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 981897974504865836) (lf 12550758563) (lf 12550758563)) (node (lf 113813078204559) (lf 1022413881831981068) (lf 113813078204559) (lf 113813078204559)) (node (lf 974965) (lf 1153029266276384782) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 139647037456428) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447603) (lf 8486511179185817124916) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691792317210304249880) (lf 124807187480602) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248985305) (lf 891795194960723990) (lf 17248985305) (lf 17248985305))) (node (node (lf 1269907) (lf 1026933973664432206) (lf 1269907) (lf 1269907)) (node (lf 11585104751532957909034) (lf 1008908577555513402) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 1022425978875985968) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 747687703466000420) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1035951066443415557) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 1144034160575987796) (lf 118210990497987) (lf 118210990497987)) (node (lf 614443) (lf 138003473989712) (lf 614443) (lf 614443)) (node (lf 3408183) (lf 1153029269497610302) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 140751984590928) (lf 1335429)) (node (lf 10846928731713944436742) (lf 1080990361923141637) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7047028805) (lf 9371972927815693402198) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 1153003977374351372) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 16040583311) (lf 1026940568519524396) (lf 16040583311) (lf 16040583311)) (node (lf 6107619411) (lf 1022421578547707918) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 1153009475469443092) (lf 2056419) (lf 2056419))) (node (node (lf 12147957909) (lf 927841587722567734) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 8412643139197063512118) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057749) (lf 1022425977802244128) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072827) (lf 738678305187987488) (lf 2072827) (lf 2072827))) (node (node (lf 14832328845) (lf 126450682986501) (lf 14832328845) (lf 14832328845)) (node (lf 8523341879) (lf 9371972912422530613306) (lf 8523341879) (lf 8523341879)) (node (lf 9003074083391570215076) (lf 140754334187576) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 1044938478783889446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 565253) (lf 3342673) (lf 565253) (lf 565253)) (node (lf 3825541159) (lf 927840484519739436) (lf 3825541159) (lf 3825541159)) (node (lf 1695947) (lf 9298194960918998990938) (lf 1695947) (lf 1695947)) (node (lf 16175194343) (lf 1153040261258608652) (lf 16175194343) (lf 16175194343))) (node (node (lf 1216014781417381894) (lf 3408255) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 16174686353) (lf 1144046255204073516) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632852) (lf 138001326964756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007221) (lf 8117423157731438084116) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 927843786745823290) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 8412697182392592056374) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523620431) (lf 124807187562532) (lf 8523620431) (lf 8523620431)) (node (lf 9335178535360133824700) (lf 1153022670414479392) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805797015) (lf 1026938371710943318) (lf 10805797015) (lf 10805797015)) (node (lf 175926021652512) (lf 9371909873022863589454) (lf 175926021652512) (lf 175926021652512)) (node (lf 62129454243941) (lf 127555966140515) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211553) (lf 1153030368069730352) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204805) (lf 3162463) (lf 204805) (lf 204805)) (node (lf 15637815465) (lf 1135007169977434156) (lf 15637815465) (lf 15637815465)) (node (lf 129755929673868) (lf 9372026978707803340900) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577312604388730732592) (lf 1153009475066789902) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288604689) (lf 123154228576300) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 981883680853753908) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068102) (lf 138001326981142) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783959) (lf 1153009475603660822) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 9372026953419035902006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555800609) (lf 1022425978204897318) (lf 53332555800609) (lf 53332555800609)) (node (lf 17248952545) (lf 8560181050895361425440) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 1080983766396960858) (lf 1318945) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 9298239990318203011150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145161) (lf 140752723673156) (lf 16175145161) (lf 16175145161)) (node (lf 3391789) (lf 140750240579646) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1646725) (lf 3211625) (lf 1646725) (lf 1646725)) (node (lf 11068532859376786292772) (lf 1135020364117164076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1071970524325265550) (lf 138001326899212) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974947) (lf 1153030365788028942) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 927840484519739397) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 9371972909123995729972) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 137999044706330) (lf 14564384921) (lf 14564384921)) (node (lf 16443449529) (lf 1153042460952985622) (lf 16443449529) (lf 16443449529))) (node (node (lf 12550627475) (lf 1080977169192976462) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 1144016568389894202) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892579) (lf 1044959919931719728) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 7969786163542802956324) (lf 3293449) (lf 3293449))) (node (node (lf 12013887651) (lf 1135030259721961479) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 1135030259721961556) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056429) (lf 17181925456) (lf 2056429) (lf 2056429)) (node (lf 3227961) (lf 140750239694910) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1153042465382170712) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1144040757645852677) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 9298239994716249522262) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 8560009903114404757516) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369614) (lf 1144034160575987756) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14698569923) (lf 1022435872199081998) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 7969732111551181389844) (lf 1859763) (lf 1859763))) (node (node (lf 10256777027746147745798) (lf 981884783251111990) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730989123407855654) (lf 981884780365381686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 1022435873407041568) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 8117315077937450762272) (lf 2072701) (lf 2072701))) (node (node (lf 14832378005) (lf 138546787287045) (lf 14832378005) (lf 14832378005)) (node (lf 1564859) (lf 963883575726997582) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118798918) (lf 124807724630084) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211543) (lf 846777896827027504) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3490133) (lf 1613957) (lf 1613957)) (node (lf 7046766629) (lf 1026919677798285356) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 9372081016405773746266) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 6789068429939049660430) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892722831) (lf 126452897726469) (lf 13892722831) (lf 13892722831)) (node (lf 3959857203) (lf 8412535051706494795828) (lf 3959857203) (lf 3959857203)) (node (lf 5973401623) (lf 137998642053140) (lf 5973401623) (lf 5973401623)) (node (lf 2023543) (lf 8560181044298291658772) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 102260219002887) (lf 5972893719) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 9371927874227233570870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523538511) (lf 1022425978070679588) (lf 8523538511) (lf 8523538511)) (node (lf 1153061709118619886) (lf 990895282852692000) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12819112087) (lf 1135024762163740679) (lf 12819112087) (lf 12819112087)) (node (lf 4765294659) (lf 8855419053356566134862) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 17181409403) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359011) (lf 1153040263674527792) (lf 3359011) (lf 3359011)))) (node (node (node (lf 598033) (lf 3342687) (lf 598033) (lf 598033)) (node (lf 3020251171) (lf 981886979388424236) (lf 3020251171) (lf 3020251171)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 141303419347121) (lf 792711605111881742) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805715087) (lf 126452763508780) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 9298122882434240004148) (lf 1482805) (lf 1482805)) (node (lf 1108004270018969750) (lf 1022435872735952918) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577650871) (lf 8117360108436166410262) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139161) (lf 113258758045774) (lf 14564139161) (lf 14564139161)) (node (lf 12416639129) (lf 8043708259921224646714) (lf 12416639129) (lf 12416639129)) (node (lf 123709890961569) (lf 1044959919260631078) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195139) (lf 1044923081460154400) (lf 3195139) (lf 3195139))) (node (node (lf 1319065) (lf 1135026961925505114) (lf 1319065) (lf 1319065)) (node (lf 15369576645) (lf 1008923970718318676) (lf 15369576645) (lf 15369576645)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027)) (node (lf 3244337) (lf 118759872987216) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384601) (lf 3359083) (lf 1384601) (lf 1384601)) (node (lf 12819243179) (lf 123151745450028) (lf 12819243179) (lf 12819243179)) (node (lf 62127843434569) (lf 1022435872064864268) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 1153042460416114702) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 98961684070407) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 7600896327959819272246) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 140754333941786) (lf 1794139) (lf 1794139)) (node (lf 15638143161) (lf 1153009475872096282) (lf 15638143161) (lf 15638143161))) (node (node (lf 14698111123) (lf 1144027563506122757) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 8855401027962940342330) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 64328477483045) (lf 140754334122032) (lf 64328477483045) (lf 64328477483045)) (node (lf 3244301) (lf 7231952429390097743908) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 1144037459110920199) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1144040757645852756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056431) (lf 140752723837016) (lf 2056431) (lf 2056431)) (node (lf 3391803) (lf 1153049060707205182) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 990900775847329862) (lf 155655)) (node (lf 125906229469349) (lf 1080989263820882020) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 8855419057754612645974) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 140753059471464) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 12819243151) (lf 981902372551442476) (lf 12819243151) (lf 12819243151)) (node (lf 12396644407632502259728) (lf 1022401787338113038) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 1153003977911222292) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 1035926877187244037) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 8412553067204515938358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820175514) (lf 1130504672277626912) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1153056760108089528) (lf 882790194729222170) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10805797005) (lf 117656804573268) (lf 10805797005) (lf 10805797005)) (node (lf 139100906021045) (lf 8855419042361449857082) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076771388835266596) (lf 1022425979412856888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 7969876235535350530084) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 1144046255673950320) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 8855446081551400173658) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 1153022669072302092) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 3416479) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62125695672361) (lf 1144037459110920236) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133264076869) (lf 1022401787740766228) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 7231952420594004721684) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429659287) (lf 1080963975053443126) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957927) (lf 8043744286519220420662) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 1130531060557086752) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719037) (lf 792721500716531744) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832279693) (lf 139646903238740) (lf 14832279693) (lf 14832279693)) (node (lf 17114325175) (lf 1135020364117213262) (lf 17114325175) (lf 17114325175)) (node (lf 131407143297191) (lf 16845865040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 8117423173124600873008) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3277145) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 100061195714604) (lf 11879653543) (lf 11879653543)) (node (lf 13624713357) (lf 8855473106447699329120) (lf 13624713357) (lf 13624713357)) (node (lf 1958095) (lf 7305586271203111387150) (lf 1958095) (lf 1958095))) (node (node (lf 1140973581) (lf 113258623778860) (lf 1140973581) (lf 1140973581)) (node (lf 3959840787) (lf 8264979113515059462196) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 1022405086409916438) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 1153042460818767892) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 1008908580172857402) (lf 5972959257) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 9371954895824997842998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321753) (lf 140752723410980) (lf 6510321753) (lf 6510321753)) (node (lf 17249067261) (lf 8560145022098342395936) (lf 17249067261) (lf 17249067261))) (node (node (lf 12819030159) (lf 1008926169741606919) (lf 12819030159) (lf 12819030159)) (node (lf 14161600707) (lf 8855446074954330406990) (lf 14161600707) (lf 14161600707)) (node (lf 16175145191) (lf 1044959920871243838) (lf 16175145191) (lf 16175145191)) (node (lf 3309861) (lf 8117423177522647384120) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3457381) (lf 1187975) (lf 1187975)) (node (lf 1400995) (lf 1144016568389681196) (lf 1400995) (lf 1400995)) (node (lf 5436465167) (lf 1022405085738827788) (lf 5436465167) (lf 5436465167)) (node (lf 1153054011731837104) (lf 8117423154432903200782) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 792721505079378060) (lf 138546786959367) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11363716797751741530132) (lf 8855419039062914973748) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103971162662587912732344344) (lf 1022407285701640218) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577798329) (lf 855787293360242710) (lf 16577798329) (lf 16577798329))) (node (node (lf 1270064574753816586) (lf 981897977524863054) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 34638576115739) (lf 9371873833230728282170) (lf 34638576115739) (lf 34638576115739)) (node (lf 140752589619360) (lf 124807187660848) (lf 140752589619360) (lf 140752589619360)) (node (lf 3514795) (lf 1153042461624074272) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1026943867054456837) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1035947767908483156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 124809065988176) (lf 909387) (lf 909387)) (node (lf 3473717) (lf 140752253845596) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3473729) (lf 1153042464174211142) (lf 548883)) (node (lf 1026919682161262724) (lf 1144039658604183652) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028807) (lf 8855446079352376918102) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 666609716033650700) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812062219) (lf 3539313) (lf 1812062219) (lf 1812062219)) (node (lf 12819193999) (lf 1135024762163740716) (lf 12819193999) (lf 12819193999)) (node (lf 1728595) (lf 103363623280654) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7305631310497920057364) (lf 2023651) (lf 2023651))) (node (node (lf 10182981059645284720644) (lf 1144013270325116980) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930791) (lf 7896134305132256542774) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332555817045) (lf 1022421579755667488) (lf 53332555817045) (lf 53332555817045)) (node (lf 1040507) (lf 1153040262198132762) (lf 1040507) (lf 1040507))) (node (node (lf 12684845205) (lf 123154362794068) (lf 12684845205) (lf 12684845205)) (node (lf 1564735) (lf 8855446063959214129210) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 1022438074040942648) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 1153018272770555942) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106501) (lf 3211601) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 1144052852743716988) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 9298185953719744233562) (lf 5302214667) (lf 5302214667)) (node (lf 8523735143) (lf 8117450174931155845132) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 1144039658134208556) (lf 7583703057) (lf 7583703057)) (node (lf 51132995510293) (lf 1022413882368851988) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 972880883537870868) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 1144014369836744758) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669479) (lf 9298122883533751631926) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523620443) (lf 1022413883442593828) (lf 8523620443) (lf 8523620443)) (node (lf 9445872513900345131196) (lf 828750297735561248) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990879889287708812) (lf 981902375571374166) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228259873) (lf 8412679181188222074958) (lf 4228259873) (lf 4228259873)) (node (lf 8781695141208057757862) (lf 120958896332892) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293467) (lf 1153029268558086192) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 1026920777309929516) (lf 12416524453) (lf 12416524453)) (node (lf 15906611341) (lf 9372026976508780085344) (lf 15906611341) (lf 15906611341)) (node (lf 13577312605488510992432) (lf 6493974567954688507918) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 117656670355500) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 8265069185507607035956) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1022418280549646358) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023639) (lf 6789122477532624715798) (lf 2023639) (lf 2023639))) (node (node (lf 12416393367) (lf 1135009369605242938) (lf 12416393367) (lf 12416393367)) (node (lf 3825655849) (lf 9371972910223507357750) (lf 3825655849) (lf 3825655849)) (node (lf 6510288929) (lf 103365233893414) (lf 6510288929) (lf 6510288929)) (node (lf 141304358904033) (lf 8560172043696106668064) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 104464343318670) (lf 1035947767908483077) (lf 104464343318670) (lf 104464343318670)) (node (lf 55531042054213) (lf 9371972923417646891086) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789388489) (lf 124807723745348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 1044936275599687736) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3424615) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 1008919572671741996) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 1022418279878557708) (lf 131405532684431) (lf 131405532684431)) (node (lf 958563) (lf 891790796914212878) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 819754097153851444) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 8855446060660679245876) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 138001327013914) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248985273) (lf 8117459187627968741398) (lf 17248985273) (lf 17248985273))) (node (node (lf 1269899) (lf 1026933973798649934) (lf 1269899) (lf 1269899)) (node (lf 11585104751532957909018) (lf 1035930175722389562) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 811075) (lf 124806381568048) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 1153012775078117412) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1080987064797626464) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 1026943867054456916) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 127558583386192) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424567) (lf 891817185193279550) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1044956066809086032) (lf 1597573)) (node (lf 10847144904496058220550) (lf 1135033558256893957) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 8855473100950141190230) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 6493974566855176880140) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (node (lf 855780697633505422) (lf 1035947767908483116) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14698602707) (lf 1022425976594284558) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 6493992585651732906004) (lf 2056403) (lf 2056403))) (node (node (lf 810731505810817156) (lf 927841587856785462) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 8855364996966898057270) (lf 34638307581975) (lf 34638307581975)) (node (lf 1567320846489067610) (lf 1130512368859136032) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2089211) (lf 6494001599448057430048) (lf 2089211) (lf 2089211))) (node (node (lf 14832607387) (lf 126452763508820) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705591) (lf 9371981919621785370682) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 104466221916222) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 140750106181670) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3375445) (lf 1155205) (lf 1155205)) (node (lf 7046766631) (lf 98961684070444) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 9371981937213971415130) (lf 1663171) (lf 1663171)) (node (lf 17114734831) (lf 1153042460281896972) (lf 17114734831) (lf 17114734831))) (node (node (lf 1216014781350232070) (lf 3441023) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 131953274978448) (lf 1144052852273938476) (lf 131953274978448) (lf 131953274978448)) (node (lf 102762974726246480931749908) (lf 1022424877485293588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549861) (lf 1153025968144105492) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 927843786880041018) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 8486484158687564480566) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107619407) (lf 138001327095844) (lf 6107619407) (lf 6107619407)) (node (lf 2089087) (lf 855787294031331360) (lf 2089087) (lf 2089087))) (node (node (lf 10805797007) (lf 1026938371845161046) (lf 10805797007) (lf 10805797007)) (node (lf 175926021586976) (lf 8265123242996786741326) (lf 175926021586976) (lf 175926021586976)) (node (lf 57731273498665) (lf 127558584074344) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244321) (lf 990888681219424304) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335877) (lf 3244383) (lf 335877) (lf 335877)) (node (lf 15637881001) (lf 1144014369366392876) (lf 15637881001) (lf 15637881001)) (node (lf 129757137682572) (lf 9372081021903331885156) (lf 129757137682572) (lf 129757137682572)) (node (lf 141303419363561) (lf 1153011674090078222) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5436088337) (lf 125353251864620) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 1008905279020630068) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 1022425977131155478) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783927) (lf 846767999477399574) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563877013) (lf 1144016568389681159) (lf 14563877013) (lf 14563877013)) (node (lf 101717107974297) (lf 9372080996614564446262) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555735073) (lf 124805710479398) (lf 53332555735073) (lf 53332555735073)) (node (lf 1157564759124345056) (lf 1153030366995988512) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 6509830169) (lf 1135026961187028997) (lf 6509830169) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 9372026966613175435342) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145129) (lf 140754334285892) (lf 16175145129) (lf 16175145129)) (node (lf 3440941) (lf 990899682778251332) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253521) (lf 3228009) (lf 1253521) (lf 1253521)) (node (lf 11068532859376786292748) (lf 1144027563506122796) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130855776895118) (lf 1022425976460066828) (lf 130855776895118) (lf 130855776895118)) (node (lf 974931) (lf 990869989521752078) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 927840488210939956) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 9371981916323250487348) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272265) (lf 1022435873004388378) (lf 15101272265) (lf 15101272265)) (node (lf 17248887001) (lf 1153049058022850582) (lf 17248887001) (lf 17248887001))) (node (node (lf 12550627467) (lf 1080977169327194190) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 8043744288718243676218) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 140749300326448) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 8117360116132747804708) (lf 3326217) (lf 3326217))) (node (node (lf 8338730055520019054755) (lf 1135030260460388448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 1144037459110920276) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941707) (lf 1022438076188426328) (lf 1941707) (lf 1941707)) (node (lf 3277113) (lf 8117540274411494113342) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1153049062720471132) (lf 1597575)) (node (lf 11342766243) (lf 1144040758115811430) (lf 11342766243) (lf 11342766243)) (node (lf 14564270279) (lf 9372026971011221946454) (lf 14564270279) (lf 14564270279)) (node (lf 1974509) (lf 1153009474932572172) (lf 1974509) (lf 1974509))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176731336846) (lf 1026943867054456876) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14698569875) (lf 1022438071222370318) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 792714903646765076) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546404981246148614) (lf 981884783385329718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 1008906378532257846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810651) (lf 1130522264463933472) (lf 1810651) (lf 1810651)) (node (lf 1711436586065756268) (lf 8560036935707285307424) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684894349) (lf 138547391594580) (lf 12684894349) (lf 12684894349)) (node (lf 17114325179) (lf 981897974504915022) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 108864268427334) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227927) (lf 8117396151526836600880) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 1080962874132037676) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 8486529217773582450784) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 7305577264003856629774) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171595) (lf 139646903238663) (lf 1171595) (lf 1171595)) (node (lf 3557187603) (lf 9297978767246163886132) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 1022435872601735188) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 990873288056635412) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 963872583899070522) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925158) (lf 8412724203990356328502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576312652178309198) (lf 124805576261668) (lf 1576312652178309198) (lf 1576312652178309198)) (node (lf 9445881521099734106302) (lf 140750106132512) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819112079) (lf 1135024762902249558) (lf 12819112079) (lf 12819112079)) (node (lf 13356277955) (lf 9298140911126400680014) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960348811304) (lf 17181925564) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424547) (lf 1153042462697816112) (lf 3424547) (lf 3424547)))) (node (node (node (lf 335897) (lf 3514795) (lf 335897) (lf 335897)) (node (lf 3959791659) (lf 1008908577555300396) (lf 3959791659) (lf 3959791659)) (node (lf 5436465227) (lf 16845865059) (lf 5436465227) (lf 5436465227)) (node (lf 141303419314353) (lf 8117360104038119899150) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456911) (lf 131950321729580) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579221) (lf 9371909858729212428340) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108003719927611542) (lf 1044959918186889238) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249001705) (lf 1153018271696814102) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269787) (lf 963883578881130574) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 8265069188806141919290) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474209) (lf 140752723427366) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227907) (lf 140748226428960) (lf 3227907) (lf 3227907))) (node (node (lf 1319057) (lf 1144034160575987717) (lf 1319057) (lf 1319057)) (node (lf 1026930679425286276) (lf 1135024762163740756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007725) (lf 1022438074980466758) (lf 1007725) (lf 1007725)) (node (lf 3309873) (lf 120958896275536) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646745) (lf 3391851) (lf 1646745) (lf 1646745)) (node (lf 11879669903) (lf 125351037141036) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192783) (lf 1044959917515800588) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 1153049057485979662) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 1008905279020367877) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 837769591886659638) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241869851) (lf 1022407286104293408) (lf 6241869851) (lf 6241869851)) (node (lf 1153056760913527000) (lf 1153018271965249562) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12550627467) (lf 1144027563976278094) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 9298122885732774887482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 103366441852984) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 7305739405685070168100) (lf 3260685) (lf 3260685))) (node (node (lf 88253503491431971867082756) (lf 1144037459715145824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1144046255204073556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 140754334449752) (lf 1958091) (lf 1958091)) (node (lf 3440955) (lf 891820483728162884) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548871) (lf 3375425) (lf 1044943972181082182) (lf 548871)) (node (lf 810740302977712260) (lf 1135032459349426276) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4899528773) (lf 9298140915524447191126) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 5903597691702104670220) (lf 2056363) (lf 2056363))) (node (node (lf 1812045835) (lf 3441009) (lf 1812045835) (lf 1812045835)) (node (lf 16040583345) (lf 1008923970718318636) (lf 16040583345) (lf 16040583345)) (node (lf 12396716465226540187664) (lf 1022405085873045518) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007251) (lf 6789095454835348815892) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 1035926879268028468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 8855274924974350483510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224362949183415074970) (lf 103364831240224) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153055660596461752) (lf 990876586591518746) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12684894363) (lf 119855693643860) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 9298140900131284402234) (lf 16980091067) (lf 16980091067)) (node (lf 134705812644005) (lf 124806918438968) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260687) (lf 1044925280483409956) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3293511) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1144046255204073479) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 140750105968652) (lf 7584211047) (lf 7584211047))) (node (node (lf 1206988890464952324) (lf 3441021) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3288702993) (lf 1035953265466703916) (lf 3288702993) (lf 3288702993)) (node (lf 51133264076821) (lf 1022405086275698708) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566517) (lf 7305739396888977145876) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782161559) (lf 1135007169977434117) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8265105215404137693238) (lf 101717107957911) (lf 101717107957911)) (node (lf 2072797) (lf 140752723378208) (lf 2072797) (lf 2072797)) (node (lf 141304224653501) (lf 8117360113933724549152) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832607381) (lf 139646433132551) (lf 14832607381) (lf 14832607381)) (node (lf 2089151) (lf 1144027563506171982) (lf 2089151) (lf 2089151)) (node (lf 135805189808295) (lf 118759873077336) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195163) (lf 1153025970023153712) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1171591) (lf 3342681) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 963870381587218476) (lf 12416524455) (lf 12416524455)) (node (lf 14832722061) (lf 9298194964217533874272) (lf 14832722061) (lf 14832722061)) (node (lf 1974385) (lf 1153003977508569102) (lf 1974385) (lf 1974385))) (node (node (lf 2214731791) (lf 113258757996588) (lf 2214731791) (lf 2214731791)) (node (lf 12282405043) (lf 9371783757939645825076) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 1130491477466808342) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1153049057888632852) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 1026922978548154426) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 8486529194683838267446) (lf 1515577) (lf 1515577)) (node (lf 6510321745) (lf 140754334023716) (lf 6510321745) (lf 6510321745)) (node (lf 141304359002353) (lf 1153025968949411872) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 855771900466610318) (lf 1008926172358901850) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8338874188302428700867) (lf 9298167932724164952142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 140750239850558) (lf 15638257865) (lf 15638257865)) (node (lf 3162407) (lf 1153025970560024632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3506533) (lf 1253511) (lf 1253511)) (node (lf 1532075) (lf 113255335444524) (lf 1532075) (lf 1532075)) (node (lf 5302214727) (lf 1130491476795719692) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731804336) (lf 1153025967741452302) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1204243) (lf 139646903238700) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 9298140896832749518900) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691760790363645214744) (lf 1022413882771505178) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577667257) (lf 140750106050582) (lf 16577667257) (lf 16577667257))) (node (node (lf 1270064576834265106) (lf 1008919575154917454) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638576050203) (lf 963872580610719802) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214430691488) (lf 1022421580829409328) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3547567) (lf 1153049058693939232) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1026943869269082208) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1080983764853276756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 138003205521488) (lf 909355) (lf 909355)) (node (lf 3506485) (lf 140753059151976) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 1153049061244076102) (lf 77978150488493595035746308)) (node (lf 1026919682362613892) (lf 1144039658134208519) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436416069) (lf 9298167937122211463254) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 1153002877862707212) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885902347) (lf 3359091) (lf 2885902347) (lf 2885902347)) (node (lf 12819161231) (lf 1144031961552699436) (lf 12819161231) (lf 12819161231)) (node (lf 5839167571) (lf 124807187382286) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 720657309608706068) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 1144013269854748679) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930775) (lf 8043708257722201391158) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725987057755) (lf 1022424878290599968) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007707) (lf 1153042461221421082) (lf 1007707) (lf 1007707))) (node (node (lf 14832328853) (lf 125353251864660) (lf 14832328853) (lf 14832328853)) (node (lf 4228341815) (lf 9298167921729048674362) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229092) (lf 1044959920468590648) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 846777896155938854) (lf 3195157) (lf 3195157)))) (node (node (node (lf 172037) (lf 3244369) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 1144052852273938439) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 9371972930014716657754) (lf 6107521091) (lf 6107521091)) (node (lf 7449927759) (lf 990868890010124300) (lf 7449927759) (lf 7449927759))) (node (node (lf 1215980696489771014) (lf 3359103) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11216124826914660876304) (lf 1135033558256893996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64327135043605) (lf 103364025933844) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072821) (lf 140750106034196) (lf 2072821) (lf 2072821))) (node (node (lf 14429905047) (lf 1144014369366392839) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669463) (lf 9371909859828724056118) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272591) (lf 1022418281489170468) (lf 6510272591) (lf 6510272591)) (node (lf 9445872513900345000124) (lf 8117396142730743578656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853200020) (lf 1008923973201428566) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 3825606689) (lf 8855401038958056620110) (lf 3825606689) (lf 3825606689)) (node (lf 9076870067985174806694) (lf 124809335242844) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326235) (lf 891809488611885104) (lf 3326235) (lf 3326235)))) (node (node (node (lf 204807) (lf 3539291) (lf 204807) (lf 204807)) (node (lf 15637749925) (lf 1035927976698888236) (lf 15637749925) (lf 15637749925)) (node (lf 129757137682628) (lf 9372081019704308629600) (lf 129757137682628) (lf 129757137682628)) (node (lf 13577312605488510795824) (lf 720654011073822734) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 119855693643820) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 8486430114392524308532) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 103364160151574) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023607) (lf 720658409120333846) (lf 2023607) (lf 2023607))) (node (node (lf 14563877015) (lf 1135009369000722439) (lf 14563877015) (lf 14563877015)) (node (lf 3825655833) (lf 8855473083357955145782) (lf 3825655833) (lf 3825655833)) (node (lf 6510223393) (lf 124807187578918) (lf 6510223393) (lf 6510223393)) (node (lf 17249050865) (lf 891800692518862880) (lf 17249050865) (lf 17249050865))) (node (node (lf 104464343285902) (lf 1035947769988956250) (lf 104464343285902) (lf 104464343285902)) (node (lf 11953868501719538221060) (lf 8855473096552094679118) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638241481) (lf 1022438074846249028) (lf 15638241481) (lf 15638241481)) (node (lf 3326247) (lf 1153042463234687032) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253509) (lf 3457383) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 1026933971449659436) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855776895174) (lf 103363489062924) (lf 130855776895174) (lf 130855776895174)) (node (lf 958547) (lf 8117459183229922230286) (lf 958547) (lf 958547))) (node (node (lf 3422773267) (lf 819754097288069172) (lf 3422773267) (lf 3422773267)) (node (lf 103915996995749) (lf 9298167918430513791028) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272279) (lf 1022425977399590938) (lf 15101272279) (lf 15101272279)) (node (lf 16443580633) (lf 1044917583902015510) (lf 16443580633) (lf 16443580633))) (node (node (lf 1532059) (lf 1035941172919189582) (lf 1532059) (lf 1532059)) (node (lf 11585104751532957843482) (lf 1080966172667183162) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811043) (lf 1022435874480783408) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 846773497975144484) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1080987064931844192) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1035951066443415636) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958125) (lf 138004279394384) (lf 1958125) (lf 1958125)) (node (lf 3178809) (lf 1153030369009254462) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 140752253059152) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1135033558861054054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 9298194958719975735382) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 720652911562194956) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 3539315) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369638) (lf 1080983764853276716) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14430134467) (lf 124804099866638) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 6789140490831622602772) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 100064484294710) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 9298086854736732602422) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 124805307826208) (lf 15101305051) (lf 15101305051)) (node (lf 2056411) (lf 6789149504627947126816) (lf 2056411) (lf 2056411))) (node (node (lf 10805747853) (lf 131950321729620) (lf 10805747853) (lf 10805747853)) (node (lf 12819325111) (lf 9372026955618059157562) (lf 12819325111) (lf 12819325111)) (node (lf 65427989127207) (lf 124807321976894) (lf 65427989127207) (lf 65427989127207)) (node (lf 3326229) (lf 1153025969352065062) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 3288670245) (lf 981883680853491756) (lf 3288670245) (lf 3288670245)) (node (lf 1794251) (lf 9298239996915272777818) (lf 1794251) (lf 1794251)) (node (lf 16175194319) (lf 1153049057351761932) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187983) (lf 3473791) (lf 1187983) (lf 1187983)) (node (lf 1466419) (lf 819754093865517108) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1022425976996937748) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 882786896194338836) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797335) (lf 102260219002885) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322647) (lf 8855419040162426601526) (lf 135802505322647) (lf 135802505322647)) (node (lf 8523571287) (lf 1022421580024102948) (lf 8523571287) (lf 8523571287)) (node (lf 8523800687) (lf 103364831084576) (lf 8523800687) (lf 8523800687))) (node (node (lf 12819112091) (lf 1080981567239487574) (lf 12819112091) (lf 12819112091)) (node (lf 1441185969377509408) (lf 8412697195586731589710) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454227529) (lf 17181409379) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277089) (lf 140749300170800) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204817) (lf 3277151) (lf 204817) (lf 204817)) (node (lf 8560118009301034123428) (lf 927843783054671916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062970471896088716) (lf 9372026979807314968678) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 141303419363505) (lf 7305658328797149446158) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5436219409) (lf 125353386082348) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1135006070466052148) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068054) (lf 124804636737558) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781975) (lf 7305658333195195957270) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 12416458905) (lf 12416458905)) (node (lf 12416639157) (lf 927843783457488954) (lf 12416639157) (lf 12416639157)) (node (lf 53332287299617) (lf 137999850012710) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 972865486348484640) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 1135026961791287386) (lf 6509830161) (lf 6509830161)) (node (lf 11953940565910847266820) (lf 9372081009808703979598) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 8855486620552901755048) (lf 124807857963078) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457325) (lf 140750643232836) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384593) (lf 3309929) (lf 1384593) (lf 1384593)) (node (lf 11068532857727317475340) (lf 117653516222508) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130855776862350) (lf 124803965648908) (lf 130855776862350) (lf 130855776862350)) (node (lf 974899) (lf 140747018469390) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 927840488345157684) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 9372026952319524274228) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272217) (lf 1044959918455324698) (lf 15101272217) (lf 15101272217)) (node (lf 17248886969) (lf 720660608143589402) (lf 17248886969) (lf 17248886969))) (node (node (lf 14698373275) (lf 1135020364721520718) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 8265105217603160948794) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859747) (lf 140752723509296) (lf 1859747) (lf 1859747)) (node (lf 3178765) (lf 1153018272636338212) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 1144037459110920197) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 1144039658134208596) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 1130524467245318232) (lf 1941675) (lf 1941675)) (node (lf 3326265) (lf 1153040264614051902) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 1204363) (lf 1204363)) (node (lf 12282306727) (lf 1144040758250029158) (lf 12282306727) (lf 12282306727)) (node (lf 15638012103) (lf 9372081014206750490710) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 792710505600253964) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176328683662) (lf 1035951066443415596) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 981902380672499858) (lf 1044959917650018318) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 8117360107336654782484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777044238822162438) (lf 1026920779524898870) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407757334) (lf 1026920777310175286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 1022438072430329888) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756252) (lf 6789194540624220913696) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14832377997) (lf 138546787287047) (lf 14832377997) (lf 14832377997)) (node (lf 17114325179) (lf 1008919572671791182) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 124807858847814) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 1153022671488221232) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122887) (lf 3178841) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 1135006070465789996) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 8855464099248444571744) (lf 13893197963) (lf 13893197963)) (node (lf 1958119) (lf 666610815545278478) (lf 1958119) (lf 1958119))) (node (node (lf 13892706443) (lf 98964972404780) (lf 13892706443) (lf 13892706443)) (node (lf 3959873587) (lf 9371765743541136310324) (lf 3959873587) (lf 3959873587)) (node (lf 5839052823) (lf 1044959918052671508) (lf 5839052823) (lf 5839052823)) (node (lf 8523800663) (lf 1044916484390387732) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 981886982274367546) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 8486511180285328752694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1576329145255411798) (lf 1022435873675477028) (lf 1576329145255411798) (lf 1576329145255411798)) (node (lf 1153061709118619838) (lf 7305766425083811184672) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10403111055) (lf 1144031962022789206) (lf 10403111055) (lf 10403111055)) (node (lf 13624713411) (lf 9371927887421373104206) (lf 13624713411) (lf 13624713411)) (node (lf 13282160193960214593576) (lf 1022424880303865918) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178789) (lf 1153049059767681072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598041) (lf 3375461) (lf 598041) (lf 598041)) (node (lf 3020251147) (lf 1026922976333217836) (lf 3020251147) (lf 3020251147)) (node (lf 5436465223) (lf 15235252347) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837160) (lf 1153018271159943182) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10805715085) (lf 131948911886343) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 8265123228703135580212) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 140754333909014) (lf 1777753) (lf 1777753)) (node (lf 17249001689) (lf 846777895082197014) (lf 17249001689) (lf 17249001689))) (node (node (lf 50031738707987) (lf 963883579015348302) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 8486430117691059191866) (lf 12416622745) (lf 12416622745)) (node (lf 141302345441441) (lf 140754334040102) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260675) (lf 8117540257918819696672) (lf 3260675) (lf 3260675))) (node (node (lf 1843361) (lf 1144034161046044762) (lf 1843361) (lf 1843361)) (node (lf 1630279) (lf 1144031961552699476) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 1044959921408114758) (lf 893003) (lf 893003)) (node (lf 3375413) (lf 17181409360) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646761) (lf 3457387) (lf 1646761) (lf 1646761)) (node (lf 12819243175) (lf 131948912214060) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434513) (lf 140752723214348) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 5903633724897170210836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 1026919680013271092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 7896044233139708969014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584816600607743361050) (lf 1022408385615937568) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153056760913526968) (lf 140750106083354) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14698111115) (lf 1144027563506122759) (lf 14698111115) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 9371909862027747311674) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 64328208785445) (lf 124807187726392) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326221) (lf 1153022670682914852) (lf 3326221) (lf 3326221))) (node (node (lf 88255274378863047984037892) (lf 1035953265466703877) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1144052852273938516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 1044959922884509788) (lf 1958059) (lf 1958059)) (node (lf 3473723) (lf 8560181070686570725444) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p33910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18142fd8bad010241f40238a03136a378c23983e112d92eb66f987170c0a17ec06e8ca308ea11945d68bb6a2a3181422a514f8a9e37ca8a6c779113e1e6a8a5c6830d16228c37f85c50ba61c046208a090c8e01bc03384f709e60554661802f0e2e37cc06a8c211c06451c8a4c45b0802117c6f14c218aaa30842888beca28f37cc3028195035233ec6408453010e0f7405283bd0ef2378c44f8409105a121a4e5c68b0d06228c38084df1882282438b87150e12181461789cb09ee13cc6218c1317ee143c24786a51c061c7c45381a91136114c41b9143879212c24e5c6830d16228c37f8c410e2a364c2e985d5224e0ebc1598d7a9393272c4e48080975b14dc29c8baca2731f043b648a3a266174c6208719114644e46bd913707160d7c17a8d47045e357c1599080a27308c411b8d5f1a8e0bd484b48a38bf6228c33247718ee204244408792914744cc37d8dfd1882228c0d4819d0346380c69485671986154c2538bec9147310489991370df637f46f984150542174c1a38a090e1218143238c81005a034489c84550a16450c35283dd0e3e0ef44518de3114a011440483b9028a155c8a2c063091644ee89d876ea28745040d08d28a28310540a2855709d644fe245913d908644ee44c882ea273181422951378c0a44d601d803508a544ce2fd865ea25f011c14f47c391321f0a893ca0d14220202620c719224e0e2a504c5fb0d161a0c89787010dfe17542e986651412281c620913185660202620c717185a1c5462a84f7188144be38a8c550e2e30b42fd865f0df644b4620c52d188140be81783b0a25b077c2b2512b82b60202894c5391761449e349868b0d66172c37f82f50b1d449631c829aa247061c0ca8f42a2430b5c16a90d0a1b71c5432190da909f200c408884e907b226c41e511f9022200a88ec88b10dd42be2f690af0ffd42b638883952159446e1fc85a8a23322bc3fc87398e1a1ce433b836aa22f419445051158c9a0a8414b51138e220e3c856511187c23782858c56b2161443e30086990a0d44361f0859aa21710cc22751098846020286ac719204e0dfc81482d505ae43523d2c89d0f49427684e8062a04f1c64304826b04da409a3f9c1d906a61ed444c87f28ed31da43e851078c721992882c87f0bd9440e31a873aa2031b4c39d50d38e321a7416a82d721a6142287fc7190a3205dc28285030c121a741c047638ec6228a87ec76911421c7287dc2670c1543e638c8267073a190c3a18691070143de0608474a1eb05bc876484991622122879c3f9204543c61da90ef9146229440450ed8e320b3c1cc837aa1d71c641cf8742a1d31c641cd8380a1cf1c640c09032a1cb1b6c097834489b7220c32744d589b61a3c26a50e3887e10ec01450e1a16a437e38686bd0c5a1ce22cfc56b0b3d43762b9863d07f21b5c2d750db873a1cf286cc3a30e79435e12482430b1d21ee3b4887b0bd921362f688a1116221ea3b2c7651099212e452884aa1ab110c869c4410051434621c84350051433e154864ca19b16cc2ce50cb8aea15dc01450c98c9a431e45188a511091d663ac8781016143168168882a18718a4860c70d0e7142fe154864ea17b1c641cd8267215142ee2b886b50c3e163a85cc0c104ce0e6c14d50b78db604bc19f50b5a14a22ba859c69d09b921b644d886c90fb21f42f650b187c2167a857c88b10fd42b615f836aa157125436d812f09b942a60b78380a14f2124852c8b11141428e31f822aa14303c408a509f80c61fd484ec8810ee1426e169869f01fa0cfa84cc3bd07f9425e01c824303d6082a184c32906c10bfe17f8689061142563c78169913e1eca0b3c4950a0503de0b4800902cd03d607b80f50d3d424e1648378a1230b1c19f50238db2408a847c6910d3a134a846c03702a6020283fc5a3083e41fa845c1eb0412081c35c8302a11307ac10450878d660c0a7a6c04d078610cc1fd4f499e923d4c2038f4c9e9310342098f48a10b18f4841c4330c1500060058001095a0f3a83fc04b20fd42060258247010141fe115802707fd41f6026841f01013d9e7b386491eb941ee1b090798d660c1a83bc197033a0c1a3e0c89f0f81004e0258012a0eb090c02581eb0455004e1158013010141ce00580030002018c1f1876b103f227440f5071a0da1c8c837c8a10ed21fe4447836b0bd219fa836c5db0bc219fc1b5906b9126226c3fe506980ea13e2833c64508f105fe36684f109a505ee0bd817f005140d624a8717206a142422083fca0cb22c43fc5063825e0742812d0250a1141861f98028a07715a435586152075417e1a483b2a0bb04bc26b505b85920c1a82cc7130a4e1cca82bc1cb050a0722826c51f02e21c4c82650558ae21632829c39b1fa141463ce88990f09413e36d869ea09b10dc2824c5798ae14b4299853118622f3c60a904b8e2e05c481a50498a4e411e38986230d5e1cca407c8b9076a1d9e3b3880ea08b1c842f0836aa0870f6401450418e2e40d281fc6a70c2e1c7281cc36d0ce240e281ec8b30ff722943fd503b83f6161281cc36f0bc21c7281bc781113a20aa81ac43d20671254284487d914a21f2818c3bd08361ac41ee502f900e40b645888aea057185c39050298a0e1a741bf50278a0e409624d849d0051408e2b9863f045216ba810c6d50e852f2e313862b1795407e03a807b0569) (ReplayFast.packedGroup 6 0x1ee42e28a1700761634503840108ce0a84332446791c618542d8856908ce37f448586ab0b06218c44d87d504e6096412e894d0bdb0b3c2cdc3972151119e36786150b6215a434486a10de2160c42f88631162226c43587d504e6179c12e894d21b60e5c516833d0d7a08442ce401391c618e43dc85c5142e00ec2c68a0700de01b401b803900e201cc20081fb12161acc6fe89290026119c2cd83050d220b2489f894d2272200c40888b90dca1cf42f646e5874e17b686f8a2c8b37238c0fd890b0d6637f449486c50b6215a41a386fb0dca44fc2f682970e7a099c516894d057e44e43ff87fd1116226c43787ed0b360c741ef8117097e13544dc45ed8d8a238c0fd890b0c2a00dc1cd894d0e220afc89c87f90ffa22c444d885f112626742b486a90b0219fc24684a309421a7c1758eac88cf1ee42e28a170076163450388e303f6242c3598dfd12521b1430a86390b6215a401b8039080242bc182869105922534388825d22721ffc445886f10fe458c39e8a2d0c5a166c2f683df084e119c2378976a2c7238c494894d22721ffc445887f04ba1c4431c827b0c16109c2f6862f086625da857c1fb12161acc6fe8929142e16c41a386fb0dca44fc857914f8d52267289fc38d07261cf451650af925207ec48586c50c2a15a4857873d145a1c3489d894d057e44e43ff87fd1116226c43787ed1126166c18e867f07be12fc08b848d09b226e289dc2670706424a857c27b07360e9c305894d145a109c388825d227218b4857513984ba444a89bc86311361f52899c2b906920c6a835d06b0cfd37f601b8039058e0d5c1824de383f634ca6eac22f1ab5364e8b180629a8f09f41428380814f018c8b180a699bf18dc32f496d8c6a1cf248ac6330b55228e36491029087419440347b98c72197a2c6c5710d62172c2c64401a26e10023c0c88b10c91de66bd8d4704de32023acc03f0eb102ce01f80b28b3718b42cd476f91321dbc03147099066076440287b88acb44ec031440188021a0c345896d226617542fd86651146159448a91730b8a16c438486970c8e34a43bc86fb0f0202040aa8a031085330e031913903f9280e35186130ad20c140fb85830e3a27a6431889b114d210e38c89e88f03364c0a18df301aa038406e8c811946021401f80b10f0222743d8914f03b11de66f986830d1645cc69480d50e0237f420a81450aae1224417882b105a226444e889f10861e043bc84eb09d212dc50183ff077a375401984ab094a330c701908d034a03746408ca3010a0292501cde3008a12f466f814d0102038406e8c811946021405844018d061a2c4b691330baa17ec332891522e61714323845b1be634a406a8a030e0237f420a81450aae44fc200916f1bc603740228081211a0534661917119bd44fe6f98dfd082a12dc89f84e8a29305340404a039be64524279808101ba280a8a4d1491be545d626581ce98433084274517393ca272c380517181d212f4274811b22db20fc3ccc89d0f31357e27b80809397055c4e549158bf61814023804d08e6245437d8d5f22de45b2448c8a5112219fa8b7cdf31bc61184651516d8d2a0124026868b09b2257c6fe84bd1bc5357e0248cde922b181402385fb009a11cc02580490e2e1c5434b868b0682245466f8d5f0626364a6afc04b1abd2456498891d0a7224523b8c77100c545ae0ec8a0994121e728b4d165021221043c7c89f0f1d459e2888c28a2cb10442755163975a1db28b0c0e90235457638a915d17572eac294852b0a5a2eca5d5cbab179214d46084bab8a6e14e45d5515d8e2e1c548ae8c2922bf2ed429d8c00a2bb1c5c38a915922b730242978bbea2b314c42998ba88acb17ec2b2866482d305a43bc5157808e012c14c5155871e2d528a9c6bd0d8a2d5255ec2bb057e2af28a5c89b0fd9451e35591319136224c33f47e1914a1f82894c899108534d63d88c41913a1e02610c843141322643da49bd937a44a460349bd8a6e14ec5de4565a2661754451896d0d161a0c5048701188226f41af8157029a0d6c38c8adb0af2083c2b24adb87220e4c58445659b920a1434a868b0c0a17ec26b84750aca1c641c58adb18422a322b2c5310a7615945e349bd8baa1a2c341870118821c5c34a86050bf60acc040907d009213644de4c418e2a28c438c85790566020455a835f0716083c57c8c2183f634d2504d1330baa282438a8c21189e1c5438b8c3b0c0a17ec295852917ae307c237847509e6037483e4c2192da44cc2ea8715141228c438b8c3b0c0a17ec27b84ef0102307c06e84750a6a2f5a504d1330baa25b438b86050bf6282427b84ef13792ec64168bad913e1de24decbad0a6e14e44de8bb10102037423a4bad93b6301c040853b01ba11d45de4a09a26617544b687170c0a17ec5048c2713b614cc2988bbd180e11d427980dd0101282689985d512da14b450484f30a6e303a504c9f5226127a61c58dbc93cb05644e5c0e3010126d62e5865e92db17ec2e9865e914736f4345868311461c044da896d02b234a24b6c9b50d061a2c45186ff0ba617546208d290c0a17ec3328df3226e038c040907d008e378c2398ca308c225b24dac6830d16228c37f85c50ba617543808c4114121c5c2fd86471396452c3328df3226e03548a789b509de27944f48c210102380c06e91471407119465149b5a26e)) (q (ReplayFast.packedGroup 6 0x20da42dc89b10c52016402885a90a32014428481d900a207242cc80510f1211e4028846906720144194829900a20a2429c85910ed1f7642c87dc8f9b21643e647c590b21f123adc89f0eb5205644f88148f4f227c3d34757913a1d5a3e3c89d10a51ef644e87c68cff225c33f47bb912a19fa3bac88f0cfd07a63de81e88ee71eec0f440638eea018a3b6c77300c51dae3b680628ec31dac031400f8ec2003a3afc75f001d1d763ae800e8eb71d6c00750cd8c4e15ac866436b8e220daa1b6c71106d90dc638883708e471c2c39147218e161c8227fc70f09fd160e2b485828b0b15a42c243c3809a0f0a2f6c7150bd924562b9891491e3187447844018e261002881c7152205440638a9100a147012c85150d78ae2435a850c037214142660269098a173191485c50338e2e40ca0b3c71702cd424e38c9092a113090c844507f849241fa115c04b04550ffe02683fe8807013420143fd809a0ff21fdc04d07f51cfe38a873e8e831c543a0473b8e2a1cea3a1c7150e85408638a9020841300e410445058e2e1412281c7170a050e0638c83808a131c5c28445018e2e1402283c7170a0d1cbe389872e83eb15dc0fa43c78aea0f1a2d7c5730b5d04c60248130822b00dc08a458f8ae2163a2c8c5710b2116b62b985ac8b5715cc2d545a98ae616a2103c039040d083e01c820e841700e4105420d807208321eec03b07b90de638c837886f71c641bd437d8e320df21bfc71906fd40fe385903e8b2715c42c947338e261cca398c7130e611cb6389872c8e571c4c39550db8e16436a2c6c6190b19443e38b910ea06300ec81847578eae003a8bfc3ff0aea0f1434f517b8d3e03fc8b151798c0609b4135869f0933125c24c8028a2c7180c8b147b9828200cc3dc51638c02027c8654f7d9e7a3f0c1d78fa29ed30d2439e81fb1efa16647b4513f8c5a16721e1c3c307f944ee342868d0df9446e2b982292275438630a81fb04e5436e387870d187542be36686370ae6171488d4c178d7a1afc60b4e8d86b63a32854c7070a6614b45de4707978e14e461347058e0a1a0438350a5817e027a6afc4f51abd3fee31b8feb886611d2746c359010138e636785d506b21bfa4b6ce8f1c72118474649498092012c1a248f18c6e1992457c6cf06b6048c19f480384ba0e5485684679006204423347f98e163fea3b4c7690ff1219635186130e3b1c2c38e47ed8ae644ea2f6c6c912d9004e2f68639007616343f688650026251c47f88d504ba0e44437891f215a200c40888b921be2804451c5c50cbd004e00988650fda1c2c01d858d0c261a8c38e88a11162228c43788f1115e0e4c1c88910915f1c2c30986a30e3a228445887f9007200ec4498f83115e17147f548f18e161c7445088b10ff200ec2c6838d112622bc2b986cb214922be8b188db22722522451c8af0ff221943f685ed11e222fc1c5825d215a0e447e988ed0d9e436a432c0130fda17b401d858d080242a443788a30e1600ec2c68953141a239c49686130d462192854c6390e1623fc47888bf121a184c35186c921b223b4432d0af22711fb68b780130bda21943f6803b0b1a23fc30986a321521b2c3678907229e23b2854c013080217b443287ed04ce1c2c01d858d11fe1a8c309871d114222c445790db215201bc0388689059e23b41b083930dfe437c2e28906a1b70e3486f89070ae64292432c6c921b517b616d88650bda0e2c6dc486580260b6c0378071080217b41c5886506c245fa432c6390076163436790d921c22194506894707223f4a432c03910ca3e047e981fb0722230a87ec7e50faf222c3eb50e18d4e00ec2c6838d214a43f435380390c2621944498f8103f6236a432c03921c2239a2f6c40104ce17b41cd88650d2242a288cc3932231219603782db00e20d8401d858d21b62194506891f06920e4c7e34865a1b601bc16d807106c2099c009803b0b1a10048bc88650dfe1a2485448658c261c2c353871d1152222c43285690b6217142c1913f03f60e4c460517980de0b6c038836122f543f650690fd11a9429631c85c50b5609fc852513f8d4e184c449803911b645e489f517f806e00e48becf811d5e0b7c7e1517b807224b44739179869207ec7bf45ed84ce10042f65177806e00e48b8ccb11a660b7c6bf516f870645a601b80390d66416a8b1c91f0d4644fa3f6c0370072243435987eca29f0e4c449513f923e248c30988928e3f1c2c38f513b8b8a1b2c48a51198c2e224a87ec61711262802870c1fb1f0142962e286330cc13fee38e90a522313fae7fd857d1fd542be87e87f89bfb22b43b383b091271c2c870871c8f7312ac8b4459b898a1a7a009c0130d361a143dc85c5142e16c401d858d140e00dc01c840111c6166c49486c50e7a242c18383050df6267444983831299224e35486150ad21c4489c82bf0ff21ff4458889b10be224c2c0867f0946128465e473d83f61cf22cdc8e30c061a6c34280391bfa242c0fd8d330b360e2a756c2d90d3d21be3598dfc88cf22e486f40138076163450388e30f7216c401c84010026119c494873d121621bc89d894d071e3e0a43fc7d104e521be01d858d140e1ee42d888e30026119c49486150ad20e6c4a691390ff222c442f914f0b051fb61648383060d1cf630a85690d560ae41a485830dcb0b8c350c86511161f92233c0130c72) (ReplayFast.packedGroup 6 0x9741b5486190c2221295dd02d21814ae6166811106054ade367835721214ad60bb8495237d4ace28992b18d4a1c8a957cc5718894ab695692af14f2143c54052af8a1a144c54c40138baa004c04052ad94f62a442888aa2a55703ec07e86e38dde1b8c34f41218046007c0909210a553053437d86f30dce16ac19592a782624a9607e80fb0d3d4a8e1f1929590521e2a22cd2950ec11146074810a889b11642fa8450888f1134223860a8e1303543848484a5430b54135837ea53f101c1dd8109253b4a041e7529b8b32085294cc7b503b14a5e2cc821507d220a43e7508387ba188484152958f320462949c02d01a21d82948c5f70c121152947c2f9022911de41487a288e311c423b463b8c761d0a946d2690f7d4a2e7d984691cbd4a2603f807b09f14a1e9408108a50b1dec05252838bde17f422a5281903a1e5a93fcfbd03363a8293ec80707651d660468758a193183c864527b881a1dba93cd05f21de49de30792758d4e1c72939c2c7245542ce36d812f21664392938c6d90c7e08a42d543438d6e1cca19dc3430d220cea937c14101d212f408e526d92b214e44c3526b8c8a11d2934c7bd0429499e07481088fb71e443ed526583de082a931c621065f1ac42c74327865e0c9c34f52618b120f7292fc0eb02114926924925da49e028a92dc78710ad49663cd878f0211495e00480a4a4ab03a4084878d0f322202929c2010f8b085c3de87be8f2b1f143ca5251877a40942e083dca48f0214923524f975a1e0a926c107240e046a925c3bd09b9492604280b0a48f02c49218782a48b03b40b2811b0f3a1ea2921cbad014949060b287a50eed1ce681690650e7148fe40488070ff640b439c523d8d361a341a0523b8e2248e443b87ff116e1ce291cc6730cf648de8609235a07a0daa830c4992422134c0959060a467092c10550c9a1921c8a918c24d041148be15c922d86920b8a915c6cf067948a635285130e3d442601d91089fb73f6c2a78f38a44f1764860522593d21602911c0c9018e3c92910c08d0161393606a80cb1c993eae20a840f1f553a66017803300623a6290fc4151bd935666ed8d590b3237e290ec4a70211486e3e2876ca4331db442985bea42f124c2478beaa42b185c352871ca427148c2b052118932135a907c0ff0051409620d902483fb079c0fe520d8d4e2b828fdc2cf23f5482e24784b2a413041c903c78f0f3548163f182e4a4070ae48eb520184ce477a8ffc23b213947f636190b0a3171a948c551fb872e099c1c044e7a2da139a8fcc6af0df9479e36791e6a3ef0b3c1cb8378a3eb08a41a251f386920ae418e437984ce0de28f3c6b323cd47c631e86d707f216a28f7c1fb0d56160a8f6c6cd0df947ae1639086a3d31d94455888b8d4a1c7a36ac6d50c86222a8f3c3570e01479616383570601478e0fd82e2a3c30e0c16491bca3bf0e0c84951d5870647528eec6d70d3d476e353918a86f30e040ca8378a3b30ae435391d78ad61b1489851d585920dea8e9c775114147463b78784a39f0afc1b651cd8fd219fa8e5c5b10b1d47261648302a38f1e3c3b551c58c420f728e1c5df0e4543560bb90d4a38309741b751bf886e14228dec26706fd15962b28486a377184c3518722a0e310dc83851b38d9646ca8dcc5c10df946de30b871ca36717048d951b5a16a1c728d9c63f0b5146c60f78206a35f20ec45551ad877a0fea8d5c71d2353445c1b645218a4245828d3c5250e552086410881507a1469630f86b50e55468e20e841f0df9468631083db20a9467e133829ea307187c8c1519d8d5e43628cdc2550bad46661c1837ea32f407c8cac25106c1464e3b687cd0425464611a876ea31f0aec1b6518da14e1c8a8c5c6170e4546262918566a30f1d6c3c15185823a1e643b051838d6a41528c0c5250e5d4586311872aa28310cc237513f8c861b2439d51018c864402886c6230e59441632091008e63188c39850d98c46422e293872aa0e31464280506d8496083a822c6af0dfd40e612985d6a06b1254280502b8d9240a6320873a88e317f42385025877a0ffa053c02d014d280e3858a029a8f1c2c83849cb8e164112458c7172049229601c908a8bbb1774836489f8e1640e244ec0d52281226e361910c9133013481a48978e3240a244ac56b227d223e36d905c91171c5486c48898e32351a440c04122c121e612889ca90eb1c2c8154309829a0c22435c0e105690dbe388836e8b0315a42c04107805e041a0ffc03103fd0806018820083fb00c40fe43d580660f521e8c03307a10f3e01983ce87a700cc1e940a3805a028a052c02d01490476020811c8237010408d411f8082047a08cc0410231042e017810a815f00fc05740b1807e02c205ac03f016908560218214842f010c10b42138086084a10dc04304350436017810c87af00cc1eb421980860862084c02f02110f9602283e487cf01141f343e3808a0f8a1f4c04507d116762b5859c8fa722943e94861914a21823bac8b10ee91dce458877290bb22c4435475f91021d7a40cc88110311df6440877c8f0f22043c34831910220c2412c88110491d7644c875c9047226443a48179132205a3e5c8990f951e7644c879c8f2322643c848119132208a3f4c8110fd11f6640887d89077217441d487791164412431c88b111107a644d81e88fc7226c3f148379136))) (q (q (ReplayFast.packedGroup 6 0x4ea621084f8a4b7032c232854709fa02c492d8540a74f034405253a581a24e8e04380a4a72b04f49ca538f905e20b44088bad271e4e8620483e2a73f04dc8b5811aa69704d492c934aa73b0cac1238360a73703142329246a733021406280b08bdb1d242f65397883a0fea9cac0e926d14e4e25f83e2a723093c83e47418c821d029c7c00b014949ee022927aa71b07bc16c538b8812117c242432380ea01dc19182eb06c14e2636686cb07fd0bee08a82ed05f61a7a92fc63d0b55025609e925e8127024c04a860aa70f119405852618846498297ac24325e94e1623080b08ee300bc3b85383805e050420a8770a70300d406f8080a6ff19043a1537d8c8a11ba39cc39104ba1ce29bdc6c107260d2481790c0a6f3186466f446d88d611b4305537784fa0a24305537581d612b494f427981d60b7c083427184e2178413c45878b0e425a9b9c043081a16643b687cd042d4dc609b80ed22d60462834c07920d14dbe11781e704014db612a824d0b1d495609a9254a6d7187422b536983b2425408453678066104484e5365811a02ba9b1c3ab1b2d4d8625e8cdca6bf35941d78d7ea6bb025c865535b86ae4bca9acc049009648f29abc39107262c0a9aac16d21954d4e0638c96a6a3192468b534f903e0f929a6c135269703a408c53498ef607543b7533b8afa34ca99cd3391ba2103c6f64dd5a67637546a15347828a04f465e5345865608aa9a1c0cd2683021c05152338ae215dc919533f81ae032464b533d9b46155c6d4533b847608d46954d39806600c469c5339882e104c6e64cc383ce330a99bc0cd01aa31da65ac02f006632d299ac2f925e54cce6f685571bf14cc69978d1b0a96345a997c54f0a9a3792996c79f02354cae07587b8a65321dc3ff83709ae319246b84b9b88be12e45cd532782d20762979c5710aee4bca992d0650fbd343e2be8d0ea64704dc08d4cd5808a010466a4d8d9a06154c6c65321817211d26fad3210aae15546fa53219bd2154c6f2531f8ae215dc127820aa63b374c2558dfaa63715c42ba83dca63315c42b9919b207223ea98bc8530ed94c566fd8df10aae349a989c5b31c094c46346869b07420cfa987cd43197e0b7c6c7530d8ae215cc5fb8bfd0b662fea985c5710ae601ac03485d6a61306e419f53079b1e0ebc6b953039a5e15f46c152ff9a3e36341d78d70a3471a3434291a2a5f71ef43b052f3849a082a94ec6ab0afa0b8a8afc7351756457a4c8cd0319fa0b7c65348fb9a4e36441d78d76908715c42b9807d00f6175a40cc6b50e651bc632090208b4f0e3c89c88430769169629b852d16ed139e5ba85311701100e1b0830b09ce0472028c04100a2391a141c14f099604c2028c2830d66010c72c80510656398414180451ce6428472085a51cf240c435886ef1cd6425c2018e7c8b4b428472080431cb201441958e610506169c25585a51cd5169e0218e5911f60b7c72a86b1212d16961418045206239ca028c283008a39cc02890311cd501464c88e41008a39cc2d284cb1cf212dc14180431cb212ac02888fb1032169c2bc90971caa15f416f8e7d0de2398240cc54b1ced01462558007000a013c02882db253a042a1e7c819079d264614186b3214124061de83dc8b4f001c027805109ca0f4c40c88448b4b0a0c0218e59008a39cc83f8e7d0b4e39e4480807d00fe04c401180f10b4a08aa480c5a71cf2011473980431cb241fc73e890125fe04c2480c283008a39cc012802301e20ffc2d2ce41008a39cc0218e590b4a1a0435990310d624bcc7358e55095615f44c845a7808a39cc0218e5920fe39f4141814f026203c435990310de61ac47208e6b1cc2425c201ce5505be15f44804283808639640228e7319463284141814f099610742018131004a4a942d383fe8807012419c833306561bfc2d1917e85074bec72980431cb20114739828325ee010c72c80451ce6328c6508403004a008c07d822b260a01fc1ff44038296010c72c80451ce6328c6508131260a06ec0f88e67045609141238e5f07523982141c0431cb201147398ca319420cd419c83330656399c84d869f260a39841e2849f0752397c9818403087a0a0c23a5303808608a472c52fb808a39cc6518ca126064c1497d80451ce6010c97b8e58a60b133c268869ea607010c72c9303008a39cc19981f125ee08aa981c245048e4c0672f83af1cc14bf63d9878f020d4bee0218e59008a39cc97e907f25f64bfe0a68704a5fb0ce41958700a5f704c483f80230e0a4be6123822aa5ef168c2d386fca143052485052f583d6081a979c20b212e093c2d552f18b26093c82a52ef8c420f642c946ed81c2114a370c6e10dda1a7a976c049008e0742974c18121a64ba2975c4370a2e1412974c18111620e02869c69d21a522c6304826b04da22c2973c6c121814b9621b8500a5c7008c10548a38c66228a334c6cf067d199e33485ef0ccd226e2b5889aa5c346dc86390cea5bf0ae43638774a5bb0aa46bb52db90ba2282869c5090886434a96cc7630e39439e87381810c120e02842c57321094b5e1e48580a5ab447c45c90c0a5a70e4c86052d18b66189c86752cf825e1352966d0c10bce0daa965c2a904e5433e30890cea39b48bc15c91cca593093c10752c78c520e4491d52c58722097491b52c390860ec2960c2c70d3d4afe15483b0a57b) (ReplayFast.packedGroup 6 0x1d2c0fc48b19162434c1bf50438d72410a3f4c3810bfe18243a1868f0a111116222844b0c151f66042924887d710cc87b41f983f21d4462d83eb0fd2315455a87d921251fa63a88ab518b607e462a83eb0fb20e0c57c47d985521834354886103f631643ec91ef0b621fa49388b5490d317bc2fe844e8fd30d2423fd22f08fe0ec23ecc86118b207ec154860d10d2216c3ec87e9110e438491782590bce2d541cb9114a1ab10841ee41f987d607e4a2c90d518b54f262e090ed8d9616aa821c62120aa410c2c750d5956a0aa45188a2d21aa05bc86d8c3b21da12449e49093a1262be29e4c6ad2791424e1cd909283f30e0c0fc545580c620cc24253c996aa0d2415c83b110161f8c8eb922f18b24f160fb87e18d6217049e2447f8fc220220fcc57907d60e1c5178a2b145a28c462d8ab515f20aa4308816f03be1ab4a248b5506920ae41d8880d10160e6ca2588630fc64ba45eb922f05ca436c61d862b03f20414248864f0c9a475c23f841727910fae1c683eb28a951c60aa8114a8df01341fb802887d71d2c1f5546d8bfa1422a35d089052e0a7ca34c24b27a50fae1c38c5b07d60e0c55a8c55071a2be4a348b55059e218462c822924e21bdc91548618c1a16cc968886123dd51a662a81fb05521aa439e922f0b6216cc3f28c590fae1b2c31f85a904e2240405094678a46113242ec85d1105519612982b4a3eb1b648fa54638c7e08940fa92c90b55516e15a829a87d7516c1f55461892213faa2fc5351839517661a8c190a6a2f42a2dc38728b3149440c5457809644ba1f5c3eb071a5156133945382de0df2a28c61104e9513e226845500764342a26c70f092222429e9c0dd0569454e0b7944687d70e343a58a2d14624ba43a590db18765124248838d07062be40b781df0d5a512c5eb826707020b5c16a869d0d222d545188a2d0d621c640e681cb016e02f4014944d09de423c09293d307ee0fac62c80810ad6454c2e891cd03ee1642a26c535183d512e06081cca087080c82152f18b264bc4103544982de47eaa23c2cf07320e0287bc64521ed51161c992e6a1d3099c8745443a8860e441c78b22a8872dcc1c98afca127099c8495441817211c2a1fc1df036150f6360902d20ca43042f39112a877099411181f4a35721944509065205a1a8c30991ab06de19dc2f390c0a873184c3518582a86f10dc28254358a3250cea18817b0a06141424e8443005150c624d84410a014a869508208a6531c44994542f8c1a50ac3b4941ea85b18a4154937aa85707ec12e92caa22b18fc93882290b624452a14c71d114241941c886c12226179c8da540d9142179ca065427a04649c4a12c41f07f5435628c90d4a847125483854218fb222b28dad1b52181507e15d92bc8027174c00954118c1e50429c7c0d1271d4dce11a937285f7054c17d5369827a4da294bc40d252d4aa62b992a8a2f31c648bc517f809a45fa96ac6c125a94fbe20c93eea7bb183c9ee539f81da4e7a92dc08d24b54e562a493948b4b04dc0ec44e78b4a139a090c06f024148e62f19238914b090c45252e78c524b9a9fec14f27f94fe620593f8a7d704fc9f54279827e09e29dec0cb27794e160659384a70f032c9c3541d827a0422a0dc0c5248d4a6e11a929aa4a3108c92841e98ade07a23b9c56f0ee550660709404a803053ca0053f1849e4fc29efc38927bd07f611781fca51f054c947527386ae49ca44dc62f1135505e1258208a447032c9114e4d81ae393244ac6bd1129220609a8880a82b094443545218ea21482028c03f00a1240620d89008de30e9437846d188424c6a31dc6d10c7546b620d91ac880317cc200509988364262844c0392111504e32280c1053d4b561ca92d521594f9e16693e6a82346d49735407a80e2fc43088a7aa2071b24881540f83ba076c040540da0ca0daa2e6c5cd2341502e21b851d0a09502658e911b17dd501e53d861717e61d3c53d861517da185c5f985272349213e4278370a46f17642f09236a2570944895540584960ad2a01c24b040d50062668130a7ff22443f5831aa7fb0cac2638130a7f74f141ee53f98972117c1f153f7808204ec3b753f58d9616a2005c3e3001602c29f9c4ef09a94fc62c4820aa43b03ac0a0921ca7df09040a3876ea06f031404284650a9e4e1c81b8484a7db17fc3048478a7d70b7c08653e98d9a137204ec09d0136182a9f3c2cb00514f960138208a7c718dc219861d0c15440e3a491028e77190c39d53e185960b3487153df8a4e0d0a0bac17502e705cc86553dd855246dc863d0c70c9d14863578520853b031c3c280b2852b0a742ff8294a7b715ac313887aa7b331645aa8c5527af170493848198c3e20629eac8b30ff6473a8e2d1c508a94f4e8659031077a1a7c16a8028a7a31e042c253cf82ca1e943c6534b81d24d2a9e6c40f0776117c9c95267826a499a9c7d38b08be4e3a7a6c471204a3d3431e8474a7972eb49d153c9a62e16ea9e3c3fb24be0ffa9d5c08527554f16310858ea7430eec9d053c388be4e8229ec54709fa14f29e0c033081e42729dfc41d01014ef60469384a487490c3b553bb8dce1bcc07a53b9a64e02929dbd09d108a13a29dac82900c547468e89220a76742743db81d8a76311dc1f3538182b24e0297ed2fd03b14ebe21183dc8b0f1acc2c353ad810a02ba9d5c0c50149)) (q (ReplayFast.packedGroup 6 0x1a9430785110e4622a4975874b121e0e340ef87d711422124a4e815d2332523c5bf853528962d92a58c0a104e9448e20b9122a93b1244288860f28ea13fc5b285eb084e299429182a904ea02849249283089a1884a58519983f21a9430785110e46228442492eb121e0e343a581df293a0574a258b650a6a072c5bf812b2332484aa4ec51128ea0fac5b252eba5d6243aa30c6cf0d660d5c3814f9d9f4a3e7297dc57d07a14bae0b791fb071a05bc0ef81cb21d20b5c8cc8523237947de20b93b2a37b077c2b0519989ee13bc09851438a225182891c0d117620292829c2c923313ace3078a7512fe0aa418f90530769399620b876e921f1d2c4878e6528f22e22732c90f03f21a943a58e65299e5332732c90f03f21a943a592eb298938a626f9142921f07e4352860f298e1c8c45687670e96243c7148a6505520c7c1da89550d4a183c39188a7106e12449ec88a1109222a482984ff02ba3acc7328b64a0a7050c15488630fae17ac13a905325953ace0ae81d328f5399629a8b7f03be5252714c90f298e07e43a5854325f60b3c36786a50c1e1c8c24888a1109222a443184ff28ea179421891f723f643d41cb8187031a064489189491d6638a409e80cd014a1ddc3bf8c41106602c473291bd0c9a193c93cc417090946f615482ab295a239c4748a75014e3f1405d84051d19414e066823929393fae133837d87360df2487c1f90d4a183ca638723115a1d9c45488630e9649e448789551616148c1d883b506920d3c1a68a6529ae3fac327490fa4f212440fc86a50c1e531c39188ad0ece228442488a910c61f5c3a5854307620ed40a1890f0692295429194d903a61a943078723114e20dc24885430ac2137c27784b1165e103c29a8708921f1a943078723115a1d9c1d883b50286124445088491152218c3eb8543237a414c1c1890f157e148c1a694d729b3193c2f385e504ea52bc27f54d783a61a943078723114e20dc24893d91142212445488630fae150c06a8561293a137c27f92fd0965414e2919052a9a72ab42d98ab0a4f307e4352860f298e1c8c3a582a914ca124445088a70fc61a9438591bd14aa148c9179279057207dc0e991d715621f8455685690eea1b1ca5c8a8ea37b534c0b791bd05922902a6ac39b2895534e1c18a408eb3032c24287591055534634486910e05531e0fc874b0d4a1444a6394792999533e1cb90fea99b183c5c48267059e0e5c8ef871d153622a418f8863068e48ac11492f5186a189c96890cf185e532e2d89262a9930ec41da8417048203540a193b2a98f51e4a6352eb82ee4baaa63cb89298b2cec54d831f0692530e8498ae8a7bb445c8db509f8c1e1c7445687671142419445488630fae0974154831f28a2507c13993dd219e0ed411c814301a2427aa60c6c71a8d52fe1a482e4a13f0d4c20b909ea97b16c493854bb809601342d75475892251d2a4ec2a90bd617942189451219e193c05284171b254bee0ae91fa9f4b52747d24bb19762121295fc1eb068143be3218742863f46dc87792be863b0c7418f82c100864bec10a54b7816234d669a81d8a95f021c06693b8a95b0ea41d78f42a947482408c549781d6041a97ec0eb027a4bf284ad09503b14f66017803309694f16417881707a11fce1e884b083f31d4c3a58751295a07e4a5187110fe62be435682bb27b230eca118c1f091e52bc55a861104ba525c3ff87fd0fae51dca15827318b24f1462a549784ba0aec1b8815d28154f660fc874b29461d443f98af90d5a52b42918491296e2ad41c5861104ba4f643ff87d710c650ac139945118aa07dc0509496a7b3097430882bb0e2244e4a0f837116aa0e340ae81df2896523c0d88bd7183e0284315842b28a21f543e8947710f615a49ec54b989de1582a5bc74b0ea252bca5647f38e961d443f98c3b296b05c4a05485d9136217432647f38e9652b43a894af0a4607e4a518ab50c220974a5a87ff0fae218c139945103ee02843f986a918aa525e310832f249216c45eb91fd8c5619323f9c25d0c221244a5a87ff0fae09cc0fb9065100e44743fe86b305b6148ca4b8357058e47941828199031a1fcc1c6922b256e0844114812f2896316460f8bd70c4e47f23f9c30b04ba1f5ca28861104e6150c1d883b50472050c06687f2a92f097430887d704e607dc3888b55057e0e3c8eb83b118b20d1c36587e118aa15a4a528c1f09de1c0c2d89496a96b28c4516913916aa0d5c16383a124564adc85b82230252307c868853521ee2f5aa59c143082e1c22a58c90108dd52be1548ab4a8ef15aca3b54ad8ea2316aa1dc2d1287552ae21e85049d5b00940138eac8fcf20ec3f354a984d2099401454a7887a43daa52c711057e44e4363906aa3cb1acc8f254a38ea22e62a50c3a123e9527e08084b2a93b0eac79354978c2a1e043eb949704ea0f24050844ca93702aca4cc0b701c9525e30a8580a92b0e84a475493892a1a7aa48c62f10f5523e09781caa91b009c1ec92f0a9170b4c014548989fe17ac1b754878bd60dc2a42c3dd08994f7e31193dea90749c4558548181aa3ed2a3fd271172951f606a939ea8f70e84a25547982e24baa961d2c3283d3fae312862b16ca03047f554778d8644c2a3ac42b09fd51ce15483b4a043190c1d19020a8b320241d85249886611520fcc75303f1424e1cd920083f3) (q (ReplayFast.packedGroup 6 0x11c0e455498c8a55228e3c4190edd042e8e3810aa51b079c9468200aa93030414c554782d600a2aa2c3f909b9550e12e9542a9d30afc1ca94e8aa8718a496a55418dae18fc2d543f18dae0fc4269553f8a46158aa9ec15d289554ee0b680bd039954e60b5812b03950b062b782c10ee94156054816d03611ae631086b920aa0f642c78203208612649f3811102d604ac07f5537815210e422a55358c0e0a6aa98c62121a254c40145533829204c2a98c3d9089d54be91b91b4a577124495d51dd8ae64772a92c0192a4954b61b591170e454aee2889227a44e176c2f192bb0e4550463149410aa571f8c17155298c3a44d2a93c60f0e4554960338114a0b3188c82c51d38ad2474c8dd552387e60f1aa90c03b006a115a902d205114d477624a91dcaa3f097496a551d8922123c600551b82e252aaa71c25d242a445c1b5545384ce439e1c39452a06b10dc28d90349b8f371ca7150d38302434c87352278e16224489888b3114e489a89bd13721c1535e36c94d6aa330aec173551783f647bc35082e6aa2b24042275325857609740fd8371264a0b9a1a1c3890685544e06086452a2343dc304829aaa1f419442f550d8d6e0e24396550b84d20a7aa84c6390e2e18748df55078182073a972c51d25c95416111833caa071a74a4584410a11540645388370965489e9138722a3870f641e3459f8c5a167a425c84b0ec6470c8a154ff8d0a15c48448300a0bb1b6c24a905ca9170b44a4554fd82e2059aa7dc0c703b153e6369869ea9ef1ce43e854c58c6253723a3c74723490bbe177869e90fb1feca62887ca9eb14040ca8508a9e7137420e83c2a9e300e401b8306a9df061c0e750638742418aa76c4910cfd53ae31b86628cff1c3433f54e9a46e50a2a73c18123f542fe30890bea9471c443fd94a2a5774aec450509187424242a72c7fd29c919fe91c867f2262447ca72c8b5259948e62f49238a9c7513445950fb8c7243eaa70c53916b9537e7f18fd709563abaa6ec6172369536e211931aa9b3107c26a54cd8d0e1372a63c4d709aa125c1fe54b99eca3f3c1d78fbca92315ac2159490a96306846de54a982ee4752813c177204d1fa61cf81810fd1528ea628890a1d71b4c87551bf886e14748df910f09361274a54860aa93b10cc229547f81d204d4a515447874e4dfa9edc3a5216d4bae0e981aca36711f4a0d50f5858e044c1aa8302a19b00ec01c8592a13f16c48f8506f8da63ace321890f874e1d0a091c75302451fce2d8947f16150b3e0bb91e082fb229c8db41738d1a0b3c1cc944702fa25240b946778542198a091d47902451776385838f057e1b1c2ee906f0e391676300869e885f0afc35292ea86d30604a05412382461d2c61c83eb0a46077c5ea94b928bd0d961c190f483f30e8488a4123a8f2077c0fc86a50c1e243c38e88a120ca22a43eb88a70e96427c1b4838d024617ac1b2842f15d20aec1b8815d291e3024a638c3527ae30bca158a9a885f0d9409185eb121e0da41c681df03f21a94307871d1142419445487d706c61d2c38d842b085e0574a258523071629d40d882a9296110be1b882bb07d62b421b2c123121e0da41c6909f03be07e4352860f0e3a228483288a7106e22a488e874b058e0d5c85b859d085610bc0ae8365289646cca638bb2885f12442f583710cee0b0c162842e8b3b427c0fc874b06d20e349398123084e17ac352860f0e3a22a443187d715363acc29182a904ea4b440508c2f0c421152217d273042217943528511085610bc21893d904524f6c2cf859d219a011420685b10eae518440984df0fe54f6e1f58bd08247243c1b481f90d4a183c38e88a110921d2c091825d06ce450c54d4123921e0da41c6909f03be07e4352860f0e3a228483288490e961c2c9ed949d299a0574a47944b28ba072c0e692712046509c09180b70b92005483e54cd86e219f415d94d8a93b077c163835724e642dc7598511092213fc0ae822928965172759c22918690da62a181f90c1e243c352871d115222b43b38369114241942f5836f293a05741b5867d0e96427c0ef88a7106e2a6c288842b07424f64a258eb286d3427c0fc86a5121e1d2c1b494cca9b35364574436984ba179c12c81df0d4a183c38e88a1109222a443188a71536144424884ff02ba0da41d0948f222a2a3ca638ab0a9b3144427f54cd8c1e1c744509065298a077c454870b06d60dbc9ed88770576057431594cd28f62b42a66c1df23655276307871d115a1d9c45487d70552533418f51b38742512c939822917a1427e0ef81f90d4a183c487871d114222a43a5909f071e2cec8d9842b29b146ce1c78b3b09221444496838d20ca2124307870b09fe05741b383eb039607349ed94db163202f45a885690a6a18fc5a68b2f0fc246cc9e4812b03d651ba84fc1f90d4a183c487871d114241943a5949d0bd61794889892b125e427c52a549d921e07e43a586a50c1e1c7445488a120ca5314a6d890f03f21d2c12e81df0d4a183c38e88a120ca229c29194b92939536e307870b222621dc31594d987d62c62a6bc63d0b51533e9f3869ea98f1a9438594c6a99b09d41da8143295d531e2479476a86350c4a1354c58bd219ec1b554c18b625182a4ec6a50e16295454782bf2226123c36385e922614bae24794c0a3331d5c3bb490fa8f24bac3a58b8903f2) (ReplayFast.packedGroup 6 0x1bd40cc9318abdb2bdca8b83890d1a576c34287012bd71d54af4c12317f9579e2b885772b6d545eaed95170d0a576c34686ff17fa048caf2d0590ea9576eaed95e386ae2bdaaedc57118a60d1caed82a11566578615d86ab04ba07ec87090fd05c5577e6a0857d1b9d577630085f108a9576eaed83470ae2314c5148a250bf21a64301869b0aee15d41ab935b15ee1aac15d8ab304ba07ec69682e30fbe4194a0f8371071a0eb40ae8297053633f419580bd0332483aaedc3570ae2314c9798af71bc62acaaecc701084a40e29aec0f926b9575e34685710ae61a1412495d58e0210942eb55178b6215c46298577156656dc30a91e515ee1aac8b882bb0202545aae9c1232619359e6c08d67075e3432ae8c1230ea947e627791f8ab9f3d942a79016a0373d9480d8557202d57362868f74a40b2b645fd8a8317fa21845fb504fa40a1c8a4a2c2f706c12506a45904e927b174c2ea80808c8319044a284ef008e01342388935127a573429a8940ab9b1904a3c8944ab8f39dc2349008a7d3013402493e88c83013402486411282571c9f4c49527d1571e2a195ca8c830134023852d0a56255c49a86412b8d572e035806709f1572631b804d008e571e2198472a2c31abc8b055c5883a11baae1c5c527e94e4601c9390ab23107414184cb004a0feaa55d4ab0a6214dc61254ab981a14b460251338d820e4c899546d8a3252aa96dc049009a13725b7c97512e600a24f6c2b9244d26de24a86cd0a111a3e5b7868f136e0e6cae149b796de060496d92ed25d251b44db904112e614cc4f6546d83024bb4974853113db43fc4f652db87362dba8c3d18701612dbe3478b9716de2e34298853316f6412c5b04b6f8a321a3c5cb951b16c214eca118b7a8d1f0e9c347473f82e240ca347c68f0d925642317d2db0c5d1a3e3f487350d1e125439f937f16f62dbc5b0852f02462e323f4c1810fd21a4434e946cab872e5c5148a2525d152de04294b6ab830eb47e953bf809a4efaa90c6090bee5482adfc391283d4ffe15c86ad06924ffaa4ac15d2929514e1cd9452a4d710cc93555039132477481984432a05533e338871c8c5f1b0c317459d8d661c5c3008443299d0c1e0cd83068a131c5c2ce85089a8f123c35f867e909b10fc05f84788cf704bca5046798ad2184c42688648ce719e433686730cf6351aadec8a90f0247baa14c6a3285148d612e83910ff31fe4ade8671246956f6860866b0ff156ee1ca92e6ab73183c38e52cd85764b32a86c61b2a1956de1278208ab6b0b541358380a16309bc632462f8c5e42c28e5c72723961932a49c7e3245d19d638b94928cdf19f433a866f2a5f0e44a06d2372a5e503438e55b38d6600e401b8304a0a705bc829505b8d664ae4088923120b5456e5d5915aab6314a42978b0e9987010c661546da8da1d0aad7c41f07f956b61e495a9ab52113aad5c61d086e145c22755a98352114aad3c609089d56967d6857d1eed568e31e83f92a8a06fc23c4899a0ba42ac20e8898ab4314448dd559f872246d2acec53316b553161c994c4aa2b187421980c12a2a419aacdc277019e09caaccc3f308dd482e270920aab2f0e4c86f8b5e88d71824235829eab2b123caca520981d204d4904559589c212c2835c70d057e41ac85651ab872246aaac9c2bf23ad5646ac88742a9d31b04a74559182e251b2959c60f2565212e288884a8b3f0114021859eab1f187487d558d8722430485a9228ab1318d44da5317a62e16f27c5cfbd20da3e2a877c41d07fd2e563668702936b18644da4b8b81c60ad25bcc6a3236d2db63a2913e96bf2db45c58b83172a2d7c2988b7897070e9c36490ee96db2e0c5b68b83227e2e525c1cb5f16f251e429b8b8296bf2d7c8378b950a722e0ca88c49525c94b3e28791ba91230ae43568890813704bc36d864501820e8483181cf2a225624111821f2b16484496784d701360fb434e829b10f20cfaac5c159010210742385589874242cc872941307e609a4a455511818219140719510ab0f07dc85d55858d824b4aac1c3ed08e12d7e1f58b5e96db048c5b655818d921d0a661c22f198555fe021909caafb1abc395557b83b228249a65579884200ec02380dd225555de37984c70d3d409e7dd8ea109563eb27e3c3ad1f8d042e0a080eb0215225e44b851f204d1d7e3af87ab02c50df6133816f06f9448630e90e90d36448487d50c98c564322a95d1db03f654ac4535575a9222282ab9d43913d246eaab8c1bd053155be30e8664aadb03a43b853dda7ba44e2ab5c4930bb955a685d92f50b55557e3fd87632226178438e528d845e4a32a7fc69b29fd52463879490a1f71c6487d52fb88264beaa46c621291904860338120a3bb1c5c8ee459f8d7a167a369c6d30e7d527630e949c82e7180c0b951ef8c2a47ba9fec0fd27f9225e28f838702ee0dfc344955f112d559e83e80812acb011c238445980861162201c13b08051b9630a91ef03f61b922edc5db24e9130e02280410985558e30f90ccaac31da41b5555f8bea1ccaaaec62b08fa192a926c1352499556e0b881c8a49b03a492651a9a3521c7aaa2c6d72a8955665f3852d17e1555e625852d186d53968a594e4aaab27a439155538c6e11caaa8c47d0c9d4b5e331844f0b624b5aaa7c04300820c82397c7c110e51ade35b872eaa9b11f47ef554b8092))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c1d883b9071a0af45528379a67a37d4174c37907150af645387e311521e040fd8d3f1a7a161417182e90aae0af43dc4e018ae2310c5798aad0d4e46dc456876707724cf40b9838a9a9305d41bf4ca18bf217c432f43038b6202ec2fc85f10cbe02ec3428571145a28c434686010c061a6c3a98ca115f20d5c1818e01234e0c148d990cb247a35240b6908903520cf41a081c5013d48f63008603261206740c3809ea3672be41ab869b0d0a0c142b881292be1469e0cc81a71a9138065188a2d0d0a328457c830306ae1a6caea8305067e03c40d18e00867f1a3434d833f04fe48f2700c68519422be45188a2d06060d5c34d95d5060a06346b4d5db22c5343e6878cfc86070d5c342869b0ae215dc18094170d361a1418195d726124ae40cb818322c532862d88ca11ad20b6c919857118ff31fc6994d698176357e2fc85f10cc535266278a2d146205ec97f8c3b0a1a2ffa650c2db071628b40b94c7f98aa07ec55a485d8a16143c617817b8aee15d40bd4359aaaa16020bfc6270c562f4205dc5710ae605fc42e80bb23361bec37b8357084637ec6e985710ae6481425285231c01087e2f88685234d02ee0bf835710ba1a3434280bb043e1bf409185710ae6481210fc6f9043e381205dc3590d1a17e4300869b0d2615c42b98685141a28446288bf7024644ec27a84ef1abe45fc6098de107c22f3405d8472917b0aec171485d82fe0d5c97985710ae622f40bf885d0dee1be43aa92f30bf2180c2bb85751a9201b40328c7f1ad203741d0829f0656071c0b6954698ff0194036807910f231fc6504d69a5e635a46504d4982fe0d6415a8d489ad346cc98882a91a02155c6b64cad995a12ac6b451b39ae6348c1d683a11b893526979885d02fe1be437b8d49194337e46508d6e9ae317c4342819d033e1cca6b2c95311ce243415495e09a9305fc42e86f70eaa4bcc63fcc7f1bda35b4650c2a9262131fe2a885271ae237fa42ec17f10ba1bec63f8dfb0a9637c263fc17f0ae615c41ab92f3117b310c6248af110c22a9242ed2f30ae215cc42e8c432626312242ec17f25e638141ac9311055235dca0a82b501ba31fc65091b31be1087e9ad8d450afa1b446e9417f8d1a1a6c342821f02fe4c622aecd451aee09bc63f417f843e534c42e85730ae2210c97986f5260e35942a1855d117a35bc6b08d011ada051c09180d5082a13ac422817f0bae08b412782491a5a3524018957e82ff1d442d885f90c02107c237817e917b15742a1830b0ae215dc98f95af01a6048c15583af2b6e22f2ad7c5431a2e340c68d8415047a051c1a987f7108e048c275531f8aba150c16d931f02460ab415588bd075e26440d38d08917b34bc6c58d031b0e00c40a2841509d6211484e8045008622f46c28d4b049241f26b2c755260e1ca46b255178d1a1a6434d86930d0a06ec0db917a9acb21746b28d7f07520e846cb5307a60e087aa69c5710ae601e403b85d6a60f15c42ba93af2193180481cc5f1089d2f2e31392e09137048c5ff486d8ae615d4ad7485d8ae615c410f8253207201e415a417f8d3215c42b9850b02fe21b46288c55179a2f2c609860f10b921b64368c5917a21a8c864486d8c1a189c3268887110a21b43b191bb17ae226c60f421f8d1a1a1410f86fea21f0aa4541421fa5e6545caf593590d1a15c42bb85750d0a1c0c3a8821f261a1b4498882a9260e074ca698d2d1ad24d7c2be8729141a310c97f850d185e05ee0bd910ea9a71a3434d83a1216e0cf4834824505694c1e34686850e061b44300869b0be24c1c1d0833d048a1bb415a5307a5e6087c98882a9260d4c462b8857329a54c1e2fc86032622340210fd5f9260e348c10f85f90c060e8414d55fb84de029a10fc68d0d36038c15a83a1043e0cf2983cd8f2a2e350c11c830b0d1a1a6c0a193070756371413f83411ab6079c10987bd0fde0d4c16d90a1261d57e6aed95f726131a3434d81bd261157de9838d22abeb19246bb55eb8d1a17e430086990d361a4c2b986850dfe1c0caf5875509ea15648bf850108de048caf9cbdf174e14d45f555178ae215dca8b820cabd71a3434295e38dfe1c0c2778754aa2f15c42bb94172a2d576e346869b050a0a0419e55178ae215dc104869b2a2e1a34121833d068206ecaebd35f1a11545e97985710ae6545caea8e051aee0aa4a6955d58ae215dca0b55618bf2180c988c3a1262206e414d55178712545a9a8cd2326a23402a8bc68d0d0a1c0c30085f10eaa156427a931b089d4bcea8b8b9725e62bdcab095d72baa180c34d85f10d0a57ac1c2837f2392063c39955d58d1a15c42b986852bde093caea55d7aac24bcc57b9517172e1a6c342838306015586af192f385b6558497995d72bb557b60fd8ab2abb715c46298ab303f63512aebc2db2ac24bcc2b88c532a2e2e5c55981fb1a660e1caf55561aa2e2e5cab095eb05b615c46298577156608340fd83871a655586a8b8b970d1a1a6caf795d7072e0cf2a8bc68d0d361a14aed95172bde4c66aeb8701067a0d0421281bb2631545ea8b95db2bd60b6c2b88c530c021a642bb8ab3041a07ec6978d330e523504ab08cfd030e141c67284fd1871558612e82bb075e0eacab090e0aa2f576c57b95172bda57bc1c495eaabe3422491e55ef8d1a1a1437f55ed95ee545caed869b0d0a579c18295ed084a) (ReplayFast.packedGroup 6 0x75c70286f903ae374405d869b0ae237e4085855d108601ac039807d06c2159c4a282f5197e350c2558bf716462ffc2bf8a8327ba2dcc4d4c17521d1042e0eb8db503ae091c6ad804304a235cc1268d43045a37446fc8411006615c44d48cbf09562fdc54181fb054e09bc0858c7d032233da4d4c2471ab6010c1288d73049a350c116841105ee42840cc81a319ba348c63e813b01a657ea421c1d70176210c0a989451b69210e0eb85770ae208246a18df91ba2087c65f84ab17ee26a44d28a8303f62b641af80810566357a2aec1d71c0a1d3c10fc5770ae248c4342821f0aba210cae995e4908715742b3c1d71b69157610f81d70aba1ca40ca81a70eaa1be42a195d31ba237e467b932b197d157610f855d03ae159c3aa86f92ba615c42b98d431ba237e46ff84a517ee2fec5ff857f0c4e4b845414567843e075c2b885730712481437c85671ba237e42528dfe8acf087c1c486f90ae215cc902855d0c0217c498882a908ae50540d18cac8abb087c0eb85710aba1d542b38d431a9621b22b3c55d189a15c46298a29144a4c342b395df0a1a05ec61c4567843e15743aa86850e5241622aed5e9043f087c2b980bb0aee094411581d70c0215c42ba8e051ba635146ae857d18a216646f091a321ee0ff210fc1d70ae238146e98d451aee15f462982a91559075e05d82550df61bdc10f855d2616210ca69910906c2075c17c8c7f0d361a140d290770acd075e0eb82550176157442185710aee1a6c104907a996b36a46cd84ab1961075e12a855d10864c2ca69910903ae505463f41d78aba4c2ca6982551086442405d836105ee0bd416d86f70ae215cc8cd84050df615dc1158d4503ae37c46bb8cb501ae37ec6ae8cc102820aa46614cad995a35ba0ebc55d2616534c12a884322121bec37b81d717f921b662995ed15ed1cf6301869b1a91157637b86fb0aba1a342fc86010d3215cc0248047009a287c23984d9130244444e0455d90da15c405d86f70aba1bec2ba93af03ae16c44d28a8317ee2c8c49e873d06be2b62436c86d0ba60954159908c90db1bdc284c5f92add087e37b80bb0b6215c410f89f913fa310c5a285090aba24f41af8af10e7a2a922aec5f90be20acc3324509843e534c12a8c4d0dee2a9415a92dc843f1bdc37d8573017615dc12a822b043e17e4301829f0d1a1a6434d8685282621b498a81b50a12134c8ad421f8dee1bec34686010d321a6c342931521ee087c0db850922b5087e37b86fb262a1a3434c81bb09ad05ce8f7950f283d02ee0b980bb0d0a1d3c346855d043e4d6419f86ff0e02053c69c82b3127934e630085f12269087e10f80bb02e61d3c650421f8aba34e41ab834705421a140b985f101761d3c396872b0ae21bec10f81a1070e4c545c88c432bc22bc269cc0bb0d0a05cc3a78e390d1a239c4758ca10ba61bec8b99315043e2a922aec5770ae205cc05d86850e9e38e410485f10e561cb42fc86610ba64c6c69c81a7034223ec37d855d03ae2a0a6a5c3891b6934e62f886850e5a06a43954d378bf217c433186f70cc931fe30085f108a50e5e142834483af4c74660417383ae05cc1cb8357071636d437b8db8872f1a3434d8397129234e21cccc651a0209bc67e430391d6239c0ba4173860631fc69b95d70d361a146c2830502e606448fd838a82e70c0c34d868518fe34dc6c283052bae0e2c0b98a0f1a9634041d583991acd05ce47381729b0b575c30085f1034e35a60d184549a970ebc8588cfc9a6f075c05d8d4b1a6d354632e8d909a970c0c9ac869b0d0a352c1c595b3060a063408881a31ad1352e9ac8d39817618048fd952902e931fe1818c7f1a71350634d8685071606641824d39817655840eb8d379b6a19746dc4c7f8c061a6c3428c7f0332061c1828d2b87020e2a63fc69b0d0a066418283970715283e6b08d2f04de31b2505c57118fe15c481f88a11a6641940fd941f17250c0e05d85f90be2579caea8662857b352c2cc8d8483af075c05d868d0d0a16c415e87030bf217c4331833f029e0c0c3dc95d50da217e42f885b10176198c9ac86470c02282c12282b3226a0202505d3030b624ce419f830b0d1a1a6c19e81bb14151ee62b9857509960ffa181c68d0b620af434287030bf217c405d8663067e075c323830b00fe1014210841d0f720c0c13f81bb2baa4c0c505c2411a72343c0a1885d0086282c69e8d3b01aa166498b4a0b8afa079c6e68dcb01aa4dca42ecd2b0afa3542181c5710aee082418193028f7318042f8850b089d0c0e3dc857d1b9e36fc1818d9a8f7334cc69b8d41060706841d58d0e83af02ec34686850b620af437f87530e064d6418185f90c021a6c2b885f10ae63144621885d03ae13c420e8c130cc60e8419e82112bb62ab483388750c5e2f320ebc303057a4d642b880bb0d1a1a142d886ff0ea6310c42e8a0f14161c0c32385f90d3617c433182a1067e053c5568875115a1d9c0eb84170f720cf41c683b5076203540ea824124311ee62b882450f71075e2d88d871bd2090436893391b46068468b81d703aa486242ec571141a2172700c38b02ea0e023dcc2b3224d0af62d885f1017617e433186010be244d415e43799bfa219215ec35726b602ec2d8830319421d4c37c82a1068e3804432869b115a1d9c15e8af107620ee41c68378857b22b43b386a30c26)) (q (ReplayFast.packedGroup 6 0x16cc5a987530e9e2d145aa8cb51aa202ec087892d12621cf405d810f16aa15c45a686130d461c8c45687670d1a042c342857316a21c0c2d98b530b6a19dc368935f1352575452a8a0b0581354605d892d1262354265ac68d02161a1465a46778bf217c433b83b4998702ec087892d0ae22d346aa8b5514aa36d46618d431ab707ec6acc389157d330e2b885772baa330c1064d558176043c6a5c571169a184c3518db510ca22a43c094390b0207dc6a580bb0ae22d34085869b0d0a4c3c5018abe9a970f246a54d518a16143c0bd8b3a82eb378c55f410f821e05d4085868d0ae215d434286ff275e087a668c68d0ae215cc34295d90dfd26a62b98577048a08aa0ebc9a9009617e4301839b225e26a2087c10f03ae33442bd8d5499a31d4c0ba810f03ae042c34686850eaa197465ac7030da2087a507c6a327b9043e0eb8175021602ec2fc86990c061a6c2bb857522ae283c6a78cb519a235446ac8299016e070c0de80bd038a23ecafb802901fe356c09187550dea24f4998810f15e1356e0888ad89ab302ec085857320ea0dfc6a095f69aab042caf54d51941e180c2fc91570d36042c6a789a8996b17e40eb85f10b62352465a86630ea926a634d89a89a9f56cc4864d4b8c0217c40d381a308ad330e30185f922ae1a6434d85730aee15d483a82fd05320a5c05e81c50386483a650c0bd2195283e0eb810b0ae215dc16d8a0f18aa08341838ab4941f3284507810b0692363a650c68d141e042c3428cc30e060ae41a48d811942219445387e3253a1b446c14ca18ae232826a4c10b2bdd283e05d85b119a20e6c5074d39ab7a2192697c0370aee15d404b80f3005133462fc8603052e0dfc6e24cc386c6283a65ac7532ba5283e16d81d7071605d2439c25d2a59075e0ba838902ea042c0eb8d8110e6283c65a874f0be21a1439581a111f532d62b88aad0ae62ac40858577041a34bc05d85f90c0621b42d98d8f06fe0a646c8810b0e521bd43a88d8b154a06f46c64a0f8ae22ab42b98ab1021615dc1068d2f141e21b42d9857b1b1d283e0858d5102161a343a7904490e715c40858577041a075c4398d8102ea0c1c6618a0f19a20a8465a4cd18bf217c4330c74f0cc1283e2b88a11141a15dc106810b017617e434c86030d3615d41bf8cd1141e0a6404881a3032200a40e280fe99a3042c6a84cc38ae2042c2bb820d1a5e21b40858d81055215c465ad2c319430e6c5c9487383ae042c439874f1b2121ce2b8810b15e629042b98af515ee16cc1548d8f1ac215eea69946483af05d42b9852703ae0d2457a41d78be21a14395857106920e1c0eb437f8ae615dc124822a82eb21cc6cb857b02ea328434285f10e5a042c2fc86030d3615c40eb830129fe5754ab895d683af2b1c5208af322721d3c3ff8af710c64b420bac10b1afe075c0ba834906fd15ee0858d7f03ae15ec65a91770e7932d608581751afe075c1bfc90d0e7905d634d860306fe35fc0eb95b302e915ee650857b19a2042c2b881c10376071467595d71a12323c046827f018e353c05787850f8632d45798af9158e48cc3518d3327ba07f265ac69b195b15c42bb8685282e0c022bdcca1021635fc05d869b0ae215cc2bb86850626353c115907504920c046998db514822bcc57c8ac70af64f72650c10b069235fa0ebc0490096075a62fc6270c992276291875490e715cc08580bb0d3615c42bb86851afe365c1a48af5060241d46a7831319a206eca0b95d6860f0d240fd8d2e83af33441898d4e8217075c08583070d1a1a1436886fc860f0c1c0eb810b0d1a1a642b886d112021d4cae98df91bbe37b443984d30972117c5d948738bf2180423744a980fa01fc1b04307860e02ec254807d00fe4f7c1b0430783ae02ec17a8573060e316408584a908361b446ac8c4f0d1a1a645ff84e109a6307a397c9451bad15fe3978d1289534c6c085430782161b440eb913b021615c4480830686f30de420c84171bc90de690f8df8860f1d54183857f05420944085834701760de4254836086f315cc2b88c5101762d443018379071a0e3c8ef8b5e8aff075c6af43078eaa02ec17a81d71ab215fc18389450816011432380bb05ea075c2ae8dd5021617e4300869b0be21a143318251263601f41b0845510e641dc3974873828a155c06a89f722890c1e2fc85f103ae1d54085866304a202ec17a8647128a4c6c03e83610a3a142c20580450aba37541e4869b0ae21a14439872f03420c1a439c557113a03544fb8872928b37b42cc8d548e5f33fc2cc8d228aff1d54323857f021600ec6eb872f0a3a042c6eb8571007615fc397844918ea0344285855d1a7600c405d82f51aa6010c0eb8ddf083237541e4854b17ea21ce3528c431852122c8dd8491105e229c3b78837028212d2397cddd0aa205ec2dfd16717e915fe085856780d64c6a254c07d263512862bb857104110bd62b9857725f1042e085821f8c0217c4ad4410b83ae1a3434282f50dfa042c2bf9335043e159a160cd9b1a66353c209857d26de1cbc2df421f843e1d3c17a810b0c8e02ec2b885731b36104c62f8d331b5208ec2be84a1095212946288b4d18aa16fc38f86c510e6229c45087c123ae0b0415c8200908718042f881a5089d15fe17a810b0aba32d42b3c57117ee4cec6cd455d8ae215dc91842f58df2087c0eb8ca08217) (ReplayFast.packedGroup 6 0x15dc2ba809726ba00a466280e708b3116418a82851a19237e68b888918ca03446538d23082e157467e823b0062011c01d85f90be24d44331839911be25149ae8cc5026a029a4a2c8df18ca329c67093410ef625143b74889994e22244a2c1411a9d222602385750aee00ec048802901ce329c68b8d230aba33f434d85711aaa035c680828119fe079c5db935d11122644083878d0f7a4a6c4a2499185b6264468494150e9e0e2a5dbc6990d362edc07f4d559a46157467e823b0062345c20b8d55213a211422486d11a3e329c20b8d1b0aa2129c2754d558ae201144a24d4f8da2346a6a1c68d0d0a137c381455d8aba3552652c5770aea011c0488ca4974319dc3688ba0994b00a434c869b037206d407f4ca1808e1a6434d88f7037203fa5d0c67729b644ea1efc3df0cee15cc22d909919412b3e6f684611bbd25c6189934a8e5f116c299915e87bf19dc2b883df0e5e25164808d1291ef05ac9aa472f8cee15c42ba93af1a1e1cbc0ce8d9e8e5f343c6ef872f082e032c6a1472f8ae224046eb45078efa4eaa1efc6770a0e345c1ef8473832e066caee43dfa9b637b420683df0bf202b43018cb90e5e11cc0ab88f701c60a7c01d908113521084185832b1bca335c937934b0f362eb46ac48f7815a17e4301829a88e7370430083df0bf202b42398d8711ee0ea46b648f79b0e32e401d868d0d3615cc34295d51a7a0c1416f8acf11ee2514122870308422792397ccb90c0217e405684730d3615cc3428d4f04fe1cbc4b88d872baa34f418282df159d25c62b98971197200ec43c84211bca2e842538ca52a2d353e0178ded007e02b46b6933f047e1b446f281410ede1dec6ac8d4f0376335a6acc4a71bd211249d58c769aab1b446a8c68d0d0a1c0a6a7c1352ad91e263e687889a9713f425f92449a930cac17a45078cee141c6a48d1f019611249238c649a93141c33b8409019632946a1d5dd031206840cd86d10ae215d498d93af00fe350ca0d8c629a8700bc01f85710aee08246758c711b5236d4699808d014a050411d8d92994b067c0ce8dae8a0f1024065803f0cee17c428585071a8657740c28197194a54dc98d803b0ae215dc2ba806b00fe108c2108029041233dc67a80e719ca0504253823b0ee1350e6708bb70a1657725dbc1911a11141e285860107be17e405684730d3205742838d43176e143c2898b9c976f350c2a8850b0d3218040ae850707be17e405684730ae215dc6a48bb7177a4f7c5358acb041a07ec3688d3e9a93350c2a8850b0c020f7c2fc80ad08e617c42868455174a02342b885f10aee1a149ef872b0e6635c410681a31a3633f465393850f0a1e449f586f91a05350e20480cb090a20ac62093bc9a83184c35188929a5f3814afa8df09a1f15c44804cc3a0a222025cdc4a7173532d68ac915e86b31a8c3098358994311942348dd68f7310743dc4a0b82361e8c495c84709d123ee99393aa901f012402684d88b4b15242d247ef808e34ba39ec0c726c9028e1378087019e028a33bc21f1b350c0e07583028b6b12dc440457b818a4eb2284c0d503b10dfe02182350ed50c1e3de87ef06a50c0e09e8106858308cc189821282eb1aac3538aaa821f203c86f410ba6c635fa05dc175021e0e3405d85f90c0615cc085907506fd042e085869b0d0a0c14ad9810f071a02ec2fc86030606012c4d482c105350c0e085869b0d0a0c14ad9810f071a17e4301829f008e0b060888ca082eb0b04085869b02ea353c0eb8ac682eb15dc2b8820d05821424301869b021e0e341c08175021615ec18383028af715c450681d68a1305d4085857117260c1c532437fabaa0a5a160c10f071e05d215ec68d0d0a1bfc3808155127905d628480bb06fe043c1c685f90c060b044d4829f0ae62d4449689310ae22d34085868d0d0a2954aea87030af605d42da83ab057a4c0ca09909882eb02ec2b88b4d02161a6c34281748b6b5754301869b0d0a16d41828e008b6b575434d8d2f0da222246a08d0e8af714241bf80bb1a962d52284c0bb06fe0b04284865d0eaa048c591450981760dfc087838d0bf2180c16089a9053e24c42b88b4d02161a6c3428a552baa36446a28db9075607ec6938abf1a820c14697838086ff0b04085837f0af636442f886850e561cb408783ab0342349a1bfc37f0582575405d8a550ae22d346a181fb1ab236d21bfc0bb0ae62d442b88b4d02161a3434285b10b662d4c3a786fe858317e42f882c1017615cc5a88571169a042c087837f0b66198c5a9437f9b1e0ea46b942c1821e0e3405d85f90c060dfc14b410f821617c434282c10b6a23ec6dc810f03421caa087c0bb0ae2043c5a68b550b6a0b046a485b10d4615cc5a8850916a62f2c52a45b5821e02ec2da8b5505821a142f8908a8b6b0b04085868d0d0a1bfc16085b1017615c40878b4d0d46184caea89a9054224ac497810b1b2235146ae88651be208e40f388a9115a1e043b38581076a103c0a180d523250b0605d8571021e2d3433b8b55058216c42da886511521e04a1c81f702161a6c3428a550af647bc55f83050332361233bc5b501760b040878571169a15dc52a95b70af619dc6ad8d2c8cef043c05d8a5505521d3c5a9457b8cba15ea2dac2c10176043c2b88b4d02161a6c2bb868514aa56dc0bac30102e90b0605d8573021e2d442b88b4d1986))) (q (q (ReplayFast.packedGroup 6 0x52d44b148dfa24e14ec4b5485da0422172444d13723dd21761f5872f296a26aa3f7c9bf006a00eca4e872f12ba26ac29995ab135d1dc62b387430101164e35886210b251d0e31087428e5f1cbc29b853512f91cbe39789be8e871ac4866472f8a722572349c6db0d660b1c33a46778d6a558a233c467283d180e0628cc32759159e8108047009a159c301898120ce0e842bf4603809a40842b3804b008e01241d081cf2166270429781df13f915fe02580470c1217f414f4567808e01242b3857f0742073c976860312be14dc0b889648c0714cc29d81df136115fe026804b00921b6c26e869d07420d122b3c04d0096011c32293ed07420a7a2aed3ab08c22ec22a8c07f00fa0f442bc92e3022914060bc82d721d1122e3ca827888b3180403583c920710f8e03583c90afa2174981831319910e5e03583c918fd0e063cc811a86f34ec444042f58976046a0fec05b00b2214c2dd417b8f9a4a6a05dc3bb07c5028e204909c80f3103484e406b8cee1b4433b94db0cee02ec224806b02f601e403580a304763544116823f05ea01646a481fc85eb15c42bb82091a5907f617a830b05024d6c6558c69199232249d69051269905ee11685710aee08246ea40a380f201ac1168d51014615c42bb9333197e082402e80590146375417a830b065655ec66e407980d6354433b80bb014615c499a89011baa063c17a832b00f205ec99981fc82f74cd46ea82f506560164116823b02f60e5c6648ce50aae4e7a03ccdf9047634fa035c67701760de4051806b1bca37e406a838108b2112498d8c7b031e01e403f8cf527461dfc419848b0c8e192415a8d6e88b301ac22c8ddb0702028c6f280d51bf24d1c65e802f24f615fa1c0c6770ae224046a883470a020e040358c7b0146379406a83790ace154467a93492745154605d80a3032a4cf2035c06b265e028a239d3cb0ed501ae33b80bb0146157405d867706f235442a8845900d6159c0518145068e1a4c39783810c061dac0318bad10664e8c2398cb7031e33ba239c743263611cc0c7807900fe122c3238649056a339a3a1c45f1971180e2b380a3028a0d1c1c080631066180a397c4490ced1a4e1bc8d5108b2159c0518145005e1dbc2bfc7b50afd180e63b8c7509161184323864918c231ac06e8251056915fe0ec80a280d7159c0518145068e19dc01d931b00d6112499b83810ed6018c5d68833090a375c63b93a319e202949d59073192e12f49ae8cd6870300bc018802d0702318a2b3c1111a9233522aec449266d154633b85711202028c6f680d5266605141bc8ddf008a140463e802d2765140633b8449017512a607587708943191c15a44739972063c67844599a1e19da1ccc25522110e5e2b98577266a375469d822b097a0cac664438198d24cd4636417b848208ec6c393351a7902ee33b85710aea4ebc05186771bea0de42a884a101760e641cb8381193632242808145006208ec0318833192e154498d80790836122c2428647056a05ea1c0c0a30cee00ec2f885770aea0e040a29347026e336c07880492a6e00a21c0c397014619dc2a884a101760e641bc8df5007611641c08dd50476012c47b8ce4870319dc2a884a1070200fc0518df527650e06018838108e6062c6724397814602ec1cc86771bea327c6fc814503b21ec4620931b0166106c567417b8c92322c2308d6a817719dc01d80470176432c04895dc822301140218d52817719dc01d804702f64c6c2ae856702d602ec0518df51aa244ec2a885710afe34dc088812b2a2a457a088c2810d1a1a6434d80ff02220e5c254457f80f21a6434d85f10d0a1d5439993df056a12a42bf86032bba064407f46038c0217c46b4457f8bf2180c184832b052d159e34685f9121d157605181d30ac1154603f931a8a0301146878c9488e700c40168c6888b3028c1efcd3526c90e6606a9352870300bc0188caa83fb33dc6f68cdd28fa37e49b08dde814719dc05181fd07020e640cb95dc873300ec65295dc8703028c33b81fd0336011c01d85770aea328405e802883fb028c5d083df0cee07f40d08c8e83fb32742398c830d1a1a640fe855f192e343c64d847109a62e6c64a41fd88e607f42b889010ace327401d868d0bf2180434c86030d361a4c34288f7190a323c0ce951722f6458c6498381025604a43a1847909fa02ec273915f0e5e0e54ad88ba883fb180434c850081472e841ef86770ae215d464393af1a46157467e823b0062011c01d85730aee345c20b88890da2346c22c8d0126a2350c06b80a30f864fdc66280f1219602441cc81fd048e4d120feccff03fa136616d90a08147035c3f78ce10ef620bc05184d91a3d028e22480a318c913663688d1b0aa2122a22cc6d10d1a1a143818889008e15d42bb803b1a2e11640688c65012200a40788cc50da2346c2248d1f0aa20a0406e868d0d3215cc128908d0836344c2bf84d9097a158460544598aba33f41408cff11121b4468d87ef1a46345c20b823b0062011c01d85770aea237c63280910052039c0788cc50276116246fccff008633846918d17082e33f411d8031010e490c3688d1b028e04ec6818cc521420bdc68448899a46345c20b8ca71112319406888df128a04fc0a08d032af2346a4a2c55d19fa0a0467f80431a4608ec018803b0ed62eb44a293a319c125161408cff008e) (ReplayFast.packedGroup 6 0x1a7c857849e80571d0c30b803710de138429b85390056247c4d9896b072650444498a05215e2802015d1b709c214e429b88a910c600dc437802b1232244c01a892525a225cc84f8922806b00dc43784e10a72244c01a803b293900ae1c2851109c214dc24891b7115a1d9c4508849114e452c41b8617006e0b6c01586c1072646d495d852d1126179415b84ff2b660d1c1d883b3054e0a8c97e84b509660f340a2831d00824eda036c03710de0e1427088c1072601b447186a52822199c46e80711a8218e446788db0a7214dcae188c507f22332038c03709c221bc460806d11c60e1435294e9059e230a036c4e1006e21bc46086c1070a1c6c33b894711aa230c2b486a9057e01b421b88dd288a22cca268457119d01b603884e10a5a14944694037870a138438685930ad21aa401b88f500da22fc471893911821b041c982b90a3e233c248944d27fe22cc108944521be23e2038c51f119d01b62c9803711ea142c8dd88a722962284816877109c201bc036807100e62374a2283e111811dc62708647117e24e446083932266350410888f88ab318a4326443791c600e630d8770806f01bc036807100e60f842c988ed0ab207ec1c286a90ad21384037807106c200dc01a803b293a10dc4898539123500de1c284e10e1a00dc01c803b120d1566476859303f615641c286a90ad21384386806f00da00dc01c803b00e201cc1f08361124a241e3608349239a3a5c2518f7a8ab30e14270873500da00dc01c803b00e2191c15482b51eee3dc47b78e95095a12ac7ba8f730e5215643aa48ed91da242c47fc52711eb00d401d844c91db164c30a83850d52138401a803b11fe242449c88ed0d820e4c8da8631293a23d247fc3850d5246dc450902d1152218c270862925a24b84a2289070b6249c44764593870a138401c803b0b2623fc33b858d0d62164448589090b6222fc352862925c1164e2c9874311a9164e270859312b219dc465942d127224a24acc593140e01bc039807100da115c4e4852112b2279a48bc4e1007200ec33b86b10b22232c2d889728b2700e401d8593122e1384037806d00e201cc502942d12f9245e037806d007601c4039858d122e25f61f0891e92e718a4867496fa3b627a481d49598a5a13821c2c385127301c4037806d00e60f8248bc4e10726185c81f86a7114e224c8a58a012266237e10887ec919700ec503858d1441199e01d88d50b1a23721c2c38509c200e401d8917131e163435889970b2216c4465843d8c52433c8629444870b00d401d844d0cce0e1428591bb0a4a26721c2c4e1122e10f448b8667116a22cc3f187fb11960e145bc899c870b44e41c281fb05721aac916466789c222848168667122e10f64c588df0a6614c44ac8983087a125482081812b4624e44ca839521bd199e450902d09c2245c36092d309c2189431486310c5a265c4ac89950fda17143a9865f0cce17d4140847491f323743f688da870b23e449c838522d110de01a803b086e14749b5451b8d8241aa22bc623006a00ec22b438591f20e1449c4457886e146c22b496784fe0d024aec0412309254e0fd9572921b15a48a348e78c1e1c82270cb8309c1145e7898f5b0afa3d2a270c5170cee28344a9890d134a13844ef88e703f62574473806d007201c43a8874f056a27e45128527055257324aec677141a2434036803900e207ec4968a25056a0aa47bb492d8c36149c3b844e18a2e254c4868037006a147c27081710359138633b8a0d0a3e239c0fd89a500de00dc01c803b00e6077c4fc9035137e13e42708e9b1f0a12b47c44517934a254c4868a2d12ce283428b89df006a00ec28e844c8a2f239c30b870b0d5a00d401d84910a221c8c454878123de16c44b789f90a5625f4a4e851712ba47c449689bf05721b1c8e9496f806a00eca334967921a239c3568039007616343588591144a16c42e08bcb143925762d892710a2d254e437892d134a4f7c51686a511ce4f748b78952928f0e148b44945928e19dc4a64873923e19dc49445678c2e21ca1fec085018a49749d643e1a042159c04083e1134a0ff41f0856701022514a5389870a6e260a4a2c3fd01820f841d08567010204bc83181cf02e2077c46fc9870a5a262a1fec3e10ace02044a2926d0ace020400a83a112ba04bc39790ab11be0ff24aec94507c2159c04089590a76260a4a2c3e10ace020481089a4921f077c0e5485d87fa13723b8c74f2af90f861f08567010204bc1d0803500761dc432280c1293a418c0e781892a42516a3b8c56701021d0c2b3808107c21cbc27787710e5e04bc1d0801511be0ff4855885c91bf49c411486fb06752176437803b006a113436d9449025e0e8481084dd0d3a42dc1a386f911be068442e48df807600d42268347289204bc1d090210396065442ec8df10ba270c4e8954d12c5237e5068d6514492176296853912cd1dc639786db025e0e8400a86390c3a446c1fe84dd0d3a42dc37d86f90cbd1cbe36d812f09ae531c34e94a087c3159c04080350076408442e83e1293a1cbc1fd897d13be14bcad589f887f700d401d949d0a6214ec4b195ab12cd0f862b380810ee2217400a902107d6509c1fd872f0bae237c1f085170a7625bc2d989728a2f28942d98a1c87c300dc01d890f12fa28744ef852f07c227e475d8fff0a2e12b4805490f8a76)) (q (ReplayFast.packedGroup 6 0x273428f87470e8a1ada170c177142a1f9c4e6851f0e8e20644ff88bb112e2d7c0188033005e0aec17087e50f0240ec46c474791761f9c4e68177142a225c5af851f006200cc0178389120a236415d825d1072286c49082e10fca1e043eb903b128a27fc3a38a12924305dc50a834912421d1436a483984ba0aec0168031005e56fc1c887ff0ffa1f5c3f1827705ce19ac91b47e782ee28543f389930a1a14844f547e790722d7c6318905057600c4017899309221ab49ec87e705cd31a60168033005e38b40d18eb898cb00c401986ab0b0920e60bb8a15070e00cc46c8c63120a264c24886ad27b220e43c0903b13fe1ad482c4c6382ee4f7c50a4c6189224f624f4c2e721fa09da0bbc99302ee241446c8617005a00c490a88a90fae09dc12c825d20a62d7a0bbc6a511b2185c0168031006600bc81f88a9114e1f5c41b87e304ee0b9c12e867d05722d7c25a89210a2247ec0bb89cc857b27a401880330d461612008c011057923de00888f683af00440eb493d802224f22cec0110b393086008940e976f00449df4941802225025d8c0112a05026e008809a975300448904ba18022562a44bc011112d2e6e00895668d73004435c4b79802254c2567c01125d122c600888b0945b0044a454a258022434a510c0112a11287600891be942f0044a374a0d8022410a503c011286528160089434940700449f04a0180224f9a4fcc0112255279e008906093cb00449084499802212624efc01122f1275e008916293a3004474649cf8022279243cc01110f1272600890e29387004486849bf8022432a4dcc011210126de008907c805300440144081802202024d9d075053126be713826f1f0126ae38a94f8934b04e408c49a18d9a55da051c0450145164e20a85928b4b03342d246798e1619e24cec54322b5008e011905a932f1a9ca9549958c2a50aa467c045119d231636888c49323184ca14498f8d4e22f248fc433264111ae322846a90971a944254743826a247a05dc407017510fe21f874287ff10741ff47e9873e1fa24c5c4972a45261e35990f493071acc8e4497d8d664ae2180c6b306011a0e34186850d0e1a0417d49778c3a4b5a4b5c6a52575258e132946292b34c6c841494d8d66280a4a3c6ab2649251630892ca927f034ca404939a95a3e92499c393287924a611a92968e9b1d3489f49258022109412989e492474e1c2a78d34923f03a4083491b87824eba48cc587122f168c8bf40a381aa028a489c13501d212fc005932c8b27152c2c949118ec61fec485c2bb24ea17841b549098d7e54ba483c62321091cce357873291ff1b5ca5d48f9809a559247ac387103123b6476850f0a1a2682476c9890a26276a471c4ad01d204d494f48dda34a1bd48c143058d660c1246dc1450aa6076246ac4bf273d234e2199376919f10343f74825884224041de9389099640c42e8862121ae4f1a239c02d08e50f7e06383de80171e1c412800a919b091c0a982ed06c1232e207803301aa050c3b5411582aa0454359928f08421bec37393fb07820bea462c155084213e437986e70df64eec17d928f092e4fea461c6cf0e05230606086450736467a426c0110c8a1b5c1fc85af26fa213411290e3093204ac26e4889819a4e8a372c40f082e3ffa330cbf7057605cc12e8bf703f618542d886e511121f943eb827328560a845fe861b0c721982444c2bb17ee1aac16d82e3245e0d1c59186af0d9e49c437f874f24091b965fb861517fe269c93a825d057607ec35586151152229c45087810fae1f8c832903b04e6566c45e82e706e2104c11e813f095105ce355825d11121b941d48172917f004436784ef23f2026c09794d90e5d21ce4378f4707523cca437c3af1f8d1fbe01891fe8ee304ec08d474384d242922efc801223e1d9445684ff0bbe1c8233bc011010244ac12986fe8ccf18fc9e492f50fc118ce30c85cb065d164e0a084bb09d245b44404525802201248a444e18196118405943ff89960a0c01283fe88af0c3c9a644378d4a14448c6914287f706547de43e18d921d2c81443858d56478a18ec6af0ea24602167cc2103b101ce30d86af0e9e1cb2038c6332b8501b615c890c806f11a4a0d4015899613e2008c06d006e21bc1c284e100221aa43528873002a25144a382c9119656cc037c3470055005601b84e110de21cc1c9951f287a18a4318862d1106232c48b862312d62814500874f0b8a337a008c06d006e005415b82c911fe004201ac74f2a190046008803710de0e142708929129a2b6ca8f8d470c5218c431689b9144225dc8578a16802b01b400880370d660e1427094f1002a1b041c9916f0712253412e92392a3e0afc835862d1a8e124450b89b923ba275a015c393055240bca224015806e21bc1c48928802300dc43791b7114222b43b38015005600d400882cf1221004601b95b3068e419443786b309c201bc008839123821ce41d9815d0c62074c4db8913026200ee06081c8806b00dc437838509c20adc16489110722538a015c0150c2e00dc27086c107264f74a0894dd11261a3c318802b006a0b245af90af126500d624a86cd0d6653c433a860129e900ae270839327ba504400a868f00561cd41fd87ee802b00ac30b803710de1acc2708011002a246c360839327ba5044a6e8893127e274431889cf0e320b244b185730d96) (q (ReplayFast.packedGroup 6 0x181c6e1894922ba12dc0dd81b7037a33646798c9901da047c3cf878719ce14ac27e93991bd6067c63c4ce78c0e370c2a18949037633648ae84b719ca0c2c0db8cf301da047c3cd87a7037a32640468164929318142fd81bd08e9181e30290f70a864574672868b0d2e0e344a486950c0e17ec85b812f21ca055c26e84d7048e10745db89cf01b60a6a672c6950d16150c6738047037233c4672915c99e3181487b4ce78e2e18142fd871908ea339c0dd8dc319e233d42968b0f072a2d6a67ac7170e2a1c4c5eb8bbf0a1e37ac0d08da499e3339c0dd8dc30e2e1c5438c852b0a6633be5c4838f1675339e34a868b0a8618142fd847522ba4b6c672c4dd09ae107438a87130bf617cc2a18df30dea1d5433182b1139d33866f9854f1a510cde19b940099bf152c68e40bb88c24ef494a80ba85e71acc179869e99bb08d41208f1699b73c741198f3099af053c5db4cd584823992489c40908be244a664c46508be39ca4d7c9af1f451da612e91390ed225121e3c0470122270c1e380289987097430b94cf06d532fe3a495888ae71acc2b986d925812796a7989e4997b09743fc4cb987524382177c6b305dd32de204939283db07b41034a0b81da10545054cb5848200bc09f927a995711849de929507c9329e20793c509093296414877e994316248444c9f81aa16943d887b30f322eb492b9322993b03a4991490982b213e239ac2bb0d4e2422115c1f1045509be13783fc8beb1cd454285f499370aec15f8abe8beb17d45484a85993614b42988a8499372a6c64bc529151d32262ab8f0a98db2dfc2948b88973751045cd4bab81ba0202556c58925912aae97681d10396036c0404aa997ce29e4aa18b1a94bf18f452f4aa7809609240404a9d83de08322fac537150d11e62fa85ef008e013423c4a938d521ab457946a1870a1a8481d4a899dfa3c2c3248f108cc32b64541866116e529f62a7854d202529be2fb85ef28ad0c6e360831a94bf1b2c2e09568933b2eac4ce4a4d8a5a14e45364a3b8a5a29aa4ceccb5133a30a245fcb0b05722b1a0bac8bf14be0e6c0ba48bf94762a745c18aad117e14c45449035191128ee29088bf955629f43528b83155a22fca748a4c917f0e840ba47378d4e53a20bac17514de297a0bac8bf155629f43528a9302ea2e0c55683910e3e228481690df154e1cdc46bc22924e51cde5c18aad072222fc5558a9314fa1a9438f88a1205a437c55390651152218c1b188d702ea28ec1c582bb259a3f4c1b587370ea609642f0911515512a4e45f8aab18da2a4c2888a7c992749cc844837a98db51e446bc8d7153929bea24817491af2e0c556853115122e0c556852d152614cc8258a6e917f41241c3838914be28ec63682bb17062ab41c8817511ae29f43568d470ea222fc5444c6d97062ab454e8c6d191314b45494c6d97062ab454e8531206a2a223cac2cb041105d65268c6d1552322451d8c93155605d45c18aad29d2297c6448a3b11ae1e545678a928f2b0ae41a48b83155a0e4c360896b192e22d43f1914b05ca48bc89991f303ce08bc0ff879524cd325e5c18aad21be14e429b8aa714de42bc5444c9398da24b45544c89a4022e0c5568a5f125a2aac64494e898db29346368aab17062ab43608393218622cc3b192771476324c52f94a923aa2a4c0ae884b14f9324e644955e98db14845c18aad149a1b041c990c311721d9c45987fb116a452c3148a9d1926297c64b8a3b0a6231b41a491f3215a0ecc13181370a5a491264bca9d14be325c9ef8aaa992f2e0c55686c10c52563453e4c93953a2e0c5568a4d0d820e4c86188b30ec6324c9ef8aab256629f2649ca4d17062ab43608393218622d48a58a3b2266084454e8c930a6629ba649c2672825323e35983570dfd322e15d836a8b3b11042ce4c898d4a29f2643d3d52b7501d603a836086f70b1c1ab830482e70aec0b942d78b6647ba0bcc2d702f20dea642c3930d820afc499923711421c82641c6ad0576351a63fc347060931f60fb830498f743dc1d086091392088ca0949ed8d820e4c4f64c778576243263ac5310a6e309a636c391218240f48c74a0b8276282a635c745220931a62b886b10d3d318e1638300983305549d44bd181da0bd25bcc465016523ee06288fa943f1b2c2e08a1b8d621bfa1b6c67d06d92856ad6806a9427097431482a929ee5142487d021139613ec22d853928ba31244878c5917f6287c09188be921f0e845fd8511025e243c8f49474909f1444215843728ea1784427490f82ba243a4e5d021139527fe0898304939b41449cc491584a6091448a49cb8a5614b429489cb139a27ae31e902304520e84060846b08e92736295852d0a862eac4c083a1025e408c114863f23ea0fdc51680bd2a15272e60c8a1f01362f422d0c5a120e9264e39e8789042524860548b78920b1b7c35b426d8c421c64305826d291a00a2170c6a705c12366126836091770e4486088b30ff61d8c38f867113950af630982bd2375225e0198c691fa92066154802d006209c23f3c39321bd1d1e3a5913e8d6f03d4a3843438b964de2170c031005e54620bbc8bb0fce27340bb8a15112e2d7c28f803105c2286c35b89050686186c46c8a1304ba251431494f68d6f0b8450d88bb0fce27340bb8a15112e2d7c41c88d885c31adc482892105c11ade0bb8a150fce) (ReplayFast.packedGroup 6 0x11126c7d0c3218a15626c6c143026e3b8a6c5cc43154a2d146248f6915e13626306861102e9361e0d18f7c9aef1b546944d719aee40126accd591ae251c401283dc9b0b109427c4cc99992571a50dc0cb01ae397a1e0c16b02da28340b7838a819f033c0688fb685df0bbc1e08a1a9b0708e41198f6c996f117c65b4d0d8c1e431cadc4a1ba1aa498450d49719e4e3c8c4b88e8899b704f409b8e84879f0f3c66d8d0f19e90f3e68683ce9b0304f40a18eaa9aef11a473a4d7382b613e2692c0c7019a382a0d8cd3f1ae206c267acce12766349467a41b1889a06c41ee8d59004a51c26b8c6b10c420cbc07a928f0dfd35be68a93fa9adb1b4422245998b323efa6b5cea11f7a3ca477e855525f935a61c581ae8ca73bd476e86491de116667c685991f65032632980c89acf08cc7c943319cf6506c71a41f386620b640f982989acb01a433b4d6181c219da6afce231c6e19247184d5d8aaa4eca6adcea11d8e19247604d598d660bdc37f4d559aaa405a6abc6af07121ada6aacfbd0c9240726a9cfbd1aa33a842568fac8e7756947df44398d9210e439d4d4f81ba19da6a4ce93075e3aaa6a3cf671e5125c6256897092b311349488433084225641de846e9a870bc434f4d1b8d660e2a4a4cd1b129134fe36890c888731b7c7594021889a008421c91c49a7b15548fb4d3b85524ab204fc439013d34de553828f01c91e560208eec8d330ea479042ffa10e1e5417f40ff8d361a6407f4d2d9402421a694c0f12a6534966708d112765348e21083c127f5348620484171f61347e0a783809a370ebc68d8fca9a3b3e7449c83ad1f89346e2a78ce099c7338c7ac4d1984a62eaa115c245045533ce1259265212e48aa669ce1b1eb633cc7a9496192c2334a68bc25327a505fe314817e962f2d0c23e8b169a2b08349c68c689a273b7c7e083151f1d3446209840d1ff9343e09e81431d5134367e68f8705be3afa685c12f0ae934066808e8e9a0b393c2348f4e9a033cb416f8f1299ff0114021803f1cad33f6919824b23621a7a679ccf31da133de2a48e2e99e3187c9784c7998f233c267ad007080e400a669ccd31cfe04e47454cf3897e4e3a63cc0d318f133c663c80d7019e385a676c5491ce9339e2a7854920290cc60f8833105b125ee767897b1c851b9620486e499cb00bc0198eb6937f17dcad340ff81fe26fa2bac5751d59338e79386491ec525c678f8ecb1e2a25c47444ce181aa07643da87b70ede028c3724a9d80823382329c0d30ca50326064865292c304f44b040c981ae0322106ca9d041a15dc34f4ce1808a010c76b4cdf8f82080266ec04b048a020266dc23b046a3daa66cc085270d1a5606a869499a704fc09e81351d99331e66e8cda9757011c5d54cbb9dfa32ce4448e229953012c0404c998eaa1b249bf4c919922406420690089923105c204900e991f397ca0d8e2298f331e406680d51c3d31e670a80d11e4931ce6398c7901a2032c7034c799c2e03147274c73819a03540638e0898cf1b3c647497ba73638424b0c143026e3a024a4c5490a9e3ed2465c04701b2020234ac0c71ced194e9118e4d1cb5194632985d90ca11a2e2aa8fb68c0b3e7c79483ab1f4d16f643286a3244903260648e4e8953013420d8080879f3c2497e8ebe823b03a408e410d827a42540864079808a01e21c0c0f90261029e15480a68313152475e411f8f1e232a003c13d012a12a43c98007079d00562a18189002a047c2a6854f0b7a379c65d81a5031e10740aa84f918f233cc25b84cb111233643bd80ed0f3a4c8a08fc6050a86047c87b915c823f00540c484b70a9a153c2de8de70996336464e879b175a36940d4819518f2222467940158312047c67085431a32337c2a38d21002a1a541c04015883a04cc3458015198d1a2e09c86f91a090e0620e8381198e132c0a784f88703258420e8d190d160e0420b86f51a490e060208853195206940c784f918ce338c25b929301da0e02429c041005e1d842dac7990b6a13e2345c04112c2346438a871302aa32a401786f509e634948ae841708b6134c2b24189823e06242de8d190a8e34822dec54f0a9237aa0c4c1890a86047c670868b1a3237644bd8c73192232642de88530482252264cc0cd18f206a46d24c918286214e37c8d888b7b011438a87130eda214c3aa86970dea1be43238def1b1216f41d585991b8609fc6ab4c73805e00b465d81a518f125ee20689498dea37ba345c1890c0a17ec23787170a861c544ce84b7023e33842a78d1508be1a2c34a896112921be4682813f1952069c68549618dea1be469282411a09252622f8409008a153c839876b0ec22eb440f80a52742319c2248d108d2b034463381a91a151a2e38b871512c214b44bd44d38c8e1d520c4c6050bf611bc34a868b0a86134c8ae411f8312047c38b87150c0a17ec2a185470a9626744a48df7034236aa4a4c1db2b8a13e20c4c189023e18142f981b918e625240ce845498e7047c0d0819f18e64e6c64846978e2a17ec2f987130eaa1bd433146078be645420c4c68b0d2a137426b841d25b6047c38a86970bf617cc38c87130a86181c0c489490eaa1be437a8663139e092c1c58199060925262a38db0831312dc0cd819f034206246598cd318e633b409a80e902361e6c5d693a48c0f047ca5885471c05047e672830b0a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x470a178c63722810a6e3a98342852f10ec4c5428d8d6a472a12bc0cd08e50836068855c83e71a9c827412b819a52da072c71714390326238859b08ea01345014021819200840d182f70df21b9c37d86f31a5e181c35b40c981ca008406481b50372067425b86f90df62a246aa8d5b1abe03ac04384fd02ca1ea43d5879d0efa22049d28ef081cb039406480470042056c1a384b709e21beca7e8d551a8e04ac0c880d911962a244e8835d22c20e2c95683630a9213f407b8b310f5e00ac402853e8257011c0d6816f038604ac1ae9499010104ae1c5957d0bde17dca4c89b9052d039637c802081930084064819d02b613c40ee89b925224a0c14c40c981ca00840ad84f10df21bec6978d55032253f40e680c90c0602ac040835d07161c641b989a1039103960d680e50042056c27889b9052a05c401086fb0df2355437381c10256180c22683c10c0904ae010815b09e226e437986f906ea1caa064c6f922c1009e26681c8804300840d18021033a07cc0958021004e0324a5c8167255a08340b392ad055235ec7cf8da51aa20eac1468fa6819304ac06494b8841b0aa479440c983e6009c0b3812b039a03241cd92ad1ad20b6c1548d6b1f6d07ce8b0812b8d9a3acc323812b0ea907c67418eeb1dc232d4777412b8042068c83780270042067439287270e2613c427986cd0dea07cc465822d1a7e0e2410681f105e2338c4df8869112e24fc095829a841b00841c484f109e6232c3668713004e132c26281cb051a2374227820d0866095c1e141f1804207cc69f8027033a13c427988cb045a1bd436687250e26059c178846f137e21a41c382fd0257131c09581c50d3e0f1c0f8829685fb072c14782fd147625c217eca9d12c21c5417e80d311c63b6238ac55519c215d64a189f711a220e447e42fd99ca152467a42f18d9a13c4389838705e204bc263812b0aea35ba178c28d039507ce010819d004e1bd436684f10e4a1c4c0e681c9025e131c0958389070e15d468a93fb1a7e21a40f9869e85370a6c0228794853736344a48cf480430a6c0aa80270c8e1134948860708424c6c01086cd03321c5402382f11ab21bbc37186b70d3a131c24c82fd039634dc0fa42f188424c6c37a86eb120a0bf41788d9f1a4626aa38ac44d08424c6c0cc871503911b8e37786e28e2b13340b3864721421acc1c487150ef107ce1b981f28ef3428426386b305fa0bc434f8e030ef24ab2371c6e305e21ada4f2c7210d4a540238ac7550e2a072402480f12142131c4eb8d42936711c4177c4cb03910a6e27984f113660a6c013844d05de06f40dc85fb155526ce36684f113660a6c0138167035a279480b80511d8a3f3c7de8e351e1e0cc450d847b274a00bc11e813f1b2527962268603184227344808d3b05b1273635885d10dfd26ce013829b035a056427886cd2afa41142f785f703ba2a9c14c48f7a29a22222fdc6cd0bf21bfc2e8891b0bf50efe48093fb040a0e2a14dd06f05de0a6c0de80470c8e1bac3aa872709e20efc6104681826a214a1dfd291250607bc86b829685370efc948928305350efe32383bf074e1d52302d0d51202125c26e460391da26344fa8511138d0efe83787270dea191c3758d9f077d095e1108256877f13c42269291250611541df93fb25ea0a62177c027035907be22a844d077e4352013c191031a009a04bc6812999009e0f781b5004e070c04b84f109e61b34abe90450bde17dca4c8aa7052d025e0f78027012e06fc023816f0c0e113469f838b0d9a0bbc182869d249628020f7c027227e05c40f745fb920213720f7c18703dd0a4671a8ec51cf617ec77941ef8322009c0f7818d08b612dc14881c108b621cc6474291852236fc6d545fb939a22020f7c02703de06cc2658191199236ac6648dbf05b107be0c3819101ca1b3427984f1031a009c0f790452afa2a9c1bac5ef0bee0a620f7c1cf06ea12dc0f745f98d9a1a1c81884dc85b34a2c64742918c063b747118ea11e52327450485a485174c041d783fd1c490876439860483df0e2c16d81ef1a9228ec9268ef283df3b749268ea0804f41bc2fc81bf036a025c0e1804702d606440b788f70be6191c3758d9f0eaa1c9c38986df09e61bd42788047004e1264a4c8265010208749418296804f011c26e869f004e285c16c89e506760a2c148860a804f009c0f793fb089917e60c385fa8b3711c42fc859a8bf71b3437585fa8bf318042fc84748d2f385c7278d05283517ee0c884f30dea13c42fd869703820394941844d149a131469185a907424a4494189b2949b4b6c26e8081077a29322fdc5fb099a073a2fdc6eb09e61bd4278819101ca073c02484c701023acc3238d9f1a1617eca9a4d0b82de342c526c06902d605b447b80290d3e07c40f782568c07388476d8e5d0c063a7a51dca4d0552372c2998a3a9b972a6c2868a82949b0aa45528a4d152137164398f289b873a4c7298ed31eba244c7aa49599d5212b47e445f3a4924a0c2f989589b8346741c54dbfa6020ebca0d8e249b5f3be47288f4923a136ae729941b1c3936967db8efd1e523a8434580eb01aa4da2284c5550a11367e1c4875488df10cc434846e9a4334843844d9b9ca2506c70c4d979f6e2a1622f8fb291c73ebc74e88e31f5117d622f84651c79111620b85ba852717d45428aa4851b0f240358293051a) (ReplayFast.packedGroup 6 0x2e1454b8ae5072256fc88f88b921be315c8f881e483df31345cb8c3915662bdc24881ef14520f743fe913901362d4a1eec6ad0e220f721a1c001233a0d0c1c192b503120f0ca2486a508f613346128aed1682144424889ec899b42e4241c52d03c911ee61c90b903e10d0ea88919d000206241e1800106860004144847b170a30e44e98c8501362cda23dc0010512436c248844d036306c429689ef190a026c5a0444d8d4a31345cb9229114e0f76514884d01364abc1e7d59316a50f0eaac8bfc868714442898c24851307c40f2427d87424ada0f8c1f10a5a14e45e241f1989a07be2958bd483cb30e40138c2483632e340d6c0a7172d0626aab8c5a82ff4db44e640b38c2605d2053c52d1709009e2998bba80030004010c6010be22852000c02700421c4c26687270002234c93580018c8e008401384cd0dea1c9c394800128d242ec053819d03dd029e01380210002133439387130c8e4ddc81a84f1203e1bd41409541078651a485d8bab045a0a143a286f90e521b346ab8389070e12dc85995390c8e0a241409469050a09f402381ef138606446b681e50166029c0bf818926ae362a0c4c47d0a8e3d447b189291e3505fe79f8f191e8a117c49440a79d32153c6c5817f26ae029a0bfc54f01aa1b9467a87090a722712059c0b31dee3d64680851709fa2b82059cd0f01660eaca2189591f9502ce7808eb11fd23fb49ba8ff08003191c0108027099a1bd4393872909e20004071819d280a42ec051c1b108a900060108027070e0e2432387130d9a355c26687290e4e407c37a86f90e8a00040c88c730d5e13c425b8455089a4a0c21a83dd27f655a497a858b213233fc263896102fe06242ba80a312f6334c663841728aa214c4b640a399fe07643d887b718821e6441880a300c21c24232938b0bea220472240a3a13a028c23d8417016639c20c4c47d0a9e151c6cd417f92c231cc34b817f03b21ec43da879903e217bc64e8e0c82ff33dc676810fa756493c2bd40018c8e1b3438982a1096e073482b81ad20c60e3413f828704f6132ca0c886b1ada33fc2d78e99217608b40bf8d89000206246c58343076a043c4038b5f0e722a7a1a1cce1028604f47528e871c7602ec753418988fa120c2a785471d223cbc09f8dae80033a6467f864f111a1d9c1da8d0f00020f3c0638e751cd238fc72493751cd900066878ce7031233b41a180c70ede1dac3c2881526ca02bc78280011e0d13368ce80268647011c6a742e9a03e038c6b28b8a804f009c06082e885fb10ccad442e985fa06440ca82e885fb009c4d981a1033a0ba62f98026852316ac42e40278042191c013827d050a41bc3aa82910c8e1d54023802105d206740dc844d084255e42fd8c2085d3191c3aa802105d20644a0a81cb1a2e133437f86890d6634aa174c0dd008e181c226842105d21b3427985f90ced0ba621084cd029e06fc68c8d5903590a460138291004206540d080dd008e072c266814f09e219dc34486b305d10a461428020804f544401082fd0ca6009c0718159033a0664941844d2522108466e829f02b2108436680e319ba12dc0dd86050bf24f2433b90990c060a420d8c4352909009e17e802722ea07340b786d30e2d009e17e81b10042191c070819110d6009c80f807f00d20e6c68d867683631c5401084b718e64a0c226827f0d9a06c40e0818d0c0a4f2484c8dc319b60c8a0d8c6cd089a108430381ad039206c426386e2864714fc0ec42fd8c8e186c0d08195004e07340d481a70392132c6648dab09e2132c0a784c700920084323827b07361de404f838b0d6619dc17e83230df626846488df3190240dc65142fd8d6636042de86ff0d3e094c2eb82fd14011de6143827f0b5d1c9624a94f4852339ec806901708c20a4238bc1cf19921c540978bc914da2d74aa18b108e2b573c2a385491eb9162e67e858b20d91b4613d82870c150746a7781d08ca7191c30dd06f0ea9157621984cb26f9029e09e81431d45008601081a1014d0de6204837888e7102465540a7804206a4053428b811a11ba053c021032a11cc26580a70dea15741458f551c3a00dc729428b8aba11cc26580a70df61bd414542d98776101c1f3428b85160b622aec473014e1bec37a81c51b8a029c23981c50042069c37a86fb1b0221bc7db8efd0aba388a2dec015190252bc67d447380420654239459b8a9e076229fc7b10f661e645d6853f275617bc723453f9c1e2204709428b85520a2a239c0a7004206a40d386fb0dea12dc4b08c790a7e11cc2a781d90f621ecc3cc8bad0b363524750459b91023b249d28e128a7f38c47788f5d1f6e16f478544739d26387477d853f1da5029e01081a108e6351c239859b099600840d384b7035232446ad813d1abe31e430d80a71f6e365c2a78d208c374064807854f271d029e11f864920120114053459b80420654239859a8bdf1ec43d98799175a495c08d459b8042166c0d48d5e8b7b03b4991879b175a0aa49a1459b9a8e12dc5448653026e03b447b811a88e741bc239455d8a9e52ba29fc881229a4e8a269c0ed264511d68ba847088e7008439484d288df035449141158da20452106c409041904ae09e812a88a3184c2de443b993622fa1e3c61b11450f060658b7886eb05145e840238706008a1b9c13508a10d0e20b8d10823b04d408e42fd886a)) (q (ReplayFast.packedGroup 6 0x322477d462594fa1892320ca7d1ec1024604882230051027e134809e8c6b19a436789668bff1b3c2ae45f78bee17fc33146258a963d7230dcf350d323caa302d5c11f45180e18789a48bf712e420584e88bf30adc84345f58b6219422f9c4e718d9175e37486dd0d3d16ae35386a515b10226045808910ed157635992c086ef0ddc2a685451e850dde7fa85491e8102ce30b80b285d30ba41bb45478576528a16ec71118ed087e16e821e83a3411ca5a81d088f71a94adc44758c1e18a491a424f849e406a200c62d0787185c91a43bf8ff61d8c661437786ee15342a7901086ef3d7c2a58f5885df08fc84e42e98a8a15242a38f5683a30df40e8821f03a20b762a285491e71093e2a285491ec1087e7f08f3b0aae3f720e8c1d105b907960638d35244107460e881e5043e3f943aa824f182230a42498bf50d4a17745a29461130e0a22127cc85049e300459886bf28c222ec2e285d6849f32146d886b3133a14dc59394610d9e0b1c8f28987049e174c2e2917f1735087e16e85bf043e07c45bb421f843e30043378be10d4a1774598946123ce261c3aa82898ba611ea10fc5110511079610f81d121b63f943aa81e505bb303c6138537189d07960f282dd18222bc424982bb0d4e177438f8b45114e51dc88d8c4885bb07941c88c851fa214dc1d08b26843f087c5c78b810a222daa10fc21f181e2bbc6138c4f0d7e124c15d83910cfe1ab45f9421f83ca144410f82898a6e2f6a0f2c1e515bd087e2888bf483e314dc5c041e598021cd461441d189ce2e420d8c9391a3a3cba0c4cb8d07223132064c6db2121028e5ad8c85161d01c627880712636087a038c0a3206a01c2051c07127d21b3495a81f080e301c41c380a300e206240f282a128920ba41c180c917ea501c5f98ad5163a1a9c1c983491bfa1c72064c07103ca0624051838328920a840d880c915be16ac59890af26f618c45da40c989e6079405181b100e206241c19449232a0ba486d86cd09be12440e885110d4a17cc29c88a7106e1f8c25984b10792163483680c9215e0b7414486eb06ed0b760ba8a4b153e0e4c6a042898d4a185c1448aeb229e2ae2144c49103de2cfc59e86bd03f6243416e8f7e83df1b041c982b912d503265888a6d159a03245e041d18922079405181b100e206241c182e921b651241508b4315de1b041c9834926f60ec42f18891101106c60c480a300e20ba4614849105d251240c484df189e2d1455285110d4a462c45388370fc612c41e4858d18860e0c57880c983f648ba051d06f03120004038944916822fc462586a5184a144424881e5054231343aa86c1072614e42f99227178a22b415c876715da0ed435981d3073611d2038c1b100e200e40ca81e5034213cc36684f10d5e1d3c19181d1039101c60c481b1220607940388bf5280e2dac5f9839114f632f4312862d03de2fba038c1e50362032437a865b00e2028c47c838b2a6e0bf417886b91201028e0f281b10312440c27884f30192195c0f780710cb61bd414486032a6e0e2c35c80a301c20ac404041ef89e61b34278891511fe07ba113c227005101c60d881e50192196c375818922061bd427884f30a1606840ca807105120bf44d982f107e60efc5d542898512120c1c887070d4a53a444588a1205a437c6118bc3121e2cfa038c4f30d9a13c448a807117560bba064c1e503620f0c2ae8637080213cc36684f107161acc19180c88abb06240d891030aba27f44e3853912d115760d886cd03ca13cc278838b0d66358430e928308f6197a1e1c1a1032a552c27986cd09e20e2c35983c2890753845c04289972230a46278c4917922a9412e86172aea462a0d8c00103122fc45c681e5054206c45b68389189a2bb4550839104ba56fc3ff911f0fae22e487090df068630fa0d8cc25189614448378c4d03620a221bbc71927c657241bb89de85d318d4875418985d206241c181e502de120cada94030c6613c42ae81a1033a1874051455d831205bc27884f303ca0ba41cd81cd05622eaa241c39b03110ba60c4838720de07943aa8189073613cc36684f102de43a434482e9064607320c4d06f0311074602483c28313062449681d087870acc33b427d856207be159808083a313c427981e5031217d40e8838b05620acc04080490c82180c0f78c850a5a09f448e41ef8a6657244bc41d183ca062427984f105620acc5d58bb7010211c44f1852b130106260c4800103a240d41e141d1831240d40f781890bf21c9c38981e50906030421986d10aba0742241c001090507be0c4903500020e240f745f9a33a0626366800103122ff44cc852d03e22f9a0c4c1890beb4fa436681f1892a17d41c541898002062461c89d3186e2e1435294e9166e026c14441898002062429681f088eb13cc36684f1064611d22fac59d0e49079683781e48be7222c90a92ac8baf18b461145bda1722e7a2d7c6a715a916ae6138a911662308c35291188b1744e45a2457581362e7a29fc8f10dea133223dc61d0b9624f405580a283cb079428b861d08f5145e30e9106899b1874a75447b8dea18e433143f387e60bc2226d3e914490f76097827c8687199c95741f18512436c5fe8c39092211320f2c3430dea1d546cf8387206a00041e1800103de07945c68c2515da0e4424882bb0d5a19fc35e92af23e207c20f2c0010a5a) (ReplayFast.packedGroup 6 0x15d69388bee85cb29ec2ba82db05ca2fd45b68bf30b5e4f7436a8b1c85cb09741728bf10aea501c1c886290ff246745f942e58aea46745f982db0b5e191c15d940724ea229c45088ad0fc641943b386c9163a0e3c1a493dd20be473c91782e50b7e0ec2364d0650aea1b545fa95bf14f515d616d94070d922fd43ed857507222fcc2d78737112650223edc6c90eaa15d63a786c917ea0e44a03898d17e218a443b8c8b258e4b5488f8b1d1172430c35f8bdb206a2f8421585748d932db45f994b50d922f84a2382748b7f08dc06982af0fb60252182c1a7060909d65cf853917ea0e9c2df85ed17e229ec12e82748b7f16fc43bc25d14f516fe2df8b9f0a722fd4837853517b516fea0385bf114241948898b1d0de22fd41c8889313d62fba2dfd4070e3909d6a0386710d462fb443b8b9f0b7e1f5c47e911f115a1c842858621086629ec15482750142115247ed11306d62c741c886f117e916fe27d94070ffe22a4889836b0e422c741c886f10b7d21de338866d0e22501c315842b10ee4ca445484fd0e41095e12b90ce91ef1844154888f8fae218c447486b9f464f4c4358e6311e3043c713434589de077c1a248ef892a16748194227a9ae013411342578c52184412e8a13055247044a283b10c9e0ed411c84170286095a18ec387063923361a486a726f60ec42ec92d9101122ee31482a90c220e4412e8739247e220ca3985550c9d22be0b8946c912b0b1c8f38c67115e361243dc62b10f5223e4a2828d83ee0a32429d1b7055243c2005c0cb08c2002a09dc13b01d22204253925890870e3c21747d982de0e6c0e547b993925664014472d82de5352393c53b16e91c961c88724868b223c34e86db025e0e84a9d83448ddb511458046e1827a4eca1a2c49904460d1233ac38313050c6e1a6823506350bae36686b30e020bac33a451b8922146a008c01110a51ade008872685e7004417945ff802217fa2ebc0110bad1576008855c8d3f0044953469b80221ada136c01104d90c9e00883268d270044349468d8022250233ac0110ce91a1600890fa813b004404e40938022024a236c01108d90bee00882fa8caf00449dd460b80224c12300c011254917c600892aa888f004422340f5802203d22efc01121351726008860a8aef004434f43b7868e0eda2b8c8a1205a22a488e94c121be22541c685de8aa30eec1f34459a05a110e642959687c7004416486e113050e5e0918bde867f1a242214091808e0242192c0a10cad0b3e06287d8819304bc064411f864a2332088c63f0b91042e0a282ce81ff1124490406b883e2462010c4050aa1004e30b8cbc802301ac1e490c90022067c1cb40118d36008447f890d195a008447f890d1086004437a80132a4a4d6402580490d3615c4aea830522e223bc48183e31b69004e22c80ff121a00840c781a5021625f44eb88ff004224341428012821703fc42190a111fe243419f89a911ee48cc00886f51baa23c401081a51a12063c0358db518e233ac209825681ff01ac1e490c9121a23fc010884300221bd403583c90c0217c422995d501fe064c3dc8ceb1a1232c46bf8d331b6a368c45d8111023d004e0858d088023243447f80210d3615c42bb8011282e0c02008c01110860064a3888ff24662434008806b0792432403583c90c0217c4229803d11f9004622c88ff0d1a1a1448686ff19a200842f8872d108601ac1e486010dda114c0088013029e03fe054819301fd243642180210df236e247ec19311f923fe42188ff00421be4aeb48ff804236e2038c4ef00e123f60358d271be235146608cf91b2208e408fc11f04f1044647e82810221210e03583c90c0217c422988ff00d60f2442148ff80d60f2486488ff00d60f2430085f10326114a47fd331004223fa482c2f72a4923fe0358da919624cac67548fd808a00fc64a48f78086010466548f191e2340c09c8cc491e304dc0a18ccc8acb11842b248e39fe6155c7fb4373a40e0dca329c6531e19237611a807891a703549e0430d861a344c77283131f2123467db8fb31cbe3eb405d8efc917f09046b348bb848208ec7bc430d9a260c3c1868ed490bb21747ed48a388ca488244fcd7108be1194737486f882a121489e886e89e313cc2788080912f155c505486f882a13a242ec54d0a963cda03ac07700e9214e0a592a68e8332643a0483983f6185413b43c78e9e0f1a2b2c4090ac91ebe3198c2e8f2b1ac42e791a08e0f2b24a168b0c8db31b6429c8537175d1b665dd853b18090fd6363806c844f1b64a6b925f07ea089a304c123174d17f61c88c82888317f430483a10e0e51ac1d0943b08811df696380a1084e1152383c3a10e0e11023bccadb22a90fbe31e83ef0b8e4fd22e4c2210b9243b2393c14d254d1c961c98b008e2f44a427445df842249ca1b6c66f0722177c44f90a706d91c562d88c668e0f080ca1d46e58a6e2d6a1b6c36d29111b8e31e90ec88871a4438041d783ae0e6cac7857f1751110622184410afe00a20c0c38d03024bb456746dd9fc612ec773469787261a5a369c2bf29ca0c6a2d7c6a50b5d1b4615b8c7c8a8f1ab42a3469983ee524c45346978d4e504233bd11f115a239a16ac535178909ae13582d503e919a6499834924f9198e34886fe8bef17dc89246579a4a0314729433b849a0cea320c24d040d189631286408ca7))) (q (q (ReplayFast.packedGroup 6 0x164477e849303363ef40b384fd12ca271c23c872b11d901de1098efd030601da109c8a31dba12ec076877104261e6a03bc8a31dba3a842c98fb6800f165412685991d4201dc10a8fbb028e001c77e81b70382070c7948edd1cbe12ec2a680c70b5b45ac64e4599842a001c77e85991e52063c3644599800e1f6a112c2db044916560038efd0b23061c7d14007842a001a17ac07125110856249928900e23e8a003c077068e08b47dd814705ea3b744518f290b22388c0038fbd042a1ecc3c785988b23228c794854d295d001e22481a51f6e3eb48138ea101aa3eac003421591463ca47de821511b50bd603b8fbb028e0d1c116804105ea3ca42c88bad0f1e222471185950f3e141c7de8599a43a361c750459580ee03b41a389a506263e3412487048b2301dc17a8f290f360dd217ac0ed028e084c3cd82f484271e3c3d385910426388a2c8c19f032e3ef490e8ea08a0f11247db88d31f59084e3f4815d042623321fec0871a950ace4518edd027212fc08d424d80ee0d1c10e421591463ca40638e5f038a0872109cefd010e237a0bdca850a7901de116807b00ee01fc7cf89b9049a09547c68f771f7e079c1598f29042608541fe8fb30a0e11247d6873b07760f440bd881a8a0f16647db80d51eee00c47c68043092635ec7de868b276604dc0a2813d1dba3eec75080f1118a1a0c39d88690b2216b461e43fd9f3e095410a824d1eee00c403b807f00f626e47c6804305663ca47db80d5045a0ff42a793b287fb01dc034807f026e051409e8edd1f763a8407889d105050fa60c58efc842b3efc20b8fb684273e7c1598f291c4603341268f77006201dc03f807b13723e3402182551f7e08b410a8fbb0426104c2068fad1f660ef412a824d00fe1bcc9fd4213845a3e7c12a8fbf00ee01fc03d89b91f1a010c1268f7700620acc7948e23019a08547dd821307d20e34249909d0ed64ecc3c987ab175a15247de83fd1dfa07040c78edd0d023a821fece23010e4d0c4d781a71d4203ac18192c302c50fa6794805f026e051409e8edd1f763a840e08329038a03c477e8d290506397c25b8fb30b3232cc2348ca507d108560a284190a9a4eca109cfa705663ca471180cd049a3ddc018807700fe01ec4dc8f8d03ce010c12a8fbf045a124c6bd82151dba04dc18a82130f7a1f343b087a10832104c9a68fbb1f5a23147504215845a01dc03f807b137209541268f771f1a079c01882b31e52388c7d383fd1cbe06fc77e8507028a04f47dd8ea101e232cc3bd87cb0426085418582830b31141e116807700fe01ec4dc8255049a3ddc7c681e700620acc7948fa707fa397c0df8efd019a3efc283877b1111141e02187cb0ede49ec109821508323ecc185859507fe3eea1fec0cd1f1a010c7df8085015e1e143e58213042a0c2c18a85950b323b741ff8fbb028a471a159c24d056606d40c281871cbe388c4d783fc85671fa44518edd00ee01fc03d89b91f1a3bf47d18199033a06847508e231f7a04d4043850709fa397c0b281bd0f523e9c3ce82b28fd3228c76e80ed01d21fa477e48df9dfa13f40b248cd9f4606847de48a38372397c4518ea103663e8c283cefd011a03ac0ce81a11c463ef427e81650a0e1eaa451c1991f4521fe26382fa80f3090403c4877838a18123f6c1a70c090a2e09e828a8fd3060c75047db83063bf2067c0cf010e1bc692080a48b4b03342f785a48d933ef47dd8553028a1b240c58ea1094e1bc472f80c726d200242378fb68de306fc76e84bb02751b267de8fbb0aa6051471180cd03b21ecc5d686c92756397a369d1ad1f651b260df8edd097617ba2dac5b50f61196e06a8fb68b7f286c45145bd84aa26da2d7c54929f5163e0ea92448aeb09fc7be45598ea6124e0ef953e87df03548fb43a580e22e521b9c4c52281016e02d81d885cb41d40f590a327e90ace076831502310ac6322863f213109d672c83131c8d03d607a928f0b1d09b6232812a844b0dcc440406d8c2e46dca108272806b01b45fa822515aa00d45b582670736439c8a98a7b17e62c742d786c1072653744668631054216f2036c22515aa00d45b58267131a0e7432187e920de14045f08bdb0e1e439c0b79153092629ec5f995b521d22c742d786890d8e46dc453806d138609b45f64225806a424c5b54035844a2c745c18bf5006a2fc4a2288b30ff644e453d422585ca2b5411285b104ea10e4a304275844a16c401a8bf104ea2fb42d9857484eb00d411285b105ca2b54633875517e22fd43149407217607dc53d825d05521ce443f422585ca2b541638357044a0e9437893db112a1d145f994b504ea2f82112cbf5006a2fc411282a914f5089601a8bf10c52501c2ac88830e7229ea01ac03517ea1d2401a913f17e900d601a82e515aa1acc4c683910b7e1b4c3ed82b1056629ec1e186310c5a2e7c5f780c10fda1b2c88d83ef044a09fc65486ff0e062c743648c21029e196c64281c70a1605ac0c8944e8fb700d41c886d314f60f0c31884cd173d1b4e2e285cb17de35045f646c98b7e00d41728ad5131a1f6c3648b1d184226445f682050c6516fe1c882e515aa0d1c1ab85bf163a2fbc36088df0da51b261728ad512fa1f6c3648b1c8fb7261ca3080c909f11b261728ad5131a32144c8850b17da415450645bf8c5a00d41e18a7a806b0b9456a803517e5) (ReplayFast.packedGroup 6 0x259214ac751052a011c026847105661d144c042b38e8a27f4297852b138240d44f142958ea2011c0268471052a25a416086af0566572a160c047009a11c402484d50a62257a159c07120b10a56299853b0a7226c49f489c684f318c41e142758c56554212bc6d70c7a52ec8f8842521ba092412b9545029e510404042578c7a0dca126c38f2585087647b87fe83cf0f840f342158d6628042bb421384ba19dc1b541e7874e1d020e8c305060107362c385768347189c23e949109b50646308825d0efa284a0c6c23d048219320c3c6db101e1a32049c093087d05f603882ea82cf190c1ce958082a718a41c8825681530e8c46b409f8152027a095d22f0fc605f208ec58912360bca067c0f10262500443f4067809a39cc7318067033a382c0c38e4b0092391c0cc8e41026a06841fe8e7a80cf398c08e8e611ca61a5403389051c81019e0248e4701d200bc09b806706164d2ca3f811905b6033c3cf4067805e0474730804d1ce6012c72c80491c8e019c034836105b61d0c9268793097a237473c86fb1cf9047e2048d5c819f01247238135023a39840268e730096396400d88dd1cfa033c37d822f1cf239542558190819f012c72c804d1ce60124723813511ba39f408e8e6100a2427420580ce823b012c0248e4704ea054c0b3811f023a390208fc1a31c1600b40a9804d1ce600740e68325023e10342038e7d1cd649849d78e550af204aa08fc1530096012472c8e470272047c0768e4b031a398a0e6c1991cc5068e0d18e6283234fc4735416785b6006c03495251c820b7c1038e5482a701347398049097e391a095c04b1cb2079c0248e4704ea04ac720952505b64dbc3df87bd058104ae16f811da412047208fc23306262572067c6fb1cf102b60389068812f0be497a4077877600cc022823b00c6207497d405b80864642010d2a3244100363d18799108e1ec402d84e8800f3edc0038fbb082a01dc79485570042388c066800d1dba12ec08540218042001c7dd800d09763b72010c0071f7601dc794800d1dba008477e88971f6d008601087a3108e1e7c0038fbb00ee3ca40068edd026e010436485070a9a01842744021801a3b7403b8f291102134c1f48ea0800f01dc794812b1f6e01dc794800d1dba04dc06a80071d4216b40068edd000e3a8403b8f2901aa025c72f802103863e9c1d58f9f02b604dc24984bf1f66076420e85b48043003476e80071d4201dc79480d509263bf497e937111aa4e7c7d984b7083a35cc1a48f9e800f025c72f80771e52001c77e81c302a5001e0aa80771e52003476e8137023e003476e80971cbe01dc794800701b2232c5db84211f663eb425f93cd08ee134a006c0971cbe01dc7948007015a3a840a481670cb63edc2a7800d01b2232c5db8405084210947d98fad08be0eec65384850e121cec4178143102e3e7c17c8020801b025c72f81bf1dfa01dc0e280ad1d42059c7948fb70a9e06447de84fd0cb63e9c2498d7b1c4652bc067805f028622240068f9f0ef61ddc3bf88c5102e1e9441988511f5a03dc242851507a20d9c231845d0cf106463f68f2882cf025c72f81bf1dfa01dc7948fbb028a153408f8fbb1f6e10540b380971cbe01dc794854d015a3a840238493034a042c25b8d77034607420bdc4b90215059e03b865b1e5102b603b8f290cb602b403b8f29027a0764095c54f1f6d02b603b8f29027a040404b8e5f037e3bf43d9878f012a02b47dd90270a9a48747de8449023f52bc71140ad812e397c0df8efd00ee3ca43c78095175a0404249814f015a01c427c8421197606a46a940ad80ee3ca404b88771cbd025e05680971dfa01dc79480c7023e070476e8fa3032a06340c88fbd1d42388c2a493950256354c22d846900e21b4a08fc0971dfa01dc794811f02a70634302411f9d42047c3d88c41012e3bf403b8f290c0a06442bd8e22823f01dc794813d012e3bf42d783fb0c0902b603b8f291f7605142a680971dfa1b240c988fb1c45025e03b809702ba02b40e44097812e01dc794873d18821ec46bd815302f6059c7cf811f04263eec0a281cc842703c434193fd066e15da0b3cc410f6201dc0b38f28839b1534a7d417b80ee057405681cc82a7025c03b8f290e7a1e143c88ea1027a525c16d8153043a05349ce415380ee3ca439e8ea1027a1e143c8949705b6025c003833506123e7c13c8f77212e287c83a409780ee3ca439e87830f4e1e143c8808d015a001c7c68295074e0e840a98ea1027a03aca4b83df02ca0b6c7d180971dba0c247cf85290a9a14b41a48fbb00e22cba04bc0771e523a8409e87850f22525c3c187a701d60254356816509221e746bc8d75269a0c5c04b91cc82a702b414a83a102f63e7c0a982f71f4505ee03b8f290e7a31043d8816782863e8c0d385af1f79054e0a9800706c1025e3c187a70f0a1e4403b8f291af235d4750813d01d60254a4b827902c605942488891071e516203bc8a31dba001c03b8fbb02b2164477e80971cbe011c06d8bb701023edc7d98421097e3eb49e68811105221543d1817b110249fa04bc0771f76228c76e8007012e12fc7d9804d083a308204bc0ad0b2201dc7dd8097084210744684097800e30842c888a31dba3bf407680771f76124c0268fb308d2059c3cf888105663a847cf80971ae5059e3c393bd1f6d025e451804d012e)) (q (ReplayFast.packedGroup 6 0xa8c0b9861507520d44a0f81e90ffe0f349e840b58af22a4c30985110e4622a43eb80b515ee2acc43682bb04ba265c2b381f3875209ca05ac51106c61c6c1c580b50a46048c7f240b58a220d8c2bc8a930c261c8c4509065114e20dc15e871b071612443aa851505560aa41568a4111d22a9415d852b03e613fc53a81610182398c05a87850ede12047ef45158af2001c435906d04a609447c08fe70afa12c426f87048a0f144427f947505762b4227fd487086d04ae09585790cc104ae56c86ab28a62ffc54181fb289204ac59144f182de075a24cc49917fd136e12082bb0ed61d843ad87bd043308643b941e984ba0aec0fd861509221aac3b787610ef61ef425c810309b609dc3ea87d110b61f8c16e906505c60dc4a0f8161062208642c281e907961d5a10cc5970431136e23f80a48973097415d81fb0c2a1aac4a389e902c2029223fc087086211fa0f9c351020a07ca24cd4530cc1121e4b18c5088ff124412e82bb128e0dc43ff88010f021d9481d84ad09fd11e628892b088c70d241c7847e88bb0e84591443f93d6026c601433b84860cea12ac2550a4910e636d855c878f147ca8d43c38a8652ac61c852918390e260b883fc870f05c444c40658d660b240329052803318a400c432f84ba01b2102c5d1040a0cba039c38716d20e245f4807317d6121c53c4073871201cc1c3838b078600d41c48be9070e2da41e38be714f20aa421c86710d462f8c8108b1b071e44e43b485a704261ffc0fb855510c617d49314439878e0e245f4838716d22f9c53c84390d664f7458d8357118602a42d88bcb17c90f1e1c48be9070e2da43a48cbf17c61a8c53c93dd0daa2c6a1e1c3c30e8e2faa1e1c38917d215645f3838716d218a41e18a7887130e1c5b48b6d17d60e44039838915a629e4a0f911f1172437c5f283c717ce188c5b68beb070e2da414dc527032101ce53c829b17d2118c0398beb0e8a1cc2039c29b17d2118c1c38b6900e600745f34073853601cc5f4429b870e2da421f847914f20a6c58d874d17d611741e1429b870e2da414d8be313221d345f5429b870e2da465f829b17d609e45ce447997ce0e1c5b48a7908ea2fac3a3843f94f211e45f38035070e2da424c88a120ca44e458d9103087e2faa24cc38716d221945f18cbf17d6121e13c83eb173911e61c38b690c1e11e444287fb0ec61f4c93a8ad314f209744a2913903ee479458d4479890e0e1c5b4839108f1121e24382a914f1121e01a860f0c8e1c6c13a8b9d03ce2fac3aa849888c7148c5c18beb08c6121c1c38b69072212667e9838716d20e84554446397062fac285838716d201cc5f48c8508c62c6c39088a108ba1ce453c44879706149c3aa438786fa099c8a9838707062b4c53c8b1b05720d245f486a7236e229c45087e3205a48bc1c281f717c618cc5f3944508f32e0c5f544778ce219ac962446397d2185c53c445d8c5a18c45f289eb173910fe298853317b2026c5ce425787f2095a10ac5d7083e1ba42d184cf22fd005e00b8214868b005c1a243fd802e23ba1fdc01718f50fa600b87b887c3005c278427d802e09f2144c01705110f7e00b8d2c8777005c6b040ff802e03fa1ccc01707310e8e00b884c873b005c9c04373802e24921b3c01712790d8600b859c866f005c6104325802e2ec204dc01701350c5e00b8ba08613005c35c4305802e22c217bc01714590bae00b8a2081cb005c07242c1802e281a159c01714090a5600b89f88103005c8844069802e279a033c0170931019600b89de809b005c4e8404b802e273a024c01710f1011e00b89c28053005c014403d802e020200ec6230321006e7ca83131f85005e00b801b009a011c00e8cc900ca01340238069056a001c1548471118d007615988f912e9006e14a82c1003617b40268047003a26042bf8a6f0d0a0e4449a401b85820a543238017009a011c0338ff31fde102400d82eb1d69006e00d82db052a005c7f9804d1fde102402380670196012477482c10c8e1d0c3c98831090d006e14a80171fe601347f7804700ce032c0258f9700923ba4323803d003601a4a928eb5005e04d42b2822f040e3e0a175c0cb090e20ac4168c41175a48849d58f03031638aa160c0170567011c0268cc8852b0a5415983a7002e467451842b3874e0a5400b863907420e6c4da88eb1262255c5078a10852b005c026804719921564023804d08e20acc4b4401d8afe554a00cc739110625ca00bc0170e96011c0268471003225a400b906f12be14a4a5a89648033005c0268049003a0a54297843909aa00644d64295938e00660b88018803b005c295853520de26c200cc3a725d9005e00e82950032005c160852b13f90b0600c82950a72005a00ec2950032007400b804d00920b049f9804d008e148c44f851113090b0614a80190a6a005a00ec0170a7228c200cc295003252d44ed4019803252d44c44019852a005c02680470032144c44f851d0a66278a00cc019296a271a00cc295002e0134024801913c614ec9f989ac8033011c02481df2ab5005e023804d08e2006400b801b003a26044bc82c112d20bac4b282f70ea62dba17bc047009a11c44ad8047009a11c4a11895f0d7e1a94314860f2b3e24d487f88c7071a5372175c047009a11c44c080490a6e4fcc4af42c1808e01342388981056714c4296895f27d2) (q (ReplayFast.packedGroup 6 0x14c185832b214235343e2829e80a7013c6838137199e04f465781431afa05146d3813318ba033a027c04f0366333c09a8183195d013e057805700be15b4674804f1afa051c09f81391b4e32bc6678d29037212dc2658c8d1b3a00862348020809f33a41378caf026a333c0a08da701d6014c027856f0ada0b5c438875705cf023416ec1b919190b5e37d8db300be01742b585690b7509be057805700a6013c099856f0ada065c637808705ba09bc66780ed05ad09be0cb8c6f037232348ca88d91ac609bc69842dd80ae017414f87c30ef60b7214fc56f0ad20b6c17c829e85bb065c9d18c6e815f02bc6678135195e015c029804f0ade15b40c1819719d231bc076808705af1d5c3bb80a4857b021c8cc93a6856b021c156c19718dd0aae0c18ce8853f080469840af8616015c02e856f0ad606cc0dc8ce9191a023414f8d4d042e1e24057429f837232341958d7d027e32bc0cb8c6f27363682139c6290c562f5a095c12b17ed07561a881d50765099e31f8229204619ec14f83f7017a0bda0c0c181218105a60b4850883d31b34af141d789de484a0b0c57324e2408c33d89eb078a50920afd21b0401041606a8d3c8207021c06886f0816b02d42ac83eb016a24b409580b503d2040c0828ad117ae476c53a4105825602d40f481032b4214ac62741038206313c2958bd68207040c53a852b1549040e30985791526229c41b8c611142419442487e311521f5c24881030a5651d457889fb02ba07ec4a9896f03ae0f341e58b9105ba0aec12e941f02be263c0b082e72b360c4409f84da8207184c2bc8a93114e20dc63088a120ca21243f188a90fae1244568897f179207ec4a9896f079a0f2c0828267020613c45b282dd04ba507c283898f1072566c188808709b5099e3f182e705760ae45b294491631041608284e3096507a628585110a1a00e462740b584ce514c133871303d202d42bc812b15262e5c532827304b214845c8886116be241c151c52b16c909ce0fd89450faa216c3f182d723de48bc3f9426783d202d40958267172e09cc5cc85110c1a12443878a6523b6254c21b88a70b6216cc2158b5f16ca49c48f88b0b07ea2dfa139cb990a222e5c306895512a212442bc8a930ad21c3c53281fb23b6254c4b788a7114216c42d983cb0fc62d7c365863f24e216a4585843b07ea0b9c5bf810307f22d940c3808f04b61d7a133c26707d607a409582a302ba0aac559827314e90aae0ae85110c26476c21b88a90bd610ac3eb90e1054f0aa45ea42a38256099c288861307d607a42bc8a9323f61c8c45387e3054607ec153922f16310a9e0f4812b07d6099c15185110a6a254c2d890e91fd61a2415b8691132e0d1c37f83a5072e1d52151c5791526184c2888723114e47ec248870f14aa29d490183f50a562ac45478aa509de14041cd90e92b6a423c0ef953b142d09ce28894750eca22ac93b426787d6099c0f48bd722a62d5409584910af22a4c2b4870f156a07ec2958c4f113647343638c1f043313bc896420f84e62a3a0f4c0b5158e514c0f48af1016a2b1c133852b15a2230485c824506fa454c0b782b50eaa407c8ca90e9015a0cfa0f4c0b5158e04ac2bc8a930a422be41338af707d62b448a9816f0c56290487482a902464b843448691000e16c48cb86fe830f1c3c215887a816b04ac2bc8a930ad202d410c81870552290455a82bb0c46149c2908aa5041e2954151885f110607a2151c2bb09221c3c3ba92df0a561b14153427387462ac20f4c2a90576188c552820f14aa0d24286860d03d21f7c2bc85b10b66192494e8ab10c7e1b2c2d489012001083e2b4827310be220c10785b10b66520a107c60d03d31604aae83c9221629d20c3c12b016a061c57c81e90a422bc20f4c187041e04ac05a818715f2086452081e91936026c2948adc83d3183409584910af22a4c2b4870f0a422bc40f48abf227252943ff87fd15ba218c8eb827515ea0e8c56841e9892215e4549870f03d2083e2958ad083d3026c4f58add15ea51dc44392d0830f04ac10c860d016a15e45498569057607a455a87130c46149ca9b820f03ee0a8c1a482df14aa14843578aa50a1a1244a1d8273106a220c25a920b096609d41e48a8f09be29d414b8067030d0a8e15d860d09221c3c2908aa5054629541c783b1101a202c43183f5240609d4153ca8f15620e8c53a42a38c1a15a4139888304ea29d44f58ab10b66317a139c4910e1e1dd42958a75013627ac54786c31561083e09580b503d22ad415d82190c1a0d8c2bc8a9304e60b9c917820f14aa14842c28aa510ce143441d852b2b2a29d404d8a8e84e718343f287810b0616c42d98ab124e2118c52a420f895a12ac153852704e6188c39980ad041d07a615d812b043218341b184910af22a4c0fd899502e657843b487d50b6e16cc2dc835110b620dc3f18c6520760b9c25684ab054e0a8c06181e913f6272c49742a78a46048c7c542a38af2083c28a90490ea9083e1c58527041e09cc000928884e73ee48368f88841f083c15a8f74843302d42bc8a9309f62bdc559886d18b6289c51181730c46149c2d882192bc20d1c29086af0e6631341d283c2843305cc12e82bb092215a438782a3054e09cc3508385079a0f2c3f287df03d21f5c8328775020a20e489c8371097211fc0af877b0f9608643ae4273854e) (ReplayFast.packedGroup 6 0x341a035cce91b4201ac6d384150a9602040dc8c8d08ca1d62040cce91b4201ac6d3854b082a01646b180d7006e013c6838081038a32341458465011a32bc0588d290f0a12dc38b408180be358a035c0591ac600dc62e814f015e341c05c8ce900d632bc06780808173368401b856d01f2347c0df8283096e32346ce93c3252a1382035c0af1a0e01646b180b9011a01aa05cc0eb015e341c0178421029e368401b804f0ade15b40668c8d00ae1ec43ab8045008636746a69591104a02e465440cd85163682057cda1006e15bc2b6856b036606e46748c8d08e600fc0468d9d07820a0c3c180e701e21d6c0178cae81030ebc6be406b991a071402fc3ad1b290166035808100b212dc6838da11b4e155c20a80d51b4e042c683405980be323401f80371a5232bc017806b1a0e36840408da70aae105406a80591afa013c94c804f27de1dbc6d98239046634c46508d4c80bf01ac68380591afa0a1402f408180d6341c02c8d7d1b4200dc62e814f084202bc6d982531a32020464680e118de03342f88130819b15b425b84cb1b3a336494a93c2815f053c06a8037009e15bc2b68241082e02bc698824b007a2eac0708c8d18de00fc0169293010a08343ab80e7026102be12080370062083468f8d2919d232bc245812c80d701646be80370ad615a40578da708420dcc025826f1b6622fc1258d4d1a6201ac6948caf05be4a32035c0310ad615a4035820d03fa209a057c0e3029601646be8da10ade15ac0668cdd007a353411682531b6602bc9348870819b15b4211841b1b6636740578871103e4fe202ccda10ada15ac0a6825100b2149425484211b3a033468381b319d211cc16e40cd84a214942028da71b42155c06a817a80b3368407180dd01c2341c6468c6f010a013c2374037809e00dc6d380591a9a049c0a680cd1b3205241168235046236cc6b1808101c603740708da11a0e3234637855711f5052601b8da7029210546d04149861615bc2b580591a9a085c2b4812702921f3c42c87cd195e00bc0668d99029a010c027876d01860e642dd8db28293049c02c8d4d061615bc2b5856901e2428494782db1a6208bc92940cd824e01646a68149195e03c4066822f251e34c20a4c0371b4e104402c8d4d061615bc2b5809110361f3410d412780b2353401b8da7061615bc2b58d7d0466085c3e48815024e32bc0a48d99039b104404841499afa01646a68233061615bc2b582170f921f040938caf025a34c48f580371b4e1f3c42c80af155a36ca096c56f0ad20b7c1004127806e369c6be830b0ade15ac02c8d4d0466085c3e78859015e36cc62e80cd1b32428463186cf02390336185856f0ad601646a682170f9220543de8043006e369c027856d0ad200cc208876107a612946d6819b034a341c0668c6e815f15ac2b48241083216ea02cc32b1afa0ccc01b8da70616013c2b5856900b236cc12084190b7621643fb835305b6428465782df114a34c2048c56d0ad212ac1e94059866a36541958d7d053e05240968da100b2133c24b8d9d015e032c0688c8d012231ba02cc0371b4e05240938da1082a12dc02c8249066a36541958d7d06720ccc62e856f0ada15ac2b484390aee42842c38caf1a620b7c10087bf103e0f9c6ce83ab136e038c683414980b20cac6be833906660c2c0278c5d0ade15a40a485770aba161c8508d31195e0b7c10087c10fe20d4a0a4c339066631743438149015e367420f89168293368406a80cb05ba341a057c0371b4e102c0228059065635f4027856f0ad202bc6cc8ca118c634c48508031195e1dac16f8cde815f00dc6d3840b008a0c2c027856d0ad200cc9b380630fea20741e984ab06a613646574059865635f411c8d31015e317411e8d6319423664343805906720ccc01b8da70e0208546ce81eb0492229410481490b9e15b42b48d19007a368464680e308c2341c2ab8ca6806f00dc0e682c11a9a0cac6be91eb04724bd469842c1839a08cc11a82459afa1bec6d941cd806e32bc017814f0616013c2b7856b039a353402182170f7a1ec41228d07025e0b0464680c70ec2101427c8543009e53ea160c245061615bc2b581cd1a9a085c3de87c9008600dc657802f0ada06fc67480eb0eb6021c63781bf1a0e32bc017804f035e11246cc8da101aa103c3b04245861615bc2b581cd1a9a085c3e48043006e32bc017856d036633a407582e70eb5073619583351afa36540e68d07036633a40a7856d0ad60ea46b180e3048a2edc0dc8d9d1b4211cc646429f8752358a137c245009508362658d9d008a013c035840d2769073619a8d95065604e61d58d7c826703546d040af98ba08cc12082391a9a36cc698833306720732035c56d0ad612dc2658d9d081a0f9a02ec231046a358c1b98db280a715b42b483d4806f428403580531afa0c2c027856f0ad60b6c01b8d4d060e085a01bc05318c601ac02e8d0701e2066c62e833903d615741608197098e127c63781b9078a323401b8d9c80d7014c6be814f18ba08b411e8233048208e46b18d4d1b6634c41998339214210941798da1007a2eac26380e120d232340358c6f0a8608346ce405d80a635f4185856f0ad601743de82171a9a0cd402fc3ab1b29017602787b11b42015e06a859a80a70ca419592732141013e2b7856b00ba013c683813d028604dc6578d7d199e))))) (q (q (q (ReplayFast.packedGroup 6 0x153c02e8c6f00b203540108d99006e369c0078ccf0082013c62e818f01e636b40ec8c9f0f6a12dc60c81150ac635f437a8cd51b6501766d080531a0e01640108d9900be064c6d68555006e369c0c58caf001e333c07480d5009e14243d887b30f6e1e643e0883126464d3425b805d1b3a00fe1de91ad08b61c2493c80611b66498437d803e80bf01646d0800f199e32340318caf01d2017c0428c6f032636b40078ccf01d2014c6838c8d1b4200846cc80371b4e108402785090f62207c3cc9323096e02040358d9c81031024040406b9e9a46b2031c0531a0e3684027818b031e31bc6d68169275501666d0800f199e33a40768059191a023402f405980a6341c0078ccf19d2368406a80211b32013c2f185e900d6021c63780630f4e01642aa939f0a124dc425b87b10f8e01746ce91ad08b613f42a092d501ed01766d080531a0e013c06a80211b3200dc6d38421001e333c020811f045a01744658d6302b60a14140830c80b3008402c8d9880d7003c66780ed008215bc2b6875b00c71ecc0298d071b42013c02b40539b42003c66780410ade15b40318ce901da014c637802d0579014e0298197195d014e0108d99006e369c0cf8dad08420e740318ce9089601ac0108d99006e369c2108da1001e333c44080530f46367440283bd120214f422d93972132131426482b10b860884148406b80423664210800f199e12dc484855f097e36741de890120624e240bf40638042366401b8da70842003c6678063096e24242ad84bf1b3a24048d68621030a4922031c00f199e060c65780e9005e01042b7856d11021e6c3ad818518de02140da8c8c80a715b42b58378806f00dc6838da100a632bc0078ccf00c603b415540639b4200dc6838053195e01ac0318183056a33a2035c00f0976333a031c00f199e01042b7856d0ee21e6c3ad802d0559017e06580211b32003c6678041009e15bc2b6875b00be1e6c22d84610236367425b91ac80bf15bc2b6918680a7003c2c98cce806f368420a800f199e155c01b8caf0976014a02cc4491b59014e0078ccf11021e8c027892a806f36842ab80d5082a00846cc800f199e013c0ec87b1103e00dc6ce870908b646b425b939f0bde016467440378ada15ac25e83e6804315b42b48021006e369c20883d0807f35f40968d30806f00842b68569006e36cc20983d0806f1bd46db4021807e008468381330066207401b8da7001e333c020804f00c6014c02e8d6280a7003c6678041009e20740198063045a00dc6d3806b195e055440a8da100a632345d584251b660dfc02f4053806e369c0358caf02aa205c3bd8813103e00cc0408d9d00a603849d58c6e810315b42b5809480d700cc40e80371b4e204c3cc881f001e333c020804f0ade15b42b580e90eae0204031806b00ba32346b1808518de03840488d7d052a368420e8d9d012b11841f24091801e333c11984571a9a09fc6ca4081804204cc683406b801e333c020804f00c601746b1806b050a3652035c00f199e4d3418a805f8502353202ec23d047e091201bc0211a0e20743cb800f199e00dc65780e90956507202cc18b18dd00de40980211a0e016467480211a0e2054420804f006e063c6d6855322c901663cc800f06ea333a01bc8130066003c66780410ade15b42528dad031e33a40768757010e06946374021902600cc01b80591b4e12ac0108cae80b300fc40e88130066003c6678041009e15bc2b680590186038c06d80df00c6358c6468c6f00ba08f411b80851a9a35f46988757012e03a465740599b42056401f8813103e00cc0078ccf00a64f346ce4053903a206c0078ccf0082013c2b58569083a2edc11680630196035c6468d631a3207f46d9403f881e368201bc81d0f2e003c667803724ce32ba01bc813006600860078ccf008215bc2b68197030631bc674808701da1d5a007c04f0ada15a401b80591b32017c0078caf01e234a425b80211b3a0a0c6d3841100a60f4c40a884109ca151401f4053801e32bc0788037004236741418da700be01646cc84a5007f066c6d6402180be00dc0078caf0372323469484b7036633a402c8d990ada101c01080c50559003e02f81b319d201646cc80330ade15b407581b9191a00fc04687570eb6204c3c181cd1b4e014c2568dad0ab6003c484841d1b424ef46ce400f80b236642b6803300be06cc67480eb0372323401f856f011a1d5c40981cd1b4e003c414856b096e132c16c8d9c80bf017c683854f1b41017e01b808119d207046ca806b195e34a405c84b700be3672035c08119d206fc64680591b3201ac6d384111a0e013c04888150f6653ea040c0591b3201ac6d384111a0e020465784ab01224a0404a408180b236640358da7082200dc027856b1a5212dc0578c8d038a365404080b9806e34a46838c5d21421acc30582ed027102be01b8d29096e01646cc806b1b4e10446838033009e31742b7856d0ad200fc06390a105b61acc0108d9d09a2133c30582f305da34c46be823902bd02062748d9d107e207c2a8406b829e00dc035838119d2341c02c8d99009e02046ce959108b607940608c8c8103013c2b6856b080e368402b845f269e1ec2035c0591b3215b42b58569096e132c6ce84071042154202fc0591b32101c2b585511022341c0df8c8d08d20a7202cc0591ac601ac0d981c100be) (ReplayFast.packedGroup 6 0x3f0c8be8021000e035c11e909d2782105c7eb8aad1fcd002e7ef80031dce001475780e9026a3cf40058fe50a121ec43d987990f1e22043a184b71ae6014a005c00b1dfe3cf40c98e271fbe000c77380051d5e04d42a7805704da1ec47318799038622049a68fd3096e0c3c006400b800a05740d7800502ba06ac79e8fdf01aa000c773800b096e153c9cf400b800a3abc0018ee71b7a35cc005947f1efa0b6c02a917c8017000c7738f3d1f860eac005400d9ae63f0a004d3ab006d00167ef800503363f940018ee700123bfc076800509fa065c0818e268013060c002cf3d00d63cf40048005002e12dc02580031dce04dc006401782aa000c773813709f2101420e8fd91fbe117c38440099e7a012c0018ee7026e07643d887b30f322eb400b93710012046200bc005002e12dc0018ee7097e3f640128f3d026e012c0ec87b70082007c9d980031dce01046de801b1fce09043f78fc31f02195c9474025805a389c0d28562803f006c7f384171fbd006e18580031dce1bec83f801a802f000c7738f3d026e012c006c1d90f662eb43d88799273e4c8c004ceff0012062c0528e2680170c4c7e985751f29001600186dd1fc63cf40018ee7026e00342698eff031e062c7f285a51c4d000e002800b2312020400180348023012c79e40058102000c046800b1e7a053c0028d2902623abc073804b26d100160408003000a13d401a4005810202340058f3d1b7a001419586fb009a1bcc1ab8f951fce030c02e90a1008608d47ec8eaf081a00bc37040058d9e0204001800b1e7a3f0c0a183af1f46001435986b121423abc025810d26d245f40758cf303823bfa002c14f00163cf419183bb1fbe398c713808508dd000e0058f3d00d60234008800b1e7a02447f1814f000641a494484f919ae101421084251fb23f5c7ef8fe7008a00cc06a80af1a3e017c77f8ce103ca08fc11a8058800702447f1808d0022002c79e803f00061bec9288fc31fae3f7c0a1840f0e11000e0488fe300163cf4025803f002e10740a78fe718ce02548508eaf005e04f40ec87b10f661ed46208bad0f1e04a400f83bd1fae104c9d9805b000600140288f951fbe4e9c083832b1c4e45f412188ca803f0234008939721de089c04180bf0162398a00bc14f011a002c79e8dbd1a52347c098959107fe3abc77f8025003e03ec07e85f10c7a1b2c37192fd18d24aa400b909722f900fe0058f3d01223f8c0088fd91fbe102401f805f0e1100fe7ec8409007d02561208235012900fe0058f3d0096053c27a86cf015e1bec3778fc302860ebc0ec8fa30f6234641dd8c41007e389a057c00b1e7a319c8508eaf027a07643da8fe718ce4284757802f196a016c04acfc306563e52048c00b1e7a051426f808d00220254a6f80971fb2102c2fd8845106202447ef4097a35a4094818925125ee1b8a04acd2923ce428201fc011007d02360058f3d011a3f8c2a684b700223f7c0a280d510dd024606a8484811b002c79e809100d60232048c12f00bd02367ef84cb1fb21024008800b0e123cf202fc14f00163cf46de8143027a3f0c0678eae8023023402f80110a46002c0d7405f80223abc22d800b1e7a017c040808d1dfe06ac0758fdf01aa117c23293691fb2398c8d680d929be4a2466b408d837e398c2328fde8103002c0358f3c80bf002c79e805f00d7153c7ef405f802200d403584cb00bd01ae366845b29be017c4809099206246e2031c0d5082a042a008c0f11b7a4284359801123ce34a4366870105f6133c02f4011a142116c6de801100bf3f6422f8fde8023132c9cb9591078a17fa005c1b31dfe002c7f181b900a2398c04680111d5e00bc0a0805f1fbe152c20a80cb08ca48840cf87850f16389c3b78833059e08b424482a50c8e2e2c7d1405f9dfe3abc0758fe5243a13f49e740118372398c0cb88f08017077c0d98eff0022132c7ec84b71fbe102422f81b91cc6032c9de800b0f06215c5d6853d1fca067c9d18e268063067c71340118022052c09881b90daa0774018804fa96a2672018d289062d00460d98eff009e389c0788eaf029636f40dc812900a2398c062805f24421e140188fc30de61b9c008405f88b611a4ac88fd8809f03f40d98eff037206ec09481791cc63f4c0cf8fe50a0613f4392925b1fbd00c60178347027e00c43b7840509f100c67e18233047a090411c804f1f2a3e8c7f38f8100623f5a02ec41d0df61b9c35b832b064e0f149e340599cc63e541408fa2809f3f0c11c804f1f010156125941903da18e422340539dce3cf47e1814306920462027cfc3046609047ca8ca11fcd012e06a8fde807f4e647314037836a398a018c0e70b0e0f241258dbd01c60dcc7f18411006e3abca6f80311f86055c2de8fd9007e180477384bd044a100a01fc32d0b4100de1b98fe301c6054407880f327223b9c77f8fd91fbe0a0425e80bb1cc500c61b98fe3028e0d1c20880e7003e00940f583c904963abc1ef94df041615e494383d68043092c025400f804236640278c5d0ad615a46d080371b4e014c683800f005e00c4016805502ee32bc6988c6f0d9606946d685090f6a208c2228db30dde047434d400f9b42014c68380d5006e369c0108d99001e333c027856d0a9e016465780e903b21ec43d987b7103e1e643e08831196e4c8c6ce84b7007d01666d080531a0e)) (q (ReplayFast.packedGroup 6 0x52f403b406b819601ac066c3630d6a15e4826905921b21d1454d874f009630e2035c6b5209a4f7c03590d881971ad4826852721b223d43a28b88818b14c404040a5890216dc32540818a421abc01a93df16da020406380a50e9e4362052c0c50c460292062c521209a514c06240c7a09a148461480b5188502065b693df0a4200d430f892d014a514c0638b910cce0202063c521006a4134062c5fd03e102962908af10a4e514c05240818d5a12dc290904d2a3a1c4415d85fd154a312412e856b0d861eec62686110101030e29080a515e102ee2908b9114ba2b145c6942d160502062908aa505521f5c43189452b0e16c42e080810c99027600e809c80bb186c02e83ab075e3e8205cc7130d5e1b342bb409d8a4200e462682a9013a2d12058c2a714e902965628a3903222bb2049c25d0e2218ac23e82a9217e1844442888d0ff61f4c43e876723820daca288429085a0ed416282c323322222044c14f0d3d02063138c4880ef1c94677402b8c220aa436083931b1e18a4a2288b710c642fc20b88b90ece22d48a587d7285a504403b881900560ed4338825f04b60d3c1a680d52a9e1dac5d687c1014a020203bc2a90c2218a4386843d005651143608393069e22dc45a91b50fae218c8a5866d0ce22064a2890bf2a9e03440448cd5250901a60349453172501a6154861105b60d8c38882bb013a012c02986cf078e40d49728bcd1826123434e849d09361984a9b827500521ab44439477090d012e0578b6d002e2db4617852b07d62f3200bc2a9013a097415d87110c221ca43118713016215ac31380770ffe20346458371071a05740258b2316761ab424881a30f762c6435d86c30866191459780170b9201c4132806880970b6c35786230e261b3c049804b19e2177c07f804708a9024e3678795068e1bdc02680f5012602ac97540b185b60aa404e866716a2272c61a40af8d5e0b6c6e0910c813f0d1c002409d8692093204bc4e7013600242414095a8a62dca049c2a9077102461548629116e22e44318767217e53244b9408d876a0ec432680858c9e050c0c683ee8107006439c923f258e220c1da83b1085652cc85f4081840209c203fc16d017a027a03cc39108cd01de308888e80d71d145744063a0561d140f340618d9a0ff202fc62b217d017630d8fc1075a3e6a02dc5610df2158a02cc175016a2a6a02bc2a3171101565808b030a5a2c2a029c057169a01545a4855900a5015e02b906f1651015e02b94b50a522cca02bcb3d00aa15645a4405580aa2e0c5a6405580ae05d402a8059160a188c14d405780aa015c55d4055963e4f7c5a586a500aa22848db817480b30164029c0531679016655d831d00af2d2c0ba903f11420156314902d00aa0e341c88b0500ae2ccc22681810d7e2ca202bc0570a722c4a02bd02d0a6e2ca402a8391160a0e8c46090b9045642f202ac62921be43045a386bf16520154599853907462c4a02ad04b162614cca118b3c80a752d42968b32803f007c33d902304ca09a41698a1680970b44a824049987202d46294045808a2eec2948bae808b14bc2958c04808310d417b403f8716000a01bc6890cc500ce36094c480630e4c18d402f8e320f8a016c395190d00961b187788043026c397401f8742099a00dc2c702c1005e04e80928023077c396400f8d9a13cc03e8125298d003662a80b51875002e19f86890d220dcc37f40098a5a5672002c6cd00e21c02001c0090022002c00186dd0012002c7f180031dce0014757813b1fca067c71380d11fbd00260058fe30012152c7ef400980163f8c0028eaf001a003c2538fe529be000c77384491fbe389c20a801700363bfc00f877b0011007e0058fe300063b9c0028eaf026a1c5a00dc0e9274645343b8401780163f8c7ef80631e79003e0018ee7000a4954757400d80163f8c0018ee7000a3abc0748041001a003c9c18fde801f000c77380051d5e03a409a800d02121e5c423800b1fc60184275400d80163f8c0018ee7097a3f6425b8005012e537a005c0031dce001475780e9026a36ec007800b0a86003479e804b002e4da40ec87b10f661e643c78881269a1d0c24786ad05720d2c96f8fc30fbe1bec171823b1fcd005e005800d1e7a012c2a180031dce00147578135005e01049d98fdf0016003479e804b0a86000c77380051d5e04d420484171fb23f9c0ec87b10f3222049a684b7003500360ef800b80063b9c00f8eff00163f7c0028eaf01d204d40068f3d021249549a5878d0f2612fc62087991fb2107400b8fc30c060c4c7e98f95037a09bc2df8e62803f001475780031dce3f7c005800d1e7a06d473180cb12263f6420e81b71fa603a409a810926961e4c18780171f85003607480d50a9e4da2005cfdf00063b9c0028eaf001601fc2028421083a10947eb8fd9095a128c2578fe5003e22049a684c1001a0c2c7f38fd91fae000c77380051d5e04d46dd800f00423e5417280771f01008609a802f06fe1e3c03b91cd0e85007e7f38fdf00063b9c0028eaf026a00bc3cd879f0f1e003446e88cf00f23e547c08fc303d61d0c16d8640801b035406880311e79002e7ef80031dce001475780e9026a002c48484b702361e7c00b800d2499005e0018ee7000a3abc09a802f0082012437d80071fce035c20b82ee801b0b6c0018ee7000a3abc09a802f0082) (q (ReplayFast.packedGroup 6 0x41940dd8b89283e06fc61781ab038207dc31941c184ba185c0f9898e835706f4450906503762e2415d81ab02ba097416d80e311521f5c61c82a928a200e40508161002e50fa0ddc0e9037a229c3f186a728922cec15c8349245e0e140fb8c2f037603a461c8a9b0d4e0b6c3338c3529962f2a0ddca9b0376512459d41bf83f60974a0f8cb9131d06f681f80e8837703a435382b9069248bc1c281f70f5d06e615c94be836b2e2407480730d4a06d461781b728c20b1c1ab85b10512044c4a641b797122cec89c8a9a836b03a42e58a9b28c24f7459d41b3808a309416a8c0c835709741b8419f8d3a127c9f2907883371c2c8ec4017802e22720cbc01704e5064e00b81e8801b005c0064191802e5742012c0170049062e00b8b16830b005c63a4181802e555a0bfc017255905ee00b8c1682f3005c8544177802e2af20b6c01715b505a600b89bc82c3005c3aa415f802e28620adc017145d056600b89d882af005c4ea4155802e31520a8c0171455053e00b8926829b005c4cf414b802e2c220a4c0171671051e00b8b2c828b005c4dd4141802e2d8a09fc017189504f600b8c268277005c4f94139802e27c209bc01716f904d600b894e8267005c4a5412d802e2e1a094c017180d049e00b8c32824b005c5ff411f802e2d0a08ec01715dd046e00b8c468233005c6274115802e2d52088c017171d043600b8c0e8217005c5e34107802e307a081c017173103fe00b8c5881fb005c60d40fb802e2f4a07cc01717ad03de00b8c5a81eb005c55a40f3802e2392078c01711c103b600b8bbc81d3005c61d40e7802e30da071c0170715038600b8af881bf005c57340dd802e28fa06dc0171531036600b8a8c81af005c53940d1802e2a8a067c01714c5033600b8aae8197005c61640c7802e2c82061c01717f102ee00b8bdc8173005c56b40af802e2a02053c01716e1025600b8ba4811f005c4cd406b82e250da034c2d1257d016615d870b116a22cc89887630bb5012e12b921280831d2c8804021948a005c01080411496294c2889479149100860258a550082292c0358a472846292429c8a430746293c0eb8059114240b486f838d0182544c87b81e303c200842388cdd08d5016600b8a5300d20164528406b80962954035853b1485016602c952680d7012c52a8537294e2922034c0410ab2292a025c0410e8e292a020cb830082291c0259511149101663528a44809714b452a404194aa012c0208a54809714b452440418a76529c521403f89e200fc8f38038807f18e430e803f0dde197a01fc6390c3a145c01f86fb0cbd00fe30e95370d9e1bfc144814f089e010431a4039802e00fa013d0310e05008627683ed2b0606e426a401d965e14a459d401796da007400b8521209a0a4a00ec017209a008400e892d152d007600e8017209a0084a298a5b002e41342908a9127be28dc013853314d5009e00b904d0722009ca2290df149243cc54a4027802e14848268391152201ac45a88b322961fec8c78c8b011e026c52486c10cd2163c8f94021803a005c01093df0a42009c4968aa0804f148401a8a390922009c05c80670a4200d452583930d825114459854728a62972013c52114721ab42489453056e148452e83910cfe1af43608a9f003e292a010c52d003b005c0358a8f003a0f7400b806b151e0074357904d00b241643ca8020803b005c52a8017209a2a6c0358a8f15061244387945314ca0e3c00e8ab10ad61b140138a750c8a03049ef8a410d5a22441a4920327fe20241d887fd2226084415082590531009e00b8521154a41342958a9a803b1484552904d15360e8c2958a74802f4f7c00e802716da02541b1904d0a421c6c01a849915b21ad449680af17fa005c82c4027803a009c826852d00e5009e00e852100690076a29852100d646743a7852727be00e4013801d00961d1405d904d012d012e01c93df28a6149c00e804b285a4134290852d012e2c02025d04d0a422b142968ac2804f01ac8ce803928a64f7c293874f0e8a188c290804b00d209741c89239004e030c0658b410d5a146a013d04d0a5a3014067802680d3413429080a71719012e8ce874f00d600e4a298527209a14840258069170a2dec5c6809b013b14ac5b040698e9e1d14290839100f24abc938801f0742044437a85c7181a0cdc1bb404ba7be46743a7806b007241342908aed0a5a2b9201cc6af20b2514c9ef874f0e8a413401c8af7172e012461c8c1d0d5a1e54248804b00422d4a025c711209a012457b852122721ff49018342804301c401040398d5e4164a2993df0e8a41342908039182230245bf8add016a012a01cd3df0e8a1abc82c94530a4e14840388039018e2e44578809d0f2a008201cd3df0e8a413401c93df0e8a1abc82c9453209a02d4295806915a2012c5b240698e8a149c9ef86af20b201a405a84910e1e0aa43089453209a297c04d80cd0d5a012c5858b5f0ad6189c3629203239a221c14640cd958e2afc57a825d2272189c10e4069816a188c03480808197188c8268521184a30a40c88b8080732ba401c80cd0195033e8268c6b1872026c1d18b37100630c2033c3a121ca088c033816d017a418a062c09121bd020605a8af280d702040628529209a01ac9ef803916da2ba201cc527209a514c8ce80390e8a30e454d8c2f17122184a178173186a) (ReplayFast.packedGroup 6 0x6563a980108313197400841818cb200420b3c655002104fe31c8010824718dc00840fd8c3a004207dc619002103de2ea801081cf174c00840bd8c8e407a04ec665002101d632f801080c7024497340598d4e0162022c5430be501063a586088023010400883eb1745010602280110082018c3a58bfc80c70104008913f17f9010629c804080c3077c0eb4045808a41bc0208011006a14b45fe4045808a01840318011174614ac0204061808a010427d83c2808b004401a4041a96a0044039401f82e20182008c01f0082004428985430d4a52d45c1804518720e4438f88a1205a14cc86f8bbb255e0e8c1e1404580222e0ca5a83c3092200445c1801f0082144c352870b0a5a1c7c453852b17aa0e8c04d83cf18ad007e34780450022007c5c280630139007e022801f02ba43e2024c48f25bd011600f815d0082004428985430d4a058438f8003114e22843478045205a00442a191fb0786478487486890d221a74024852d0a662cdc5dd87e707464aba024c0110a86058402086a50e1630e45a98af70922480c0388005255e135c37e83f100ea0952022c1ad0021007e34780410022144c2a186a5003e2e1438f88a1205a011461c94ab0a6651245dd8b3707461f9c62b40458022018c8378044803f010400885130d4a007c38f88a1109214ac8a1852d084e059c87b8bd4803f00442948b7b0a5a41bc5cb4011803e1d1c00880410d4a012405e80e70a3222bca7e94e701ee14ec5b083912862224c5e740f780822dec1c8889328623052073c04103be0fac07380f7152e2eec13c9449170903de02085110a722ebca248b61292a0db2073c5370a762eea05ec01f0092077c0208617017a22bc54b853703ae2a2a05ec01f28f2010430b801f00922a5c02086170a7229c2024c747009251e461c40498e8e02f427d8048817b048c00881df0ac6077c001819528f501263a381230432039c01f4011a8f2010407b851103be004402480bd02462e5c4218219183902f602085110d4a14e429b94e9036e2d845bd88a100961162024c041160e2d4c1c885390a6e06dc58a8b2b11420e8c81680bc802303dc0248b530a72004458a40bda1be2d3a024c16f008203dc288839b21d2424c15b80fb0246012457b80bd0692148c7e740fb87261b044b540f780821a9461c8b37152e0104a748b85006600445dd401fa96a007c031906f0365007e07d8b8d01ee01046268189190a222c5a088a1205a437c62293d7187e46ac0ae940b003e52aa07dc04101f6309407e8c4d02c2000c1c18aed03de51245a040fd81ee010407d8c251116229c1cf944916821244020920115da066c31d8c4481f70d8c34740f780821444a5a8c2481cf1b64a2f8bd480cf077c1d080668083071407380fd030203ec29c852b01ee010409f4181839a071403180f70302086407e41cd80c603dc0e2818101fa13bc00b91bc838b544407ec1c501ee03f429d83eb01f507163a394b5027e03f429480e683870b2418040bda1d21a4434481df0a024754ada87190432190435b81c7017a4bbc01441c182220e4408c4067858e032409786db21ca019c1238355039e137426b80b7176d06fe0aa80f503f60382036c55900da1a9453f860f0352511445987630e42142c0df806d0d4a070452c802d02ba50dc039860f0352511445987630e4206fc03686a50382296427e802c837f01b435386a5146901b60d483930ab250440e18a3d037e01b20e1c55903520e4ca0894e914c207060ef816f0706148c0d741bfa2961f8c2ac81a907265044a748a610d8244cc15c922f042207dc13582b3152e25ac53f41a98ab21d1c02b874703520da4008803f14ea086429a8a8e83531d1c2ac8ab30c1e077c532803915061a9423d88a910c60864547848f0bba00843678c6706ae0b1c1d085b110e60cf432682290c4e2ac20cfc98306ba067a02bc19115050026004805682c7144c2878072810f3d841278195034e06a43298ec31c6603ac04388890ef61ddc3c887a50606058c16d81bd86c600e20dbc511111506d688b8874825314b429881288357218c3eb82a90bd61794215843128a242fc89190ce81df1bac19240a187265042036c8a7116a1c742ec9584807f00fc0368753185203a40d58ae900e61a949148513114e228441b906501422cec163835701de0e3485b8c092b2a482c1e481010b1a324a077c1ab15d201cc074803f00da1d4c6148513037a2e2491488a120ca028459d8357114e20dc3528a9b29c619f40778c2f0b1a38a40dd40ef837a2e240748073007e06ac5748a9b29c60b0c33e806d0ea630a491488a120ca4704077825d0c2e144c45480a116760d5c16387d70f0227744f081b703ee0dec0e8810113ca137c0da41b78c2e1a9413b959b0b0a021c9d183cb233102860de830b036d00fe0de8b89007e2cec15f807701d22a6ca718072807f01b40d58ae901d2000c31c82c706ae319c4da85b1185e11444a683c9034e00fa036c0e9037a2e240d58ae9187201cc3528a9b27ba09741548b3b00da0b1c0fb80a106ae0742050c1ab15d203a40de8b89187201cc3528a9b27ba2cec0df8c35055211ec45487d704ba51440508607003506fe07481bd171206ac5748c3900e61a940c88a9b27ba2cec38a8bca837b530c0d5c1ab153506ee35885cb118506ae07481bd1152229c45087d70fc6)))) (q (q (ReplayFast.packedGroup 6 0xaa494490690942001a02dc183043d015e1d1822a800705840014051a9a20d0201bc0710005002e0248038800b00e4a2482a9000e02f48ca8039073614041be816f21d21a2405e8005006e002c09881f3038d004e3a381df28f2014401c804900621a94009805b14ca2e245bf82a90a6a001c5b280bd00ad016eadc88a1205a1bb429b944515fd004e291801300ee14447b283ab00b63f3a009c6a51ff2144401f862929d2004c0104051a8f200e402481df231213dc3a38543007a009402880f5007e0aa40468057a8960e04a83405180a2015606c853701b5014631480250552547c0418148807b150c08180cf026604d40a5862902da0244ac2403180a2150c018803d14b10146033805500e600c45b9853716cd00f649d8b73126e510c0318afc8063014423a839100ae008401889330542228401e405780ce015453b853700e50146028944300ce01541f595f280ab146483881710a0a127410a405195060aa402483bf101222141d883b500a201542918ff880ab0aa44d189a70c1e017c1f58ba680a30aa41df8809076a074c1d8888504ba268c4d3860f28f201cc02886730e4222848328187238254f402040518552183c0b2404980ae01441d3838d0d660e6c1d0806b02c2012404386b3000601543528afd14b201bc0024055800650440be8054810f29945b980030d4a027c18f404987360e9c03583a100ae1c2c028838d010e29945b98b0b16fe2e4435292150d8e123c289831f10a622a44508049068e1f5c08080ad0bce178c4a286d10ee902b635282a90a9e3432043c0ad0d4a00d42988b6680d70e9c249801700d6021a056c6290c1e46d4a0886bf15fd021e1d38051073601842498085810a0fac04385390e4d021e5ac86e516c902160c88b7280af01441d3838d0d66015c1cd83a1019e052c30882a90d824b9c6c788b90b621d9c042808702c2075c0c981d3076d021e1cd80570c52033c1c683a102964b9c45b8863217e184415486c11b1e16c43598007050e0864366819302221bf41ae847d07c2247c0a0408580a20e6c1d38057026e02142988110810b0e6c02883a700ae033c1c683a102964b9c09a81330a860242036c5370259015e1cd810280a30e9c1c6805700da05841d08085000e02f413f828500a2034c07880f502a2046408a80930006169c07c81d30aae11c404380ad05ea2eda078c0eb24d603c2079c10f142503c6314951f031503ae068847d24d6035a069c0eb0c52034c01086c125ce0afc45b8863246e193a075c0f502a2046408a80930c2244e407c87ff10c6193c32886270b621b8c07f40d38c5218443278739110502161d3806d00ae0214a5382a901ea034429680da810b52d415480d101ae14ac06d406d80da0aa40368057074e0e34042854328f20fac01f808d82a2056c0cb80f904ba1844388842b10fa2024442808c810b01b42a18057071a021406980838c520974308808281a718a412e92d507420522042c62904ba184428c81710a0a109c91d406d81a6015c1d380f500da03cc0788543071a1b0497382bf116e22e443187670c5248dc1da83b1010a363a036c0f507420084314838d25aa0964016815d25ce22d48a582bf0d82077c0368211051e0c8408b81c880db0a84aa480d70a76075c06c4057874e0e3407582a100ae18a400983a100424b9c4598763020a00f6010886500da05d40ef81130c421e54102949b007904161c683a701d6015c314801307420084642802d0a1605fc0ae943680af0e341d0805705522a0c0d485131549015e154860f0e4222b43b388a120ca22a443186b31506008402b81a9222610bc0018aa50bce2a3c366800500021bf41a385b10766153c32540eb874e0e3435980eb020a2a0c02b81a908f6000c55288ad0742144c3b38021076210bc1a38005151d04161d380eb071a0efc12e88090212001c001827b04fe0a141d08051020a21d410988a10ce20b0c15f9065065e0dbc0fb83b50762086c6c181a71f32264c73d4105820a1a94a7185130a220cbc15b82bf168a00fc0fb81f5056504161df88851012183c4d18b23076a0ec49ee834f069a0d1c3518bf7143e2fec313864d020a193a084c38d077e2214404860f02c204240c889a713460ed41d8816580be0fac020405f828618ac02f91fd031a0412084c38d04260afc0c8845c81d718a41c6801301a600c631480130c1e1b0497382bf1b1e22dc45a88b31172218c8a587630ece193caa780eb1192239c01883b507620d3c08240eba5ce22cc3b1847a81a70e8401040a5aa3e047a024c6a5256646bc9054043a0ca444c13082630bce1784aaf888510121fac15f838f0e160d2482f81d5037248bc17083b101a603ac11b81650f521eb43d587910f861f7408481ff055e01240529245213a010c18c421b915a1d9c450906506d60ec415b8c7e804f0ef49c48026802313c400841bb8376004210bc5f70021015e32380568163191c05840178c8e005a0c9c647032506463238190842b191c220420d87e60042105c27d00210806144801083fb14fc00841fb899a00420f9c6471a2d07c64da801083db0bc400841eb8c6600420f4c3670021079e4bb801083cb156400841e385d600420f0d49d002107662e68010839f446c00841cda15e00420e2c58d002106de7fd80108367172c00841618c8e05820d6c5c50021) (ReplayFast.packedGroup 6 0x484c37586df001605140a98007026e1c64044400b80062e0c0b081df24261b7c37584df002e00640c8947903ae001445c876711661fec45a883d116e218c3eb848f0d7e130c0a9800701121c640364007802e000c5c1801903220584a3c81df03ae001445c8767116e218c3eb88b30ff6054c000800707261f64015400791721d9c45b88630fae22cc3fd8153029e052c0b781cb071a0242002d445029214dc0a340038002005c001800506c60e4401c800b1b92001c00d94450026047a00dc3910002005c00d813902760244068401b86c6004e10c8012800f0e44314801700360094033800702f64304a3c83910002005c0ab81590122036a012c001002e04e409d80d1018a046a003c3910c52019c0bd90c1116e22cc45c87d7223a218c3fd8767000e167c0a9853701b1001e45c876711661fec45b88630fae057c0a980cc800b005c0008b830032001401c8111007a51e4033812d0a6e04da002c05f28920e6c85e802d056e001435680d1004251e4a2286c10726371c06d4003802e2e0c07a80030206017c00240039706000400b811928f200fc07a82a906c600e41f5808d004a019c01840019706005c2a181610092000c0208001000d010600b8b830a8605840208363009200e400580f50552479c012811511c6169a024c0170092012c2a18178809701041c883631706150c0b080170016030473380f301d63fca024d4a700820e441b18b830a86058400b85330092002c28e8ff8809322ec06b40419706005c02081030a86058406780390092220c8168531288a04dc0a58693012d012630882a904ea0fac0a040419706150c0b0801700be42f434e800501ea14b497280da806305a407c81070a6a00fa016c00501b900ae09a81330122033a00cc0170032025401580bb005a14bc01a402d812a00ac05d947900e61d1c018402b805641bc092402b805614cc01a402ba8f200aa00cc017003202e45c18125005a077c02080bb0096030c057942d00f2031ca2480a6808300b4a3c8073002e2e0c018c537024900b65c181610032005c00280ae8033005c02f80a7005a02545c18125072218a405782a90c22097439c8019247e220c1d883b50c9e529c0a1841700e614b4384402d802e02bc016805f014e097430882a9029a023c21592c7024a1d1c01a809303460e3c06180a9018d00ae29c8072802f005c0188539005656e4450902d00625114024805f002e52d402080568063012402f802b2b72228483280170c562e0ca5a803f00620644295803b25c216c42498b9118ce162a018cb830092017c01595b91152218c00b860f006200d488782748093005c5c194b5009200fc035806300922e0ca5a803f00d6018400b8535068a2f7a035d4b51706012401f806b002d01865c18049296a00fc00b806100d7064429580050075018600b94b51706012401f806100c714ac01a4061805656e445387e300922e0c56c8b23245e07dca5a803f016a2fdc0ef87e117f6066c90b81d717bd015e37684750041012600b802b2b722284816853b288a52d40248539164a2e0c010800500c20582024c5390083512429d804116ea0d1404b4041ab7214ec45488630c56183c1c887f9112614cc12c81f918460d14601403b83522a92015c01717061a94353803b0a5600ac0208ac115b211d451a4041806200d2015c05f0d4e1a8c3528b8315b228d40159449156d00ee352802da96a01ca00bd4b51706005c01f86290c1e0fac01695b911522284431902d288a2c3ca2483a116b60e443fc889304b244545dc402d8d4a01ca00bc3eb002e00b402b8041000a06a2016cb83002e00b4450906500ae077c307909300822e9c5b286a5092214440d480b122720cbc58c81f72312137c03189e4805b183c23c8ba6802f01ac02b801702ba05ac01d83eb00de511401688b310962d5a01dc3fb0a86183c02484790a2210dc454836d0356295a00bc06b00ae077c00b947b0742523c29b803a80932d5c23a8a66807729a423a8b58802f01ac02b81df1706005c024803128961a94050806e802f01ac02b81df0a862e0c01c80e3002e06bc04190a10075020e314860f00de51143608393116a46d48a586710d4e553c51988f3012101be010847515f501ae02b816f03be53548fd909303ae14dc3838a6880af183c037850f0e4222848168b8300060584035816f070647ec85e80050042511453a85292172230402b8a8e80d701bc287806b170652d42968c6d170605845b280c100060004041862480df01ac5c1800302c201bc84986b3172200d452e86290a6e1a949708b770b6200048f6406f97060584002806f02de47ec51c8aa50d2e0082037cb83010d01ae037806a810f058401c4083833a0684198406f80de2e0c0b0860f0106143c2968721114e021c54186a50922027c010809b192d027e385956b057e475c10740878c1e2e0c0b0806f0106143c39088a120ca22a443187d70a5a52d412e9139128a07dc0438b230d4a00741d18b5117964b442d8926300a5021e5c181610092021a041c049006a1a940418aa527ba2d14043c09b1129020e30785110d4a14dc64284750722224c0108a8721e62a7a037cb8300de2f2423a8a6c80df2e0c296860f0a1e1c84450906500d629d412e9113163252d41ab80c9133901ae5c181610379018e080837a80bf0124900400781ea)) (q (ReplayFast.packedGroup 6 0x14c89c801100910056000800b001a0654001803f0a1e1ba40d680e703661bd401d871f114e02540498081092200dc0cd803900a5002e0008015032a000c37b81ad01ee06cc37a85b1004e002c06d8057025a19d41c1805880af00040d681270c5a06cc06586150b62547c23b87390292217c163858303ee00c2005c07302c648a4450902d00160e0c02b82c70ae230ac4a68199034e0ba2005c07324522284816816305fe002c02b805983864a840c7805a80af110c02b400b98c615c40fb800a80af01dc59a8d4100a500c600089ff03a20802014c1a505fd009e0008195002f14b400140158002065400186e9035a039c0d986f50b6214b400b801480372b8c5af86a729d214cc39a8b35087e2ee200bc0b3002e006c5718c2b1a722a5200bc0010022005a00dc6bd0c5a46d46a0920c802f00e439240158002037c06580db02e60044096400f8002003c1068015036607a49d780ab03c1005600081ed07da003c10581fa801f003c001800101fa1b3409181ed036e0054090846d013209941f4400f80f601f419b8001086603f4001937d001e240417e885c801f000403e81c503664094013835f0ccd0036000800f001a04fc0f8400d8002017400680690026018c89c87fd0fc6003c0f581f7002e015c91786ad00d5005e0008017001e06cc03f8308802f000400781eb0406019c000813f032a000c00781c501f60f6403f80290a5205ac0728058801f022c02e8569001a01a4007806700d61aa424794a50002005a007c6cd0036022c02e806b0d52003c0328062801f01ac366800d00d21c4489c82bf0ffa003c1c48058801f00040f28003001a01a4295849100be475c007401b8002022c02b86ab001a01a404b805d245e1f7c8329139002f0044031400da96a0032007c1cd00c10036000806d001a07141ed801706b600c400740178002005c033806d03ca000c02c812f001a07ac36d801b0376092c0fe852b00bd01b600b83dd00cd005e0368017000501b6294805880771a8c353803a804b01b4049803c800b000c00280250c4902765c185aa812f2e0c0df403f970600fa00ecb83003902065c1808080ef2e0c03b404597060112004cb83001100365c1800c812b2e0c0954093970602d2048cb830875023e5c18c6c811b2e0ca21408b97060552044cb831645021e5c18b7e810b2e0c5d9408397062b7203ccb83163101d65c18b6480df2e0c597406d97062efa035cb83024901a65c1811480cf2e0c08340639706040a030cb8301fd017e5c180f880bb2e0c07a4059970603a202bcb8301c101565c18ad0809f2e0c563404d970629d2025cb83151d01265c18b9280832e0c609403d97062f3201dcb8315e500de5c18c50806b2e0c56c403397062a0a016cb8316e500ae5c18ba6804b2e0c01b804e801f03f409f820b0139001600081db03ba07a407e813f00e9000e5c1800305b6003c0128119000a04f429c802c804b2e0c0078003000200441ee80350d4a00ac5c88b0314ba0e4c30b803311260092015c0350d4a003c00183dd005653a4010803d0a161444a7e8b3080572e0c01a86a5001e000c1ee8b4500760e3c15f85670a161444a7e803e801f2e0c00180350002012c00783a1039e01049398211009201340158c490076529c90a862f179101360258001001e073c02080490a6e013454f8c2304f2529c5e1404d8096000400781cf0082012429b84010a762a44a538a6c80932e0c6088c0b08022a1a007cb83006a012c35280010022003c6088b7729d22c9a007cb8300020044007803500961a94000804929d214dc0038b3080972e0c025402d87d6042a001cb83000600b4025c119021a14ec08594a7030900b65c1800300020044007802d006a1a94001804929d22c9c2fe8ab880930004024402d800600040e78041005a0126003802a805b0e44337802d0d7a100486f8059147101065c180010022003e5c88b770a6e2e04003c17103c5000e5c180010022000c0e7809b070e003c00384831721003e5c18af115be14e45664007970600d40008003039e026c1c380070d4a04bc1d082bb009201045e48c29001e07ac358884f067605740ec8aaa80930aec1c8940d0d7a308c29c8bc2800f2e0c08c810b0a7204f2001c001002201240258111023e04740bb804d09f605c482080030c62001a026cb83006a1ab436080010022070408894ed0279012e0248001002200d43529511009614e402694e907d62c42026cac503de2c0a025cb8129d22cc2024cb830002004408c8b91168a2bc42d5838f008207ac0fb922f0fbe1f8c83288a7121501065c18c43016a544401f403d8002321420082791622073459f403987420004008803901c600c446180f703120cdc02e403187421bdc1ad804d041602dc10b402d98161cd4575402b970630a4608853507d62f22012cb5d039a2d7a00dc069040d0066104908904ca552200bc00103c9004e0008010801755cc6154007814a0342002d479092a1cfc08e86cd06c1000e085947901d900065c18019002e000c0c8816128f2077c0eb80551706000c00c8191000200140059449000d002e30882a90c520e4439c8a1304ba201c441923b07620ed485f808b028603549dc40079706000c0b081df03ae51e40424005802e000c5c1801903220584a3c81df03ae001445c876711661fec45b88630fae) (q (ReplayFast.packedGroup 5 0x4e6428b3508020082005c0070012007c006800f000a000c0b1800b0a66028a007c3eb0012001c3668389001d003600383dd00130fac0068009001f05e40024009800e54440048005000614b400780130a662b2a009c001000a000c2968007039a2b8c35e862d2b1a01ca007c001000a000c004852d0722001c48887370a6622cc86f800f039a006a007c0010a5a2c3c0e78bb88013000c00683eb00110036a8880068017005c0024007a96a001400181290002004ca5a80050006058c296807311162284816800b000e437c5ba8c03190a073c592400ba96a001400183910089001e2988002800b000400380150032001401f83eb0002003401480032452229c41b86a50a260214905959502020f240e283a119260092002c0010046007401f8005002a006400680030a261a9491488a7106e002c248802700521f8c367812f289200ac0e281eb079207dc97a84b109be01441a388bd001e01d2015c09b0049008e00280150032003400185130d4a48a44538837003a002c01f8491004e00a401140278d660d5ca3083a509be527c8f540238136015200ec005002a41740b880ee8033000ca5a803f0a560fac0154015802a000c00c94b5003900660008027002a00640088001001a000c91488a70fc620dc45086a50a261c2c04880231086123caca804f07ea0f240e280488047000400680030106021c917838f0ce64f748d481f7008607ac04980408033003400180272452228483280150046004c00c40238002001400680032452229c41b86a50a26210c905959502020f240e2802d02de0e0c011802f060a067a016c001000e023c0014027800200340018027000e058a013c00d004e21d40194027806600044509065011244e4008802c802b000400680050006544401f8163004e003c26f86f900e200c40448015013a025401a871f0d3207aa00ac005001a544401f800302c6009c00784df0df201c401880890d9a0194016808d057e0054019403180020734006870b00061a949148491114e20dc25884b30792040414b81c50062014c01b819b23ae17e404040318002024c1ef80bf036d009e00980032a2200fc2958026805314ac0014027801a00ac03c80750d4a4f74026401980de012c89c8086800b0fac0024015836a4af2005c001002a002c00685b1032a000c01f850f003255cc0fb835907924b3c45487810d46184c00086f701ee06cc0c48167030200c416582cd008e079cad4802908a500660008015032a000c005803f001a143c37b81ad01ce03dc0d98189006e00340598721114241940ba8337004e0d94024825d292200f41638019074207440d840278002) (ReplayFast.packedGroup 1 0x207940008011000e002400f8003000a14b40008003000e003c0b1800b039a0034002801314b62c0443a90b50885)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33910 : (runProg 6 (evenMask 217) (s33910,get4 s33910 0) p33910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h47 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33910 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R Z7804 u104 104),(R u1 Z4 1)⟩,⟨Z888,Z4674,Z888,Z888⟩,⟨Z1816,Z5789,Z1816,Z1816⟩,⟨(R u117 Z2747 117),(R Z6698 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1161 87),(R (R Z5155 u86 86) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2047,(R Z6028 u64 64),Z2047,Z2047⟩,⟨(R u121 Z2930 121),Z7042,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,Z4291,Z440,Z440⟩,⟨Z1336,Z5423,Z1336,Z1336⟩,⟨(R Z2342 u111 111),Z6302,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u124 Z3101 124),(R Z7364 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z641 79),Z4552,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1499,Z5559,Z1499,Z1499⟩,⟨Z2581,Z6498,Z2581,Z2581⟩,⟨Z3382,(R (R Z7530 u30 30) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z950 87),Z4714,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1859 68),Z5817,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6825,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨Z1182,(R Z5174 u86 86),Z1182,Z1182⟩,⟨Z2138,(R Z6098 u64 64),Z2138,Z2138⟩,⟨Z2946,(R Z7117 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z523,Z4349,Z523,Z523⟩,⟨Z1367,(R Z5471 u106 106),Z1367,Z1367⟩,⟨(R u102 Z2388 102),Z6336,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7424 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4584 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5712 u106 106),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2648,(R (R Z6545 u30 30) u104 104),Z2648,Z2648⟩,⟨Z3428,(R Z7643 u30 30),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3726,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z5087 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z5841,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2846 117),(R Z6900 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4130 u86 86),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u57 Z1250 57),(R Z5330 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2209,(R Z6166 u64 64),Z2209,Z2209⟩,⟨(R u57 Z3012 57),(R (R Z7162 u64 64) u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4392,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1391,Z5490,Z1391,Z1391⟩,⟨(R u47 (R Z2425 u15 15) 47),Z6386,(R u47 (R Z2425 u15 15) 47),(R u47 (R Z2425 u15 15) 47)⟩,⟨(R Z3261 u111 111),Z7456,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u79 Z743 79),Z4620,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1694 65),Z5732,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2694 124),(R Z6578 u104 104),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3489,(R Z7688 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3776,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),(R Z5111 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1984,Z5954,Z1984,Z1984⟩,⟨Z2907,(R Z6991 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z372 68),(R Z4181 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1309 u30 30),Z5391,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2243,Z6234,Z2243,Z2243⟩,⟨(R u124 Z3085 124),(R Z7242 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z619,Z4521,Z619,Z619⟩,⟨(R Z1441 u96 96),Z5538,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6450,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3327,(R Z7482 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z791 79),Z4647,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1782,(R Z5761 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R Z6650 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3564,(R Z7759 u30 30),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R (R Z7822 u64 64) u104 104),(R u1 Z12 1)⟩,⟨(R Z913 u86 86),Z4688,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1825 4),Z5795,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),(R Z6725 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3829,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1165 87),(R Z5159 u86 86),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2055,Z6046,Z2055,Z2055⟩,⟨(R u121 Z2934 121),Z7070,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4298,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1340,Z5429,Z1340,Z1340⟩,⟨(R Z2347 u111 111),(R Z6310 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3105,(R Z7386 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z682 78),(R Z4560 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1545 78),Z5565,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2602,(R Z6512 u104 104),Z2602,Z2602⟩,⟨Z3388,Z7557,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z961 87),Z4720,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u53 Z1883 53),Z5822,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2808 53),Z6852,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3877,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u32 Z1197 32),(R Z5179 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2150,Z6112,Z2150,Z2150⟩,⟨(R u57 Z2954 57),(R Z7122 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4362,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1373,Z5475,Z1373,Z1373⟩,⟨(R u47 Z2402 47),(R Z6348 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3200,(R Z7433 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z698 78),(R Z4588 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1611 32),Z5717,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2660,(R Z6550 u30 30),Z2660,Z2660⟩,⟨Z3445,(R Z7661 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5094 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1968 102),Z5846,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2878,(R Z6926 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4149 u86 86) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5364,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,Z6178,Z2223,Z2223⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7187 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4402,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1395 32),Z5495,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 Z2458 47),Z6402,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨(R u124 Z3295 124),Z7461,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4626,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R u124 Z2701 124),(R Z6600 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3500,(R Z7706 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3783,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5139 u86 86),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u47 Z1995 47),Z5974,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R Z2911 u104 104),(R Z7010 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4187 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1314 u30 30),Z5396,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2267 u60 60),(R Z6253 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3089 124),(R Z7264 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4528,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1464,(R Z5543 u106 106),Z1464,Z1464⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6462,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,Z7490,Z3341,Z3341⟩⟩,⟨⟨Z833,Z4652,Z833,Z833⟩,⟨Z1790,(R Z5766 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R Z6658 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3570,(R Z7770 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7833 u104 104),(R u65 Z21 65)⟩,⟨Z917,Z4692,Z917,Z917⟩,⟨(R u4 Z1833 4),Z5801,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),Z6749,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3835,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1174 87),(R Z5165 u86 86),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u57 Z2089 57),(R Z6064 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z7078,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4314,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1348,Z5457,Z1348,Z1348⟩,⟨Z2354,Z6320,Z2354,Z2354⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7397 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4567 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1557 32),Z5571,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2610,(R Z6530 u64 64),Z2610,Z2610⟩,⟨Z3415,(R Z7588 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4732,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),Z5828,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2820 53),(R (R Z6873 u64 64) u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3881,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u87 Z1215 87),(R Z5186 u86 86),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2157,(R Z6130 u30 30),Z2157,Z2157⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7139 u104 104),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z543,Z4368,Z543,Z543⟩,⟨Z1378,Z5481,Z1378,Z1378⟩,⟨(R u47 Z2407 47),(R Z6361 u30 30),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3208,Z7442,Z3208,Z3208⟩⟩,⟨⟨(R u78 Z702 78),Z4596,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5723,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2666,(R Z6556 u30 30),Z2666,Z2666⟩,⟨Z3469,Z7671,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3749,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R Z5098 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5856,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2884 u64 64),Z6942,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4161 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),Z5372,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,(R Z6194 u30 30),Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z7200,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4417,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1406 32),Z5502,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2465,Z6418,Z2465,Z2465⟩,⟨(R u124 Z3302 124),Z7470,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4634,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1735 u38 38),Z5746,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2707 124),Z6622,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3527,(R Z7737 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3793,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1097 u30 30),(R Z5144 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5990 u30 30),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2918 57),Z7020,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4258,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,Z5402,Z1320,Z1320⟩,⟨(R u124 Z2276 124),(R Z6270 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3093 124),(R (R Z7282 u64 64) u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4536,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1472 u30 30),(R Z5549 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6478,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,Z7504,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z851 65),Z4665,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,(R Z5770 u106 106),Z1799,Z1799⟩,⟨(R u117 Z2738 117),(R (R Z6670 u64 64) u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3582,(R Z7783 u104 104),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R (R Z7842 u64 64) u104 104),(R u65 Z25 65)⟩,⟨(R Z942 u23 23),Z4703,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1838 4),Z5810,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2780 117),Z6789,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3854,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1178 87),(R Z5170 u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2125 121),(R Z6080 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z7087,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4334,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1362,Z5463,Z1362,Z1362⟩,⟨(R u78 Z2378 78),(R Z6328 u104 104),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7414,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4576 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u79 Z1591 79),Z5586,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2623,(R Z6537 u30 30),Z2623,Z2623⟩,⟨Z3422,(R Z7629 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R Z5081 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5834,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6886,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3886,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 Z1239 57),Z5320,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2194 47),(R Z6146 u104 104),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2981 121),Z7148,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4382 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1387,Z5486,Z1387,Z1387⟩,⟨(R u47 Z2415 47),Z6370,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3233 u64 64),(R Z7448 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4614,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5727,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2679,(R (R Z6566 u30 30) u64 64),Z2679,Z2679⟩,⟨Z3475,Z7678,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1023,(R (R Z5105 u86 86) u106 106),Z1023,Z1023⟩,⟨(R (R u102 Z1976 102) u104 104),Z5868,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2896,(R Z6970 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z361 68),(R Z4169 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1282,(R Z5381 u106 106),Z1282,Z1282⟩,⟨Z2239,(R Z6212 u104 104),Z2239,Z2239⟩,⟨(R u121 Z3040 121),(R Z7232 u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4514 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1429 124),Z5533,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2492,Z6430,Z2492,Z2492⟩,⟨Z3318,(R Z7475 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4643,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u102 Z1744 102),(R Z5753 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2721 53),(R Z6632 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3534,(R (R Z7753 u30 30) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3800,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1102 u30 30),(R (R Z5149 u86 86) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2029 u111 111),(R Z6008 u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2926 57),(R Z7030 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4274 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z5417,Z1328,Z1328⟩,⟨(R Z2290 u106 106),(R Z6290 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3097 124),Z7303,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 Z637 79),Z4548,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1495,Z5554,Z1495,Z1495⟩,⟨Z2560,(R Z6491 u64 64),Z2560,Z2560⟩,⟨Z3373,(R Z7512 u30 30),Z3373,Z3373⟩⟩,⟨⟨Z875,Z4670,Z875,Z875⟩,⟨Z1808,(R Z5781 u106 106),Z1808,Z1808⟩,⟨(R u117 Z2742 117),Z6682,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3589,(R Z7793 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z7806 u104 104),(R u1 Z8 1)⟩,⟨Z899,Z4676,Z899,Z899⟩,⟨Z1817,Z5791,Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R Z6700 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,Z3826,Z175,Z175⟩,⟨(R u87 Z1162 87),(R (R Z5156 u86 86) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2050,Z6030,Z2050,Z2050⟩,⟨(R u121 Z2931 121),(R Z7047 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z450,Z4292,Z450,Z450⟩,⟨Z1337,Z5424,Z1337,Z1337⟩,⟨(R Z2344 u111 111),Z6306,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u124 Z3102 124),(R Z7369 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4554 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1532 78),Z5561,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2582,Z6502,Z2582,Z2582⟩,⟨Z3384,(R Z7538 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z954 87),Z4717,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1860 68),Z5818,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6828 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3874,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1193 32),(R Z5176 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2145,(R Z6100 u64 64),Z2145,Z2145⟩,⟨(R u57 Z2951 57),Z7119,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4350,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1368,(R Z5472 u106 106),Z1368,Z1368⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6342,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R Z3183 u30 30),Z7426,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4585 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u87 Z1597 87),(R Z5713 u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2649,(R (R Z6546 u30 30) u104 104),Z2649,Z2649⟩,⟨Z3430,(R (R Z7651 u30 30) u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3727,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z5091 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z5842,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6902,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z334,(R Z4134 u86 86),Z334,Z334⟩,⟨(R u57 Z1253 57),Z5332,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2213,(R Z6168 u64 64),Z2213,Z2213⟩,⟨(R u57 Z3013 57),(R Z7166 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4393,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨Z2454,Z6394,Z2454,Z2454⟩,⟨(R Z3263 u111 111),Z7457,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u79 Z745 79),Z4622,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1698 65),Z5733,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2696,(R Z6580 u104 104),Z2696,Z2696⟩,⟨Z3491,(R (R Z7696 u30 30) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z5113 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u47 Z1985 47),Z5958,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R Z2908 u104 104),(R (R Z7000 u30 30) u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4182 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1310 u30 30),Z5392,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2255,Z6236,Z2255,Z2255⟩,⟨(R u124 Z3086 124),Z7244,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4522,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1447,Z5540,Z1447,Z1447⟩,⟨(R (R Z2504 u104 104) u111 111),(R Z6453 u30 30),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3331,Z7484,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z793 79),Z4648,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1787,(R Z5762 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R Z6652 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3566,(R (R Z7762 u30 30) u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7828,(R u1 Z14 1)⟩,⟨Z914,Z4689,Z914,Z914⟩,⟨(R u4 Z1827 4),Z5797,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),(R Z6730 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3830,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1167 87),(R Z5161 u86 86),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2056 u38 38),Z6054,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2935 121),Z7071,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z464,Z4306,Z464,Z464⟩,⟨Z1341,Z5430,Z1341,Z1341⟩,⟨Z2348,(R Z6312 u30 30),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7387 u64 64) u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4562 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5567,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2606,Z6514,Z2606,Z2606⟩,⟨Z3390,(R Z7563 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z967,Z4729,Z967,Z967⟩,⟨(R u53 Z1885 53),Z5823,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),(R Z6855 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3878,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u32 Z1200 32),(R Z5181 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u57 Z2955 57),(R Z7127 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4365,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1375,Z5477,Z1375,Z1375⟩,⟨(R u47 Z2403 47),Z6350,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3205,(R Z7434 u30 30),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z699 78),Z4590,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1612 32),Z5718,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2661,(R Z6552 u30 30),Z2661,Z2661⟩,⟨Z3446,Z7662,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5095 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1969 102),Z5848,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2880 u64 64),(R Z6931 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4150 u86 86) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5365,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z6182,Z2224,Z2224⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7190,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4413,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1396,Z5497,Z1396,Z1396⟩,⟨(R u47 Z2459 47),Z6406,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R u124 Z3296 124),(R Z7462 u104 104),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4628,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1720,Z5738,Z1720,Z1720⟩,⟨(R u124 Z2703 124),Z6602,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3501,(R Z7719 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z5140 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2016,Z5982,Z2016,Z2016⟩,⟨(R u57 Z2914 57),(R Z7015 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4188 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1315,Z5398,Z1315,Z1315⟩,⟨(R Z2268 u60 60),(R Z6254 u30 30),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3090 124),(R Z7272 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4530,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1469 u30 30),(R Z5544 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6466,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R Z7495 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z4653,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,(R Z5767 u106 106),Z1793,Z1793⟩,⟨(R u53 Z2735 53),(R Z6660 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3574,(R Z7775 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R (R Z7836 u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R Z938 u23 23),Z4693,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1834 4),Z5806,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),(R Z6763 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1175 87),(R Z5166 u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u57 Z2095 57),Z6066,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),(R Z7081 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4326,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1349,Z5458,Z1349,Z1349⟩,⟨Z2360,Z6322,Z2360,Z2360⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7405 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4569 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1560 32),Z5576,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2611,(R Z6532 u64 64),Z2611,Z2611⟩,⟨Z3417,(R Z7595 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R Z5077 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5830,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2833 117),(R Z6877 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3882,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1218 87),(R Z5189 u86 86),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2159,(R Z6132 u30 30),Z2159,Z2159⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7141,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z546,Z4378,Z546,Z546⟩,⟨Z1381,Z5482,Z1381,Z1381⟩,⟨(R u47 Z2409 47),(R Z6362 u30 30),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3209,(R Z7443 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z732 79),Z4598,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5724,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2667,(R Z6561 u30 30),Z2667,Z2667⟩,⟨Z3470,(R Z7672 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3750,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1015 68),(R Z5100 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5859,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2885 u64 64),(R Z6945 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4162 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),(R Z5374 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2236 u111 111),(R Z6196 u30 30),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3037 121),(R Z7201 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4418,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1418 u60 60),Z5505,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2467,Z6422,Z2467,Z2467⟩,⟨(R u124 Z3307 124),Z7472,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z758,Z4636,Z758,Z758⟩,⟨Z1736,Z5748,Z1736,Z1736⟩,⟨(R u124 Z2709 124),(R Z6626 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3528,(R (R Z7740 u30 30) u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3794,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1098 u30 30),(R Z5146 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2026 u104 104),(R Z5992 u30 30),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2920 57),(R Z7021 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4269,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5407,Z1322,Z1322⟩,⟨(R u124 Z2278 124),(R Z6272 u104 104),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3094 124),(R Z7289 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4538,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1474,(R Z5550 u106 106),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6486,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,Z7507,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z854 65),Z4667,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,(R Z5772 u106 106),Z1802,Z1802⟩,⟨(R u117 Z2739 117),(R (R Z6672 u64 64) u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3583,(R (R Z7786 u64 64) u104 104),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z7845 u64 64),(R u65 Z26 65)⟩,⟨(R Z943 u23 23),Z4705,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u68 Z1848 68),Z5812,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2781 117),Z6791,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3861,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1179 87),(R Z5171 u86 86),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u121 Z2126 121),Z6082,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z7090,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4338,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1363,(R Z5465 u106 106),Z1363,Z1363⟩,⟨(R u102 Z2382 102),Z6330,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3158,Z7419,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z691 78),(R Z4581 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5708 u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2634,(R Z6538 u30 30),Z2634,Z2634⟩,⟨Z3424,(R Z7633 u30 30),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R Z5082 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),Z5837,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),Z6890,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u87 Z317 87),Z3954,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u57 Z1242 57),Z5321,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2196 47),(R Z6148 u104 104),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z2999,Z7156,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),(R Z4383 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1388,Z5487,Z1388,Z1388⟩,⟨(R u47 Z2418 47),Z6374,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R Z3258 u111 111),(R Z7449 u30 30),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u79 Z737 79),Z4615,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u1 Z1663 1),Z5728,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u60 60),(R (R Z6567 u30 30) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3477,(R Z7681 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3757,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1030 53),(R Z5107 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨Z2900,(R Z6976 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z365 68),(R Z4170 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,Z5388,Z1288,Z1288⟩,⟨(R Z2240 u111 111),Z6214,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3041 121),Z7234,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4516 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1430 124),Z5534,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2493,Z6442,Z2493,Z2493⟩,⟨Z3319,(R Z7477 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4644,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u102 Z1750 102),(R Z5754 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3547,(R (R Z7754 u30 30) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1157 87),(R (R Z5150 u86 86) u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2036,Z6010,Z2036,Z2036⟩,⟨(R u57 Z2927 57),(R Z7033 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4275 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,Z5420,Z1330,Z1330⟩,⟨Z2295,(R Z6292 u64 64),Z2295,Z2295⟩,⟨(R u124 Z3098 124),(R Z7306 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4549,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1496,Z5555,Z1496,Z1496⟩,⟨Z2575,(R Z6492 u64 64),Z2575,Z2575⟩,⟨Z3375,Z7514,Z3375,Z3375⟩⟩,⟨⟨Z882,Z4671,Z882,Z882⟩,⟨Z1813,(R Z5782 u106 106),Z1813,Z1813⟩,⟨(R u117 Z2743 117),(R Z6686 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3591,(R Z7796 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7819 u104 104),(R u1 Z9 1)⟩,⟨Z905,Z4678,Z905,Z905⟩,⟨Z1818,Z5792,Z1818,Z1818⟩,⟨(R u117 Z2749 117),(R Z6710 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3827,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1163 87),(R Z5157 u86 86),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2052 u38 38),Z6038,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2932 121),(R Z7052 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z456,Z4293,Z456,Z456⟩,⟨Z1338,Z5425,Z1338,Z1338⟩,⟨(R Z2345 u111 111),Z6308,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u124 Z3103 124),(R Z7371 u104 104),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4556 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1533,Z5562,Z1533,Z1533⟩,⟨Z2585,Z6506,Z2585,Z2585⟩,⟨Z3385,Z7541,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z956 87),Z4718,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1864 68),Z5819,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,(R Z6838 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3875,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1195,(R Z5177 u86 86),Z1195,Z1195⟩,⟨Z2147,Z6106,Z2147,Z2147⟩,⟨(R u57 Z2952 57),Z7120,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4354,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1369,Z5473,Z1369,Z1369⟩,⟨(R u78 Z2390 78),Z6344,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3197,(R Z7428 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z696 78),(R Z4586 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u79 Z1598 79),(R Z5715 u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2658,(R (R Z6548 u30 30) u104 104),Z2658,Z2658⟩,⟨Z3441,Z7656,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3729,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5092 u86 86) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1957 102),Z5843,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6910,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4146 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1254 57),Z5333,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,Z6174,Z2217,Z2217⟩,⟨(R u57 Z3014 57),(R Z7169 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4396,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1393,Z5493,Z1393,Z1393⟩,⟨(R u47 Z2455 47),(R Z6398 u64 64),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨(R u124 Z3291 124),Z7459,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4623,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1700 65),Z5734,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2697 124),Z6594,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3495,Z7701,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5114 u86 86),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u47 Z1986 47),Z5970,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2909 u104 104),Z7005,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4183 u86 86),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1311 u30 30),Z5393,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2264,Z6238,Z2264,Z2264⟩,⟨(R u124 Z3087 124),(R Z7248 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4524,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1459,Z5541,Z1459,Z1459⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z6454 u30 30),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3337,(R Z7485 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z811,Z4649,Z811,Z811⟩,⟨Z1788,(R Z5763 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R Z6654 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3568,(R (R Z7765 u30 30) u64 64),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R Z7829 u64 64),(R u1 Z16 1)⟩,⟨(R Z915 u86 86),Z4690,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1828 4),Z5798,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),(R Z6742 u104 104),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3832,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1169 87),(R Z5163 u86 86),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2083,(R Z6061 u30 30),Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z7075,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4310,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1346,Z5455,Z1346,Z1346⟩,⟨Z2349,Z6314,Z2349,Z2349⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7391 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4564 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1553,Z5568,Z1553,Z1553⟩,⟨Z2607,Z6518,Z2607,Z2607⟩,⟨Z3412,(R Z7577 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z4730,Z970,Z970⟩,⟨(R u53 Z1887 53),Z5826,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2817 53),Z6859,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨(R u32 Z1202 32),(R Z5182 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2154,Z6122,Z2154,Z2154⟩,⟨(R u57 Z2956 57),(R Z7132 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z535,Z4366,Z535,Z535⟩,⟨Z1376,Z5479,Z1376,Z1376⟩,⟨(R u47 Z2404 47),Z6354,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3206,(R Z7438 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z700 78),Z4592,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1614 32),Z5719,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2662,(R Z6553 u30 30),Z2662,Z2662⟩,⟨Z3447,(R Z7666 u64 64),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5096 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1970 102),Z5849,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2881 u64 64),Z6934,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4154 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5366,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6190,Z2225,Z2225⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7191,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4414,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1399 32),Z5498,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u47 Z2461 47),(R Z6409 u30 30),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3298,Z7466,Z3298,Z3298⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4629,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1726,Z5742,Z1726,Z1726⟩,⟨Z2704,(R Z6606 u104 104),Z2704,Z2704⟩,⟨Z3505,(R Z7721 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z5141 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2022,Z5986,Z2022,Z2022⟩,⟨(R u57 Z2916 57),(R Z7016 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4254,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z5399,Z1317,Z1317⟩,⟨Z2273,(R Z6256 u30 30),Z2273,Z2273⟩,⟨(R u124 Z3091 124),Z7274,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4532,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1470 u30 30),(R Z5546 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6470 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R Z7500 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z4658,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,(R Z5768 u106 106),Z1796,Z1796⟩,⟨(R u53 Z2736 53),(R Z6666 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3575,(R Z7776 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7838 u104 104),(R u65 Z23 65)⟩,⟨(R Z940 u23 23),Z4701,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1836 4),Z5807,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),Z6781,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3839,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1176 87),(R Z5167 u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2121 121),Z6074,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),Z7083,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4328,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1358,Z5460,Z1358,Z1358⟩,⟨(R (R Z2372 u14 14) u38 38),Z6324,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7411,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4570 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1566,Z5580,Z1566,Z1566⟩,⟨Z2613,(R Z6533 u30 30),Z2613,Z2613⟩,⟨Z3418,(R (R Z7596 u30 30) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3707,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5078 u86 86) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5831,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2834 117),(R Z6880 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3883,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5192 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2161,Z6138,Z2161,Z2161⟩,⟨(R u121 Z2977 121),(R Z7144 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4380,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1384,Z5483,Z1384,Z1384⟩,⟨(R u47 Z2412 47),(R Z6364 u30 30),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3211,(R Z7444 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z733 79),Z4600,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5725,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2670,(R Z6562 u30 30),Z2670,Z2670⟩,⟨Z3471,(R Z7674 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3753,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1016 68),(R Z5101 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5862,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2890,(R Z6958 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z352 4),(R Z4166 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R Z5375 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2237 u111 111),Z6206,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3038 121),(R Z7217 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4419,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1423,Z5508,Z1423,Z1423⟩,⟨Z2469,(R Z6426 u104 104),Z2469,Z2469⟩,⟨(R Z3314 u96 96),(R Z7473 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u32 Z777 32),Z4641,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1737 u38 38),Z5749,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u124 Z2710 124),(R Z6628 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3530,(R Z7744 u30 30),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3795,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1100 u30 30),(R Z5147 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6002,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2921 57),(R Z7023 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4270,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,Z5411,Z1325,Z1325⟩,⟨(R u124 Z2285 124),Z6274,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3095 124),(R Z7292 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4540,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1476,Z5551,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6489 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,Z7508,Z3359,Z3359⟩⟩,⟨⟨Z859,Z4668,Z859,Z859⟩,⟨Z1803,(R Z5773 u106 106),Z1803,Z1803⟩,⟨(R u117 Z2740 117),Z6674,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3585,Z7787,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7851 u64 64),(R u65 Z27 65)⟩,⟨(R u87 Z944 87),Z4706,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u68 Z1853 68),Z5813,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6792 u64 64),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1180 87),(R Z5172 u86 86),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u121 Z2128 121),Z6086,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),(R Z7112 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z517,Z4340,Z517,Z517⟩,⟨Z1364,(R Z5466 u106 106),Z1364,Z1364⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6332,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7421,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4582 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u87 Z1594 87),(R Z5709 u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2635,(R Z6541 u30 30),Z2635,Z2635⟩,⟨Z3425,Z7639,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨(R u4 Z987 4),(R Z5084 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),Z5838,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2844 117),Z6894,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3971,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u57 Z1245 57),Z5325,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z6150,Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z7159 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4388,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1389,Z5488,Z1389,Z1389⟩,⟨(R u47 (R Z2423 u15 15) 47),(R Z6378 u104 104),(R u47 (R Z2423 u15 15) 47),(R u47 (R Z2423 u15 15) 47)⟩,⟨Z3259,(R (R Z7452 u30 30) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z739 79),Z4616,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1689 65),Z5730,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2691 u60 60),(R (R Z6568 u30 30) u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3481,(R Z7684 u64 64),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3763,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),(R Z5108 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z1979 47),(R Z5914 u30 30),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨Z2903,Z6978,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z366 68),(R Z4174 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1291,Z5389,Z1291,Z1291⟩,⟨(R Z2241 u111 111),Z6226,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 Z3083 124),(R Z7237 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨(R u124 Z1435 124),Z5535,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2496,(R Z6446 u64 64),Z2496,Z2496⟩,⟨Z3321,(R (R Z7478 u64 64) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4645,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1762 u106 106),(R Z5759 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2723 53),Z6638,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3550,(R (R Z7755 u30 30) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3803,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1158 87),(R (R Z5151 u86 86) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2038,Z6022,Z2038,Z2038⟩,⟨(R u57 Z2928 57),(R Z7036 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4285,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,(R Z5421 u106 106),Z1331,Z1331⟩,⟨(R u47 Z2299 47),Z6294,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u124 Z3099 124),(R Z7342 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z639 79),Z4550,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1497,Z5557,Z1497,Z1497⟩,⟨Z2576,(R Z6493 u30 30),Z2576,Z2576⟩,⟨Z3376,Z7515,Z3376,Z3376⟩⟩,⟨⟨Z885,Z4672,Z885,Z885⟩,⟨Z1814,(R Z5785 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R Z6688 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3593,(R Z7797 u104 104),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R Z7821 u104 104),(R u1 Z11 1)⟩,⟨(R Z911 u86 86),Z4686,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1822 4),Z5794,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),Z6716,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3828,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1164 87),(R Z5158 u86 86),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2053 u38 38),Z6042,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2933 121),Z7057,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4294,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1339,Z5427,Z1339,Z1339⟩,⟨Z2346,(R Z6309 u30 30),Z2346,Z2346⟩,⟨(R u124 Z3104 124),(R Z7384 u104 104),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4558 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1536 78),Z5564,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2601,(R Z6510 u104 104),Z2601,Z2601⟩,⟨Z3386,(R Z7555 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z4719,Z958,Z958⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R u53 Z2807 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3876,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u32 Z1196 32),(R Z5178 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2149,Z6110,Z2149,Z2149⟩,⟨(R u57 Z2953 57),Z7121,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z529,Z4361,Z529,Z529⟩,⟨Z1370,Z5474,Z1370,Z1370⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6346 u64 64),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨Z3199,Z7430,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z697 78),(R Z4587 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5716 u106 106),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2659,(R Z6549 u30 30),Z2659,Z2659⟩,⟨Z3443,(R Z7659 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3732,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z5093 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1959 102),Z5845,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2859,(R Z6916 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z339 4),(R Z4148 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),Z5339,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,Z6176,Z2219,Z2219⟩,⟨(R u57 Z3015 57),(R Z7172 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4398,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,Z5494,Z1394,Z1394⟩,⟨(R u47 Z2456 47),(R Z6400 u64 64),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3292,(R Z7460 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u79 Z752 79),Z4624,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1706,Z5736,Z1706,Z1706⟩,⟨(R u124 Z2700 124),(R Z6597 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3498,(R Z7704 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3782,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5138 u86 86) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u47 Z1988 47),Z5972,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R Z2910 u104 104),(R Z7008 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z387,(R Z4186 u86 86),Z387,Z387⟩,⟨(R Z1313 u30 30),Z5395,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2266 u60 60),Z6246,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3088 124),(R (R Z7256 u30 30) u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4526,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1461,(R Z5542 u106 106),Z1461,Z1461⟩,⟨(R Z2506 u104 104),Z6458,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3339,(R Z7488 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),Z4650,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5764 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R Z6656 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3569,(R (R Z7768 u30 30) u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7832 u64 64),(R u1 Z18 1)⟩,⟨(R Z916 u86 86),Z4691,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1831 4),Z5800,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),(R Z6747 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3833,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1172 87),(R Z5164 u86 86),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u57 Z2086 57),(R Z6062 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),(R Z7076 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z469,Z4311,Z469,Z469⟩,⟨Z1347,Z5456,Z1347,Z1347⟩,⟨Z2351,Z6318,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7394 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4566 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1554 32),Z5570,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2608,Z6526,Z2608,Z2608⟩,⟨Z3413,(R Z7578 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z4731,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z5827,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2818 53),(R Z6870 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3880,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1205 u23 23),(R Z5185 u86 86),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2156,(R Z6129 u30 30),Z2156,Z2156⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7136 u30 30) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z538 79),Z4367,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1377,Z5480,Z1377,Z1377⟩,⟨(R u47 Z2406 47),Z6358,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3207,Z7440,Z3207,Z3207⟩⟩,⟨⟨(R u78 Z701 78),Z4594,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1623 32),Z5721,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2665,(R Z6554 u30 30),Z2665,Z2665⟩,⟨Z3449,(R Z7667 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3741,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),(R Z5097 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5852,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2883 u64 64),(R Z6940 u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4158 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z5368,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,(R Z6193 u30 30),Z2230,Z2230⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7196 u104 104),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4415,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1400 32),Z5499,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u47 Z2463 47),(R Z6410 u30 30),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R u124 Z3301 124),(R Z7468 u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4630,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R Z1734 u38 38),Z5743,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u124 Z2706 124),Z6614,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3506,(R Z7729 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,(R Z5142 u86 86),Z1088,Z1088⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5989 u30 30),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2917 57),Z7018,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4256,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1319,Z5401,Z1319,Z1319⟩,⟨(R u124 Z2274 124),Z6266,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3092 124),(R Z7281 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4534,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1471 u30 30),(R Z5547 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6474,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,(R Z7502 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),Z4660,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5769 u106 106),Z1797,Z1797⟩,⟨(R u117 Z2737 117),(R Z6668 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3581,(R Z7781 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R (R Z7839 u64 64) u104 104),(R u65 Z24 65)⟩,⟨Z941,Z4702,Z941,Z941⟩,⟨(R u4 Z1837 4),Z5809,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),(R Z6787 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3841,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1177 87),(R Z5168 u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2123 121),(R Z6078 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z7084,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z493,(R Z4330 u106 106),Z493,Z493⟩,⟨Z1361,Z5462,Z1361,Z1361⟩,⟨(R u102 Z2376 102),(R Z6326 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7412,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4574 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u87 Z1590 87),Z5583,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2622,(R Z6534 u30 30),Z2622,Z2622⟩,⟨Z3420,(R Z7604 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z5080 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5833,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2835 117),(R Z6883 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3884,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1235,(R Z5317 u106 106),Z1235,Z1235⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z7146 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4381 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1386,Z5484,Z1386,Z1386⟩,⟨(R u47 Z2413 47),Z6366,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u47 Z3228 47),(R (R Z7447 u30 30) u104 104),(R u47 Z3228 47),(R u47 Z3228 47)⟩⟩,⟨⟨(R u79 Z734 79),Z4606,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5726,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2678,(R (R Z6565 u30 30) u64 64),Z2678,Z2678⟩,⟨Z3472,(R (R Z7677 u64 64) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3754,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1018,(R Z5104 u86 86),Z1018,Z1018⟩,⟨(R u102 Z1975 102),Z5865,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2894,Z6964,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z353 4),(R Z4168 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R Z5380 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u111 111),(R Z6210 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3039 121),Z7220,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1424 124),(R Z5532 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2472,(R Z6428 u104 104),Z2472,Z2472⟩,⟨Z3317,(R Z7474 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u32 Z778 32),Z4642,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1738 u38 38),Z5752,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2715,(R Z6630 u104 104),Z2715,Z2715⟩,⟨Z3531,(R (R Z7747 u30 30) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1101 u30 30),(R (R Z5148 u86 86) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6006 u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2922 57),(R (R Z7026 u64 64) u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4272,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,Z5414,Z1326,Z1326⟩,⟨(R u124 Z2287 124),Z6286,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3096 124),(R Z7301 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4546,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1478,Z5552,Z1478,Z1478⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6490 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3372,(R Z7511 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z864,Z4669,Z864,Z864⟩,⟨Z1805,(R Z5778 u106 106),Z1805,Z1805⟩,⟨(R u117 Z2741 117),Z6676,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3587,(R Z7790 u64 64),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z948 87),Z4708,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1854 68),Z5816,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),(R Z6823 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨(R u87 Z1181 87),(R Z5173 u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2131 u106 106),Z6094,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2945 121),Z7114,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4346,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1366,(R Z5467 u106 106),Z1366,Z1366⟩,⟨(R u78 Z2384 78),Z6334,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7423,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4583 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u79 Z1595 79),(R Z5710 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2639,(R Z6542 u30 30),Z2639,Z2639⟩,⟨Z3427,(R Z7642 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3725,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z5086 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z5839,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6895 u104 104),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4126 u86 86),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 Z1248 57),Z5326,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2207 47),Z6162,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3011 57),(R Z7161 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4390,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1390,Z5489,Z1390,Z1390⟩,⟨(R u47 (R Z2424 u15 15) 47),Z6382,(R u47 (R Z2424 u15 15) 47),(R u47 (R Z2424 u15 15) 47)⟩,⟨(R Z3260 u111 111),Z7454,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u79 Z742 79),Z4618,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1692 65),Z5731,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2692 u60 60),Z6570,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3488,(R Z7687 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1033 53),(R Z5109 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u47 Z1982 47),(R Z5915 u30 30),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2906 u104 104),(R Z6981 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4175 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,Z5390,Z1302,Z1302⟩,⟨Z2242,(R Z6232 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3084 124),(R Z7238 u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R u124 Z1436 124),Z5537,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2499,(R Z6448 u64 64),Z2499,Z2499⟩,⟨Z3323,Z7479,Z3323,Z3323⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4646,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1765,(R Z5760 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z6646,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3563,(R (R (R Z7758 u30 30) u64 64) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3806,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1160 87),(R (R Z5153 u86 86) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2040,(R Z6026 u64 64),Z2040,Z2040⟩,⟨(R u57 Z2929 57),Z7038,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,Z4290,Z436,Z436⟩,⟨Z1335,Z5422,Z1335,Z1335⟩,⟨Z2320,Z6298,Z2320,Z2320⟩,⟨(R u124 Z3100 124),(R (R Z7361 u30 30) u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4551,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1498,Z5558,Z1498,Z1498⟩,⟨Z2580,(R Z6494 u30 30),Z2580,Z2580⟩,⟨Z3380,(R Z7521 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z887,Z4673,Z887,Z887⟩,⟨Z1815,(R Z5788 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2745 117),Z6694,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3594,Z7801,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33910 ok33910)
