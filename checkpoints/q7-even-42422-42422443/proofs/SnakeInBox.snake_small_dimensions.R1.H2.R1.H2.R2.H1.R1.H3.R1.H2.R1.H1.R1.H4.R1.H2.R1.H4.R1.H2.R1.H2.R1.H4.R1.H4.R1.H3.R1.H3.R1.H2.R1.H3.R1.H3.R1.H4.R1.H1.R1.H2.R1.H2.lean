import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s29859 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 9298167918430513791028) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15101206673) (lf 124805710577702) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 6789194540624220913696) (lf 679987) (lf 679987))) (node (node (lf 1646737) (lf 125353386082358) (lf 1646737) (lf 1646737)) (node (lf 1360147563424301070) (lf 8855419042361449857082) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1126021967331803290) (lf 6051207673089068548108) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007707) (lf 11811651632) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 1080989263820882020) (lf 1812127763) (lf 1812127763)) (node (lf 16711622825) (lf 9150612004428334268512) (lf 16711622825) (lf 16711622825)) (node (lf 131407277777095) (lf 882783596854083598) (lf 131407277777095) (lf 131407277777095)) (lf 3522851)) (node (node (lf 10335977612) (lf 1116987273641574444) (lf 10335977612) (lf 10335977612)) (node (lf 1646665) (lf 124807321649172) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 8191075027137100775446) (lf 1859787) (lf 1859787)) (lf 3227993))) (node (node (node (lf 1335431) (lf 1008900880973791237) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 9372080995515052818484) (lf 15637749927) (lf 15637749927)) (node (lf 14967054535) (lf 1022425979412856888) (lf 14967054535) (lf 14967054535)) (node (lf 8121131061) (lf 107762877497376) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476885643) (lf 1008908580172857402) (lf 11476885643) (lf 11476885643)) (node (lf 3691421747) (lf 9298194943326812946490) (lf 3691421747) (lf 3691421747)) (node (lf 8523604059) (lf 9395732492) (lf 8523604059) (lf 8523604059)) (node (lf 139105000128748) (lf 118759604551736) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12147957909) (lf 1144040757645852677) (lf 12147957909) (lf 12147957909)) (node (lf 1126002723126591642) (lf 9298276031209849946212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129454227529) (lf 122055320911886) (lf 62129454227529) (lf 62129454227529)) (lf 3244337)) (node (node (lf 1318945) (lf 8855464070661142249516) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 124804636835862) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 104463671459862) (lf 16175177901) (lf 16175177901)) (lf 3408225))) (node (node (node (lf 1613957) (lf 1135001673023848492) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 1080983764853276726) (lf 12550774955) (lf 12550774955)) (node (lf 66526963769417) (lf 1022431477910601798) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147495) (lf 101166076067876) (lf 8121147495) (lf 8121147495))) (node (node (lf 139279) (lf 136348368306254) (lf 139279) (lf 139279)) (node (lf 93091568025198314593337364) (lf 1117015860944044110) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287299617) (lf 8191029986742780477454) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326211) (lf 1044943977952641094) (lf 3326211) (lf 3326211))) (node (node (lf 5972893717) (lf 810742494550982700) (lf 5972893717) (lf 5972893717)) (node (lf 12752191664) (lf 1022407284762116108) (lf 12752191664) (lf 12752191664)) (node (lf 136905372803301) (lf 90169885884436) (lf 136905372803301) (lf 136905372803301)) (lf 3359035)) (node (node (lf 12013838499) (lf 1008905279020384308) (lf 12013838499) (lf 12013838499)) (node (lf 14027415693) (lf 1022408385615937568) (lf 14027415693) (lf 14027415693)) (node (lf 1040495) (lf 122055857782806) (lf 1040495) (lf 1040495)) (lf 3391851))) (node (node (node (lf 335889) (lf 1026919677798285319) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 1117024657037197366) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16711885001) (lf 1859676) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 101166210285606) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5436088337) (lf 1144034161180262490) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 9150593986731289870426) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876069) (lf 6493992582353198022670) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 122059079008326) (lf 3326221) (lf 3326221))) (node (node (lf 6107127827) (lf 1116987273641377836) (lf 6107127827) (lf 6107127827)) (node (lf 15369543875) (lf 1022418280012775438) (lf 15369543875) (lf 15369543875)) (node (lf 892971) (lf 1044916484390486036) (lf 892971) (lf 892971)) (lf 3342661)) (node (node (lf 125905692598437) (lf 1008905279020580916) (lf 125905692598437) (lf 125905692598437)) (node (lf 52232104501263) (lf 1022418281489170468) (lf 52232104501263) (lf 52232104501263)) (node (lf 132506789224625) (lf 882790193923850266) (lf 132506789224625) (lf 132506789224625)) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 126452897726469) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 9150611980239078457396) (lf 2751782949) (lf 2751782949)) (node (lf 1080987069898621072) (lf 1022418282294476848) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2007267) (lf 96767761055776) (lf 2007267) (lf 2007267))) (node (node (lf 7379454317793767374980) (lf 131948911968263) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 8486511182484352008250) (lf 7583703085) (lf 7583703085)) (node (lf 191321466445914) (lf 87970325725196) (lf 191321466445914) (lf 191321466445914)) (node (lf 2056411) (lf 114361021104176) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 1117018060974129252) (lf 10403111059) (lf 10403111059)) (node (lf 33539064422427) (lf 9150621011627589025888) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076870068535266394310) (lf 972881982646845454) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260709)) (node (node (lf 6375612443) (lf 8412697176895033917484) (lf 6375612443) (lf 6375612443)) (node (lf 7047028807) (lf 1044959918052671508) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 738672806287671318) (lf 1663147) (lf 1663147)) (lf 3359067))) (node (node (node (lf 1335443) (lf 1026915279751708677) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 1026922976333217846) (lf 12416589993) (lf 12416589993)) (node (lf 14564253847) (lf 16845832248) (lf 14564253847) (lf 14564253847)) (node (lf 16980582645) (lf 118757993938976) (lf 16980582645) (lf 16980582645))) (node (node (lf 9887652990688889487364) (lf 1035930177937129530) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 9372026955618059157562) (lf 12148170915) (lf 12148170915)) (node (lf 17114603743) (lf 122055186694156) (lf 17114603743) (lf 17114603743)) (node (lf 1720444884832141406) (lf 127555697705016) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1237015) (lf 1117024658043895920) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 9298240003512342544486) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642281) (lf 7674521155976508391444) (lf 66528037642281) (lf 66528037642281)) (lf 3424565)) (node (node (lf 1319065) (lf 8855473077860397006892) (lf 1319065) (lf 1319065)) (node (lf 15638143177) (lf 16845553686) (lf 15638143177) (lf 15638143177)) (node (lf 2072813) (lf 999903580947988502) (lf 2072813) (lf 2072813)) (lf 3514795))) (node (node (node (lf 319495) (lf 98965106638900) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 1026943867054456886) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1843417) (lf 1044959921408114758) (lf 1843417) (lf 1843417)) (node (lf 7986798647) (lf 11006345252) (lf 7986798647) (lf 7986798647))) (node (node (lf 79174434898054) (lf 138547525812302) (lf 79174434898054) (lf 79174434898054)) (node (lf 99517816152213) (lf 1144039658134208590) (lf 99517816152213) (lf 99517816152213)) (node (lf 12986944728738332016672) (lf 6789095451536813932558) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3547567) (lf 13960200272) (lf 3547567) (lf 3547567))) (node (node (lf 10268893333) (lf 8264952087519248678956) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 1022425976460066828) (lf 4765294659) (lf 4765294659)) (node (lf 136904835899561) (lf 828743699323617300) (lf 136904835899561) (lf 136904835899561)) (lf 3506491)) (node (node (lf 8338730055520019054755) (lf 1135006070465806388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906513037) (lf 124805307662368) (lf 15906513037) (lf 15906513037)) (node (lf 17114718439) (lf 855771900465643546) (lf 17114718439) (lf 17114718439)) (lf 3375473))) (node (node (node (lf 598057) (lf 1080962875541815348) (lf 598057) (lf 598057)) (node (lf 792728653582860428) (lf 1144050653250650166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52233044189211) (lf 15235530846) (lf 52233044189211) (lf 52233044189211)) (node (lf 136905775456441) (lf 12752044070) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456911) (lf 1035951068658057312) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136309) (lf 8855464095949909688410) (lf 66524279136309) (lf 66524279136309)) (node (lf 107598678076771388835266596) (lf 90169483231246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 13959397456) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 8043618180232095678508) (lf 14698111123) (lf 14698111123)) (node (lf 15369576645) (lf 1022439170734014478) (lf 15369576645) (lf 15369576645)) (node (lf 811051) (lf 5903651740395191353366) (lf 811051) (lf 811051)) (lf 3260743)) (node (node (lf 8412490009117514285188) (lf 1144013269854961716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644899552838074382) (lf 1022431475628900388) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919390896) (lf 12751945754) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 810742499986800684) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 9150620987438333214772) (lf 3825541157) (lf 3825541157)) (node (lf 14564237461) (lf 1044959919931719728) (lf 14564237461) (lf 14564237461)) (node (lf 2023603) (lf 101165807632416) (lf 2023603) (lf 2023603))) (node (node (lf 2885787659) (lf 138547391594550) (lf 2885787659) (lf 2885787659)) (node (lf 11879686313) (lf 9371954898024021098554) (lf 11879686313) (lf 11879686313)) (node (lf 53332690034767) (lf 90169349013516) (lf 53332690034767) (lf 53332690034767)) (node (lf 14020088513050675347548) (lf 127555160834096) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1243006692703223812) (lf 1144039658738401380) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178115550791936065562) (lf 9372026976508780085344) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076870067985174806694) (lf 107761669537806) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457325)) (node (node (lf 1812127759) (lf 9371927868729675431980) (lf 1812127759) (lf 1812127759)) (node (lf 5973352521) (lf 1022407285433204758) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 7674593214670058078230) (lf 8389533805) (lf 8389533805)) (lf 3490139))) (node (node (node (lf 1089541) (lf 1035922479140667397) (lf 1089541) (lf 1089541)) (node (lf 368683) (lf 1144016568389681206) (lf 368683) (lf 368683)) (node (lf 16577716375) (lf 1859644) (lf 16577716375) (lf 16577716375)) (node (lf 16980549861) (lf 127554087092256) (lf 16980549861) (lf 16980549861))) (node (node (lf 95117487743115) (lf 1135009369605242938) (lf 95117487743115) (lf 95117487743115)) (node (lf 837768498751226002) (lf 1008926169741606990) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332690051161) (lf 7674512145478718750734) (lf 53332690051161) (lf 53332690051161)) (node (lf 140203773386943) (lf 1556540) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 83573018345606) (lf 1135039056553410672) (lf 83573018345606) (lf 83573018345606)) (node (lf 1423205656064114732) (lf 9298276037806919712880) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 132506789404901) (lf 6493974571253223391252) (lf 132506789404901) (lf 132506789404901)) (lf 3473719)) (node (node (lf 1843361) (lf 9150666019036560490540) (lf 1843361) (lf 1843361)) (node (lf 6107521091) (lf 124804905009178) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 8560181045397803286550) (lf 7584211047) (lf 7584211047)) (lf 3457381))) (node (node (node (lf 1368199) (lf 98965106835508) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 1144037459110920246) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101272265) (lf 124808529150032) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 11006607396) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140973581) (lf 1026940570868416602) (lf 1140973581) (lf 1140973581)) (node (lf 1098979476296319140) (lf 1117024657037197390) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709555343520) (lf 6125039686479826386958) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227913) (lf 1556572) (lf 3227913) (lf 3227913))) (node (node (lf 10805780629) (lf 9297969755648862617644) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 1044959917515800588) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579048063144) (lf 81370034962452) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277117)) (node (node (lf 55528894341157) (lf 8264979113515059462196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963874826322060) (lf 1022435873407041568) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13577312605488510992464) (lf 87971265249306) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3482023))) (node (node (node (lf 1384583) (lf 1116991672695062580) (lf 1384583) (lf 1384583)) (node (lf 1062946280693858444) (lf 1026922976333381690) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033349713947) (lf 5460875833932270125068) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531563521933528) (lf 114360350015526) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14026940557) (lf 1117015860944044039) (lf 14026940557) (lf 14026940557)) (node (lf 66524279119897) (lf 9150666044325327929434) (lf 66524279119897) (lf 66524279119897)) (node (lf 9003074085041039229092) (lf 91268994875406) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 122060286967896) (lf 3211543) (lf 3211543))) (node (node (lf 981886983751221386) (lf 8855274919476792344620) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630151012419) (lf 1022399588717477908) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941731) (lf 8559982887014198624278) (lf 1941731) (lf 1941731)) (lf 3457359)) (node (node (lf 1368103) (lf 8855419039062914973748) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 16845668388) (lf 53331750412305) (lf 53331750412305)) (node (lf 958563) (lf 8560289133987883630618) (lf 958563) (lf 958563)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 837764097751072812) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 9298239976024551850036) (lf 7046897705) (lf 7046897705)) (node (lf 14497120404) (lf 16845766704) (lf 14497120404) (lf 14497120404)) (node (lf 1126035163149254834) (lf 972881983854805024) (lf 1126035163149254834) (lf 1126035163149254834))) (node (node (lf 10403029131) (lf 102263641718842) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 9298185936127558189114) (lf 16174686377) (lf 16174686377)) (node (lf 6510338127) (lf 96766418878476) (lf 6510338127) (lf 6510338127)) (node (lf 114852565098911132447113276) (lf 12752191544) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268876947) (lf 1117019160485757030) (lf 10268876947) (lf 10268876947)) (node (lf 105015911211163) (lf 8855473108646722584676) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273498665) (lf 118756785979406) (lf 57731273498665) (lf 57731273498665)) (lf 3440943)) (node (node (lf 1288081172622163990) (lf 9150593961442522431532) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 14027399367) (lf 124804636573718) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 828744798835245078) (lf 8389500973) (lf 8389500973)) (lf 3293533))) (node (node (node (lf 565253) (lf 1116987273641295877) (lf 565253) (lf 565253)) (node (lf 352267) (lf 136347495546934) (lf 352267) (lf 352267)) (node (lf 135254830153878) (lf 1556579) (lf 135254830153878) (lf 135254830153878)) (node (lf 16443547829) (lf 8191147092427720228900) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187981) (lf 123154362794062) (lf 1187981) (lf 1187981)) (node (lf 64325524332597) (lf 1135026961187029070) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332689952801) (lf 6789077437138304417806) (lf 53332689952801) (lf 53332689952801)) (node (lf 1148555359906676926) (lf 14496235580) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3825410071) (lf 1135043454599921784) (lf 3825410071) (lf 3825410071)) (node (lf 12819308705) (lf 1022395190134030348) (lf 12819308705) (lf 12819308705)) (node (lf 132506789404873) (lf 8560009907512451268628) (lf 132506789404873) (lf 132506789404873)) (lf 3211577)) (node (node (lf 2885984291) (lf 9372062976718496792620) (lf 2885984291) (lf 2885984291)) (node (lf 1663115) (lf 1044959918455324698) (lf 1663115) (lf 1663115)) (node (lf 8523735143) (lf 118757322850326) (lf 8523735143) (lf 8523735143)) (lf 3228009))) (node (node (node (lf 335879) (lf 981883683873701940) (lf 335879) (lf 335879)) (node (lf 33538124849165) (lf 1135032458745249846) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711884953) (lf 1044959922616074328) (lf 16711884953) (lf 16711884953)) (node (lf 66528440295481) (lf 8560081975002093977638) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214731789) (lf 1117012563415990362) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 1144052852273938510) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1876195) (lf 720654011879129102) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 127556503011396) (lf 3195149) (lf 3195149))) (node (node (lf 14563942553) (lf 981879282806997036) (lf 14563942553) (lf 14563942553)) (node (lf 11953940559313576148996) (lf 1022399588314824718) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9150666052578913616040) (lf 108861583835156) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821)) (node (node (lf 99517413499043) (lf 9150422829054728552500) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535523139599) (lf 15235022880) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192074417) (lf 828746997858500634) (lf 132507192074417) (lf 132507192074417)) (lf 3252619))) (node (node (node (lf 1384581) (lf 102263641554998) (lf 1384581) (lf 1384581)) (node (lf 1360113478563840014) (lf 1135009369000886330) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 104576584825607806998102042) (lf 855762003921321996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121530463204868280) (lf 828759092486406192) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1204243) (lf 1144037459580928096) (lf 1204243) (lf 1204243)) (node (lf 11511308765289616048152) (lf 9372063002007264231514) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731273252903) (lf 828740402936217614) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 127558247841886) (lf 3178785) (lf 3178785))) (node (node (lf 10805747853) (lf 981879282807193644) (lf 10805747853) (lf 10805747853)) (node (lf 13490512067) (lf 1022408384810631188) (lf 13490512067) (lf 13490512067)) (node (lf 1958115) (lf 855771900197208086) (lf 1958115) (lf 1958115)) (lf 3260753)) (node (node (lf 6912663591) (lf 8412724202890844700724) (lf 6912663591) (lf 6912663591)) (node (lf 12396716473473078722576) (lf 138001461329958) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974931) (lf 8191093047033168429088) (lf 974931) (lf 974931)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 126455112851590) (lf 9371954894725486215220) (lf 126455112851590) (lf 126455112851590)) (node (lf 16174948497) (lf 1044959919260631078) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 792721499374354464) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1384601) (lf 126452897726518) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 9150566947541339553850) (lf 1450033) (lf 1450033)) (node (lf 137453651968154) (lf 6124994649384040972300) (lf 137453651968154) (lf 137453651968154)) (node (lf 1007675) (lf 12752126000) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 1080989263955099748) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 9298185957018279116896) (lf 16711622809) (lf 16711622809)) (node (lf 131407277777063) (lf 891790796243042318) (lf 131407277777063) (lf 131407277777063)) (lf 3178789)) (node (node (lf 10738630796) (lf 1135001672419491884) (lf 10738630796) (lf 10738630796)) (node (lf 4899528773) (lf 1022425976996937748) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 8560009908611962896406) (lf 1859755) (lf 1859755)) (lf 3277145))) (node (node (node (lf 1204363) (lf 1008900883457245228) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 102259816349750) (lf 11879653541) (lf 11879653541)) (node (lf 16577716441) (lf 124806918537272) (lf 16577716441) (lf 16577716441)) (node (lf 8389566565) (lf 7674737335355692335136) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624369291) (lf 1026922978548154426) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 9371981919621785370682) (lf 3959857203) (lf 3959857203)) (node (lf 8523604047) (lf 12751831052) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 1044936275599786040) (lf 2089087) (lf 2089087))) (node (node (lf 1253525) (lf 1117024657037197317) (lf 1253525) (lf 1253525)) (node (lf 9224227823600260169882) (lf 9372063007504822370404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500738633) (lf 127552879132686) (lf 66527500738633) (lf 66527500738633)) (lf 3309873)) (node (node (lf 6509830169) (lf 9150611975841031946284) (lf 6509830169) (lf 6509830169)) (node (lf 15638012101) (lf 1022439171270885398) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 882787994900594710) (lf 16980484325) (lf 16980484325)) (lf 3440993))) (node (node (node (lf 1105927) (lf 1144008872278605868) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 1117012562409111606) (lf 11611234443) (lf 11611234443)) (node (lf 1549291054346862616) (lf 1022435875957178438) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 8121147447) (lf 104464610983972) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 136347495546887) (lf 5301739535) (lf 5301739535)) (node (lf 93091568007182266614972436) (lf 1135030259721961550) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12986944728738600517712) (lf 8559964868217642598414) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3416479) (lf 13289111622) (lf 3416479) (lf 3416479))) (node (node (lf 3825475609) (lf 6862999537914772619308) (lf 3825475609) (lf 3825475609)) (node (lf 12752191648) (lf 1022408384273760268) (lf 12752191648) (lf 12752191648)) (node (lf 132506789388489) (lf 8560036929110215540756) (lf 132506789388489) (lf 132506789388489)) (lf 3391803)) (node (node (lf 11476983971) (lf 1026919677798301748) (lf 11476983971) (lf 11476983971)) (node (lf 13624713357) (lf 792721501991600160) (lf 13624713357) (lf 13624713357)) (node (lf 909391) (lf 127553416003606) (lf 909391) (lf 909391)) (lf 3457387))) (node (node (node (lf 598033) (lf 1026919680147488820) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 1135039055815114806) (lf 97318390292645) (lf 97318390292645)) (node (lf 136904298930377) (lf 2056284) (lf 136904298930377) (lf 136904298930377)) (node (lf 113643491687329514818043960) (lf 104464745201702) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5436219409) (lf 1026943869269082208) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 9298167939321234718810) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 738668408241160206) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 127556637229126) (lf 3178773) (lf 3178773))) (node (node (lf 6107127819) (lf 1135001672419295276) (lf 6107127819) (lf 6107127819)) (node (lf 15369543875) (lf 1022425976594284558) (lf 15369543875) (lf 15369543875)) (node (lf 909411) (lf 9932865556) (lf 909411) (lf 909411)) (lf 3162439)) (node (node (lf 125906229469349) (lf 1080962874132250676) (lf 125906229469349) (lf 125906229469349)) (node (lf 100949364644900102929465414) (lf 124805576097828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1085498367919587536) (lf 891797393312808986) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 810742494416699397) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 9298185932829023305780) (lf 3288670247) (lf 3288670247)) (node (lf 6107586627) (lf 124807321878576) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 828750296393383968) (lf 2007219) (lf 2007219))) (node (node (lf 1138699) (lf 131950455947318) (lf 1138699) (lf 1138699)) (node (lf 7583703081) (lf 8855446063959214129210) (lf 7583703081) (lf 7583703081)) (node (lf 1567320846489067610) (lf 6789140486433576091660) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056379) (lf 118759067680816) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 1135032459349426276) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281258) (lf 9298194964217533874272) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9076870068535266394278) (lf 104463134851086) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309861)) (node (node (lf 2214780943) (lf 8855419034664868462636) (lf 2214780943) (lf 2214780943)) (node (lf 5436416069) (lf 15234924564) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 8191093041535610290198) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391835))) (node (node (node (lf 1597587) (lf 1026915281966759980) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 1080966172666970166) (lf 15637815465) (lf 15637815465)) (node (lf 16577667223) (lf 124807857881148) (lf 16577667223) (lf 16577667223)) (node (lf 16712114405) (lf 10738171936) (lf 16712114405) (lf 16712114405))) (node (node (lf 1206973497100812292) (lf 1080966174076698682) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148170899) (lf 9298276008120105762874) (lf 12148170899) (lf 12148170899)) (node (lf 17114587355) (lf 127552744914956) (lf 17114587355) (lf 17114587355)) (node (lf 1720444884832075870) (lf 114361960628284) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 3691192343) (lf 1135039055815114757) (lf 3691192343) (lf 3691192343)) (node (lf 68723570810925) (lf 9372026979807314968678) (lf 68723570810925) (lf 68723570810925)) (node (lf 108807456308923179341512744) (lf 8559964871516177481748) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473717)) (node (node (lf 15100813465) (lf 9150620983040286703660) (lf 15100813465) (lf 15100813465)) (node (lf 8560262142083443769540) (lf 1022405086678351898) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484269) (lf 12751912982) (lf 16980484269) (lf 16980484269)) (lf 3375461))) (node (node (node (lf 581639) (lf 837768495663366196) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1080987063388209206) (lf 1417261) (lf 1417261)) (node (lf 1777865) (lf 15235334214) (lf 1777865) (lf 1777865)) (node (lf 17114800375) (lf 12752027684) (lf 17114800375) (lf 17114800375))) (node (node (lf 9664848006) (lf 139647037456462) (lf 9664848006) (lf 9664848006)) (node (lf 101716973625493) (lf 1080990361923141710) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025179345) (lf 855768601125404686) (lf 123710025179345) (lf 123710025179345)) (node (lf 3383707) (lf 118760007237720) (lf 3383707) (lf 3383707))) (node (node (lf 10805780631) (lf 8412526040109193527340) (lf 10805780631) (lf 10805780631)) (node (lf 5570601027) (lf 1022431474018287628) (lf 5570601027) (lf 5570601027)) (node (lf 136905372803273) (lf 828743701471100948) (lf 136905372803273) (lf 136905372803273)) (lf 3522875)) (node (node (lf 1351717) (lf 1144013269854765108) (lf 1351717) (lf 1351717)) (node (lf 15906414733) (lf 1022424878290599968) (lf 15906414733) (lf 15906414733)) (node (lf 139654084813030) (lf 720660608948895770) (lf 139654084813030) (lf 139654084813030)) (lf 3408241))) (node (node (node (lf 79791760605869320014184452) (lf 1116991671687872517) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693907620) (lf 1144052852273938486) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51133398278219) (lf 16846143582) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238745) (lf 8560181054193896308774) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14026940559) (lf 1080987064931844192) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136297) (lf 9298185953719744233562) (lf 66524279136297) (lf 66524279136297)) (node (lf 130307766132901) (lf 855775198195269646) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293461) (lf 122059750096976) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 8264979109117012951084) (lf 12550627467) (lf 12550627467)) (node (lf 1876165) (lf 1044959917650018318) (lf 1876165) (lf 1876165)) (node (lf 614443) (lf 6789095455934860443670) (lf 614443) (lf 614443)) (lf 3342663)) (node (node (lf 8412526037914533249156) (lf 8265123228703135580212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712209) (lf 124805576359972) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 114359544709146) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 94566925910060) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 9298194940028278063156) (lf 7046766629) (lf 7046766629)) (node (lf 16443449493) (lf 11811971120) (lf 16443449493) (lf 16443449493)) (node (lf 2056419) (lf 104464342548512) (lf 2056419) (lf 2056419))) (node (node (lf 5033271307) (lf 138546787041287) (lf 5033271307) (lf 5033271307)) (node (lf 132503030833321) (lf 8486529196882861523002) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825498701915) (lf 91268860657676) (lf 69825498701915) (lf 69825498701915)) (node (lf 14020088513050675347516) (lf 882806686598266936) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10182836929063844724740) (lf 1080990363332509798) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104749883086422042) (lf 9298276029010826690656) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1908841) (lf 108861181181966) (lf 1908841) (lf 1908841)) (lf 3522861)) (node (node (lf 6375563287) (lf 8412724198492798189612) (lf 6375563287) (lf 6375563287)) (node (lf 7047094345) (lf 1022408384944848918) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 8191102048734865047574) (lf 7584194605) (lf 7584194605)) (lf 3539291))) (node (node (node (lf 106501) (lf 1035922481355735084) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 123151745400886) (lf 3959791659) (lf 3959791659)) (node (lf 16577519767) (lf 2056252) (lf 16577519767) (lf 16577519767)) (node (lf 2072821) (lf 747687702123823140) (lf 2072821) (lf 2072821))) (node (node (lf 11610988683) (lf 1135009369739460666) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 1026940568519524430) (lf 1482805) (lf 1482805)) (node (lf 53332690051153) (lf 666610816350584846) (lf 53332690051153) (lf 53332690051153)) (node (lf 1148555360443678942) (lf 13153894460) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1253401) (lf 1135043453861691397) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 9372063014101892137072) (lf 17114325179) (lf 17114325179)) (node (lf 136904835916005) (lf 6789122476433113088020) (lf 136904835916005) (lf 136904835916005)) (lf 3506487)) (node (node (lf 15100813457) (lf 9298239971626505338924) (lf 15100813457) (lf 15100813457)) (node (lf 6107521035) (lf 1022425977399590938) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 108861718052886) (lf 8523751535) (lf 8523751535)) (lf 3359079))) (node (node (node (lf 1630343) (lf 981883680853491717) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1035953265466703926) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950553) (lf 1044959922079203408) (lf 16711950553) (lf 16711950553)) (node (lf 2089207) (lf 122056797306916) (lf 2089207) (lf 2089207))) (node (node (lf 2214731791) (lf 1035947767908483077) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319124) (lf 1135039055815114830) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 827491) (lf 6493974567954688507918) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 14899724382) (lf 3260681) (lf 3260681))) (node (node (lf 12416393365) (lf 9371756731943835041836) (lf 12416393365) (lf 12416393365)) (node (lf 1017924579749298371) (lf 15234859020) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 8855486620552901755048) (lf 9932603412) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309885)) (node (node (lf 88253503491431971867082756) (lf 8412553066105004310580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129756332376204) (lf 124805307924512) (lf 129756332376204) (lf 129756332376204)) (node (lf 13577312605488510992432) (lf 90170288537626) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539313))) (node (node (node (lf 1646727) (lf 1135006071070359604) (lf 1646727) (lf 1646727)) (node (lf 3288686631) (lf 1035930175722340410) (lf 3288686631) (lf 3288686631)) (node (lf 104576584825608357357961290) (lf 6051171644292049518604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531563521933496) (lf 11140825126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11879587985) (lf 1117015861950873696) (lf 11879587985) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 9298239996915272777818) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8707908163813707907236) (lf 792711603769704462) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 127557845188696) (lf 3227927) (lf 3227927))) (node (node (lf 10805797013) (lf 9150422824656682041388) (lf 10805797013) (lf 10805797013)) (node (lf 12027628456416746422278) (lf 1022401787740766228) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056429) (lf 84672461881366) (lf 2056429) (lf 2056429)) (lf 3490127)) (node (node (lf 3691323431) (lf 9150566944242804670516) (lf 3691323431) (lf 3691323431)) (node (lf 12396644407632502259728) (lf 1022413883576811558) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958547) (lf 122056126218266) (lf 958547) (lf 958547)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 94566926106668) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 9372026952319524274228) (lf 11342766245) (lf 11342766245)) (node (lf 16376332436) (lf 101161714024504) (lf 16376332436) (lf 16376332436)) (node (lf 2007157) (lf 104464342810656) (lf 2007157) (lf 2007157))) (node (node (lf 10403045515) (lf 981886982408585274) (lf 10403045515) (lf 10403045515)) (node (lf 16174686353) (lf 9371972912422530613306) (lf 16174686353) (lf 16174686353)) (node (lf 8523620447) (lf 828739301277106188) (lf 8523620447) (lf 8523620447)) (node (lf 139105000128748) (lf 108863999754296) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12147925139) (lf 1135033558256893957) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998078634) (lf 9298194966416557129828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642343) (lf 999877188910809102) (lf 66528037642343) (lf 66528037642343)) (lf 3457327)) (node (node (lf 1288081172622163982) (lf 9298167914032467279916) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 14564270279) (lf 1022425977131155478) (lf 14564270279) (lf 14564270279)) (node (lf 16175177957) (lf 7969822184643240591382) (lf 16175177957) (lf 16175177957)) (lf 3342685))) (node (node (node (lf 1155205) (lf 1116987274514333740) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 138546787237942) (lf 3959775267) (lf 3959775267)) (node (lf 135254427353238) (lf 2056382) (lf 135254427353238) (lf 135254427353238)) (node (lf 2007221) (lf 96768029491236) (lf 2007221) (lf 2007221))) (node (node (lf 11611021453) (lf 125353386082382) (lf 11611021453) (lf 11611021453)) (node (lf 31339638464533) (lf 1144034160575987790) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555800657) (lf 855766402102116366) (lf 53332555800657) (lf 53332555800657)) (node (lf 9408965512754617893054) (lf 753724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5972893719) (lf 1144050653250650119) (lf 5972893719) (lf 5972893719)) (node (lf 12819243169) (lf 1022398488668962828) (lf 12819243169) (lf 12819243169)) (node (lf 132506789404841) (lf 87970862596116) (lf 132506789404841) (lf 132506789404841)) (lf 3227961)) (node (node (lf 87650737709102135901454371) (lf 9372080991117006307372) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14698504387) (lf 15234973722) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 999881586957320214) (lf 7449927759) (lf 7449927759)) (lf 3260777))) (node (node (node (lf 598023) (lf 1008905281503756340) (lf 598023) (lf 598023)) (node (lf 59927477723173) (lf 1144039658134208566) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101272265) (lf 16846094424) (lf 15101272265) (lf 15101272265)) (node (lf 66527500640313) (lf 96768163708966) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288473613) (lf 1135026961791287386) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 8412724223781565628506) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892579) (lf 8191075022739054264334) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 114362497499206) (lf 3244301) (lf 3244301))) (node (node (lf 14564139161) (lf 1008900880973873196) (lf 14564139161) (lf 14564139161)) (node (lf 1459221259681832964) (lf 1022405085873045518) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 909421) (lf 8560226080294565445652) (lf 909421) (lf 909421)) (lf 3195205)) (node (node (lf 125905692565667) (lf 9297996781644673400884) (lf 125905692565667) (lf 125905692565667)) (node (lf 52232238784583) (lf 16845635616) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507191877809) (lf 8560117997202043240474) (lf 132507191877809) (lf 132507191877809)) (lf 3375481))) (node (node (node (lf 1646725) (lf 9060335670) (lf 1646725) (lf 1646725)) (node (lf 1360147563826987046) (lf 1144016568389845050) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 122610245001371) (lf 78074720927756) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056315) (lf 8560118009296671146032) (lf 2056315) (lf 2056315))) (node (node (lf 1543675923) (lf 1144037459715145824) (lf 1543675923) (lf 1543675923)) (node (lf 12416622761) (lf 9372081016405773746266) (lf 12416622761) (lf 12416622761)) (node (lf 65427854647335) (lf 8560117990604973473806) (lf 65427854647335) (lf 65427854647335)) (lf 3211553)) (node (node (lf 87971266199692) (lf 1008900880974069804) (lf 87971266199692) (lf 87971266199692)) (node (lf 15503794375) (lf 1022413882368851988) (lf 15503794375) (lf 15503794375)) (node (lf 2056431) (lf 7305631311597431685142) (lf 2056431) (lf 2056431)) (lf 3342673)) (node (node (lf 88859811120682653817520134) (lf 8486511179185817124916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101206729) (lf 1022425978204897318) (lf 15101206729) (lf 15101206729)) (node (lf 974899) (lf 90170691190816) (lf 974899) (lf 974899)) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 126455045701766) (lf 8486529193584326639668) (lf 126455045701766) (lf 126455045701766)) (node (lf 132506252353737) (lf 15235072038) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023669) (lf 855780696961450016) (lf 2023669) (lf 2023669))) (node (node (lf 1646745) (lf 131948911968261) (lf 1646745) (lf 1646745)) (node (lf 3288703017) (lf 9298140900131284402234) (lf 3288703017) (lf 3288703017)) (node (lf 1126021967331803290) (lf 82472767504396) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072827) (lf 107763951239216) (lf 2072827) (lf 2072827))) (node (node (lf 10403094675) (lf 1117018060839911524) (lf 10403094675) (lf 10403094675)) (node (lf 1116994424494424216) (lf 9371972933313251541088) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 128108608413863) (lf 9529950222) (lf 128108608413863) (lf 128108608413863)) (lf 3195173)) (node (node (lf 2214813719) (lf 1144008871808450604) (lf 2214813719) (lf 2214813719)) (node (lf 5436416071) (lf 1022431474555158548) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 87970996813846) (lf 2056395) (lf 2056395)) (lf 3293529))) (node (node (node (lf 1335435) (lf 1008900880973791239) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 981886979388424246) (lf 12416524453) (lf 12416524453)) (node (lf 14967054487) (lf 1044959920468590648) (lf 14967054487) (lf 14967054487)) (node (lf 8389566517) (lf 108862389141536) (lf 8389566517) (lf 8389566517))) (node (node (lf 7453250302387237781643) (lf 1026922978682372154) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 9150666026733141884986) (lf 3959873587) (lf 3959873587)) (node (lf 15101321435) (lf 114358605185036) (lf 15101321435) (lf 15101321435)) (node (lf 14093884496544902529118) (lf 12348784696) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12147957909) (lf 1117024657909678192) (lf 12147957909) (lf 12147957909)) (node (lf 33539064504365) (lf 9372081021903331885156) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500738601) (lf 675621311992741908) (lf 66527500738601) (lf 66527500738601)) (lf 3326257)) (node (node (lf 6509830161) (lf 9298185928430976794668) (lf 6509830161) (lf 6509830161)) (node (lf 14564335817) (lf 1044959918186889238) (lf 14564335817) (lf 14564335817)) (node (lf 1941733) (lf 891795194289553430) (lf 1941733) (lf 1941733)) (lf 3473761))) (node (node (node (lf 122887) (lf 1144008872412823596) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 1135026961187029046) (lf 12550758563) (lf 12550758563)) (node (lf 1549304248486395928) (lf 124807858061382) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 8523800679) (lf 90166127984676) (lf 8523800679) (lf 8523800679))) (node (node (lf 647183) (lf 136348502523982) (lf 647183) (lf 647183)) (node (lf 93091568025196665124454420) (lf 1144037459110920270) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12986944728738600517664) (lf 82472901722126) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3482023) (lf 972891881472720976) (lf 3482023) (lf 3482023))) (node (node (lf 5972959257) (lf 810742496161595436) (lf 5972959257) (lf 5972959257)) (node (lf 12752126112) (lf 1022413881831981068) (lf 12752126112) (lf 12752126112)) (node (lf 132506789388457) (lf 91269397528596) (lf 132506789388457) (lf 132506789388457)) (lf 3440955)) (node (node (lf 12013854883) (lf 1080962874132054068) (lf 12013854883) (lf 12013854883)) (node (lf 15906513093) (lf 1022413883174158368) (lf 15906513093) (lf 15906513093)) (node (lf 16175194343) (lf 6125039693076896153626) (lf 16175194343) (lf 16175194343)) (lf 3539307))) (node (node (node (lf 335897) (lf 1035926877187244037) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 1144046255204073526) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930329) (lf 1044959923018727518) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543862660726840) (lf 11140562982) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9731956877) (lf 1026943869403299936) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 9371954915616207143002) (lf 31339772813353) (lf 31339772813353)) (node (lf 107598678076773038304280644) (lf 738668410388643854) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195157) (lf 118761215164496) (lf 3195157) (lf 3195157))) (node (node (lf 6107389979) (lf 1144008871808253996) (lf 6107389979) (lf 6107389979)) (node (lf 1646789) (lf 1022431474152505358) (lf 1646789) (lf 1646789)) (node (lf 909387) (lf 122055723565076) (lf 909387) (lf 909387)) (lf 3211591)) (node (node (lf 125906229502117) (lf 1116991671688085556) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644900102929465358) (lf 124807321780260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919587504) (lf 10335256602) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 810742499852582956) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 9371972909123995729972) (lf 3825541159) (lf 3825541159)) (node (lf 6107586579) (lf 1022431476434206768) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 7969822190140798730272) (lf 2056439) (lf 2056439))) (node (node (lf 1006739467) (lf 136348368306230) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 9150593969139103825978) (lf 7583703057) (lf 7583703057)) (node (lf 191323345518685) (lf 7231862344203410636812) (lf 191323345518685) (lf 191323345518685)) (node (lf 2072701) (lf 11811913776) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 1135032459483644004) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281242) (lf 9150666047623862812768) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8781695141208057757862) (lf 999903580411117582) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162407)) (node (node (lf 6375612439) (lf 9150566939844758159404) (lf 6375612439) (lf 6375612439)) (node (lf 5973286981) (lf 16845537300) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 90170020102166) (lf 1941613) (lf 1941613)) (lf 3440987))) (node (node (node (lf 1597603) (lf 1026915279751708679) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 1116994970222805046) (lf 15637881001) (lf 15637881001)) (node (lf 16577716423) (lf 124808529051708) (lf 16577716423) (lf 16577716423)) (node (lf 2040053) (lf 8560289137286418513952) (lf 2040053) (lf 2040053))) (node (node (lf 1206988890263601156) (lf 1080966174210916410) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12550824099) (lf 9372062984415078187066) (lf 12550824099) (lf 12550824099)) (node (lf 139653010940122) (lf 666610814203101198) (lf 139653010940122) (lf 139653010940122)) (node (lf 14093884496544902529118) (lf 118760007204924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3691175955) (lf 1135039056419192944) (lf 3691175955) (lf 3691175955)) (node (lf 1423171021246464044) (lf 9298276032309361573990) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 108807751456828358694338600) (lf 82473304375316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359031)) (node (node (lf 1319057) (lf 9298194935630231552044) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 1022407285701640218) (lf 1663051) (lf 1663051)) (node (lf 1941677) (lf 107762206408726) (lf 1941677) (lf 1941677)) (lf 3391845))) (node (node (node (lf 1171591) (lf 837768495797583924) (lf 1171591) (lf 1171591)) (node (lf 33538393350187) (lf 1117015860944044086) (lf 33538393350187) (lf 33538393350187)) (node (lf 2040025) (lf 16845946950) (lf 2040025) (lf 2040025)) (node (lf 16712130791) (lf 114360215797796) (lf 16712130791) (lf 16712130791))) (node (node (lf 9597698182) (lf 1008926172358901850) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025317) (lf 1117019159478976590) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709958062240) (lf 693632414114856974) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178761) (lf 14497071192) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 8855247897879028072492) (lf 12416393367) (lf 12416393367)) (node (lf 5570650179) (lf 124803965747212) (lf 5570650179) (lf 5570650179)) (node (lf 136905372803241) (lf 8560117993903508357140) (lf 136905372803241) (lf 136905372803241)) (lf 3195197)) (node (node (lf 29140078338083) (lf 837768491972378676) (lf 29140078338083) (lf 29140078338083)) (node (lf 129756332376260) (lf 1022425977802244128) (lf 129756332376260) (lf 129756332376260)) (node (lf 1974385) (lf 8191075029336124031002) (lf 1974385) (lf 1974385)) (lf 3441009))) (node (node (node (lf 1187975) (lf 1116991672560844852) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 981886979388588090) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133398278171) (lf 15571116136) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905641238713) (lf 108862791794726) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805715085) (lf 1117015860944044037) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 8855473103149164445786) (lf 66524279136281) (lf 66524279136281)) (node (lf 128108474179749) (lf 747675609643401230) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326229) (lf 127557308317776) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 8412553061706957799468) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 15234875406) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 855768601662275606) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408207)) (node (node (lf 8412526040113556504708) (lf 8412697181293080428596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750412361) (lf 1044959919126413348) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085497268139327664) (lf 118757591285786) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567060127788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 9371981916323250487348) (lf 3825606697) (lf 3825606697)) (node (lf 16443285653) (lf 15235153968) (lf 16443285653) (lf 16443285653)) (node (lf 2056371) (lf 10737909792) (lf 2056371) (lf 2056371))) (node (node (lf 1812062219) (lf 138547525812278) (lf 1812062219) (lf 1812062219)) (node (lf 11879686289) (lf 8855464078357723643962) (lf 11879686289) (lf 11879686289)) (node (lf 6510338139) (lf 6789194529629104635916) (lf 6510338139) (lf 6510338139)) (node (lf 14020088513050675216444) (lf 101161244262456) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1243022085866012676) (lf 1080990363466727526) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015911276715) (lf 9372063005305799114848) (lf 105015911276715) (lf 105015911276715)) (node (lf 62129454243941) (lf 114358739402766) (lf 62129454243941) (lf 62129454243941)) (lf 3359023)) (node (node (lf 6375563279) (lf 8486511174787770613804) (lf 6375563279) (lf 6375563279)) (node (lf 7047159881) (lf 1022413882503069718) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 91269531746326) (lf 8389501029) (lf 8389501029)) (lf 3195229))) (node (node (node (lf 172037) (lf 1080958477495304236) (lf 172037) (lf 172037)) (node (lf 352291) (lf 125351037091894) (lf 352291) (lf 352291)) (node (lf 135254830153926) (lf 124807858864198) (lf 135254830153926) (lf 135254830153926)) (node (lf 16980549813) (lf 91270471270436) (lf 16980549813) (lf 16980549813))) (node (node (lf 1155211) (lf 1144016568994218042) (lf 1155211) (lf 1155211)) (node (lf 33538930286629) (lf 1080983764853276750) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332690051105) (lf 81373390077966) (lf 53332690051105) (lf 53332690051105)) (node (lf 1148555360443678910) (lf 13288128572) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1677910037) (lf 1135043454465704056) (lf 1677910037) (lf 1677910037)) (node (lf 17047216314) (lf 9372081028500401651824) (lf 17047216314) (lf 17047216314)) (node (lf 128108608659657) (lf 855771900062990356) (lf 128108608659657) (lf 128108608659657)) (lf 3522871)) (node (node (lf 1335331) (lf 9372026947921477763116) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1022431474957811738) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 8560226081394077073430) (lf 7584211023) (lf 7584211023)) (lf 3424615))) (node (node (node (lf 139271) (lf 981883683739484212) (lf 139271) (lf 139271)) (node (lf 33538393350157) (lf 1080989262411497526) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101272217) (lf 15235416144) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 127554355527716) (lf 2023655) (lf 2023655))) (node (node (lf 3288473615) (lf 1035947770123173978) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 1144046255204073550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 843875) (lf 6789122473134578204686) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 15570813032) (lf 3293449) (lf 3293449))) (node (node (lf 14563877013) (lf 837764092583657516) (lf 14563877013) (lf 14563877013)) (node (lf 1613893) (lf 16845471756) (lf 1613893) (lf 1613893)) (node (lf 9150634525732254580904) (lf 12751896596) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 8486340042399976734772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129755929673868) (lf 1044959918857977888) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225344864161882050265136) (lf 91269800181786) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3391859))) (node (node (node (lf 1187973) (lf 1144013270325116980) (lf 1187973) (lf 1187973)) (node (lf 3288686607) (lf 1080966172667134010) (lf 3288686607) (lf 3288686607)) (node (lf 104576584825608357357961242) (lf 6493893502061884063756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521802424) (lf 122056931524646) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14027071633) (lf 1135030260326170720) (lf 14027071633) (lf 14027071633)) (node (lf 11511308765289750364184) (lf 9372026973210245202010) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9003074083391570215076) (lf 96766553096206) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408159) (lf 14898937948) (lf 3408159) (lf 3408159))) (node (node (lf 10805797005) (lf 9297996777246626889772) (lf 10805797005) (lf 10805797005)) (node (lf 12027736542807803314182) (lf 1022405086275698708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941707) (lf 6493974572352735019030) (lf 1941707) (lf 1941707)) (lf 3211601)) (node (node (lf 6912548903) (lf 9298140896832749518900) (lf 6912548903) (lf 6912548903)) (node (lf 12396716465226540187664) (lf 1022418281623388198) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958515) (lf 127553684439066) (lf 958515) (lf 958515)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 94567060324396) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 9298276004821570879540) (lf 11879653543) (lf 11879653543)) (node (lf 134154915709076) (lf 124806918275128) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389599349) (lf 999903581619077152) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 1008908577555300357) (lf 11476787339) (lf 11476787339)) (node (lf 1080961228892078224) (lf 8855473085556978401338) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 69825364451407) (lf 101164465455116) (lf 69825364451407) (lf 69825364451407)) (node (lf 16980590836) (lf 8560226100085774745656) (lf 16980590836) (lf 16980590836))) (node (node (lf 1220755) (lf 1135033558861054054) (lf 1220755) (lf 1220755)) (node (lf 1126004372998078618) (lf 9150666049822886068324) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500755017) (lf 9530212366) (lf 66527500755017) (lf 66527500755017)) (lf 3506479)) (node (node (lf 1288081172622131214) (lf 9371954890327439704108) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 15638012103) (lf 1022431474689376278) (lf 15638012103) (lf 15638012103)) (node (lf 16980517101) (lf 8560117995003019984918) (lf 16980517101) (lf 16980517101)) (lf 3318163))) (node (node (node (lf 1220741) (lf 1116987273641295879) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 1008926169741606966) (lf 3959775243) (lf 3959775243)) (node (lf 135254830006422) (lf 15235317828) (lf 135254830006422) (lf 135254830006422)) (node (lf 2023543) (lf 828752495416639524) (lf 2023543) (lf 2023543))) (node (node (lf 1417357) (lf 126450682937349) (lf 1417357) (lf 1417357)) (node (lf 33538661720085) (lf 1026943867054456910) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555800609) (lf 7305586271203111387150) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 14898937916) (lf 3162371) (lf 3162371))) (node (node (lf 2214797333) (lf 1144052852743716988) (lf 2214797333) (lf 2214797333)) (node (lf 12416589985) (lf 1022399588180606988) (lf 12416589985) (lf 12416589985)) (node (lf 136904835915977) (lf 7231862348601457147924) (lf 136904835915977) (lf 136904835915977)) (lf 3277113)) (node (node (lf 11208532131) (lf 837768490630168628) (lf 11208532131) (lf 11208532131)) (node (lf 14698504331) (lf 16845586458) (lf 14698504331) (lf 14698504331)) (node (lf 909415) (lf 10067083286) (lf 909415) (lf 909415)) (lf 3309929))) (node (node (node (lf 335877) (lf 1008905281637974068) (lf 335877) (lf 335877)) (node (lf 90673421238059478307651620) (lf 1080990361923141686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16711950553) (lf 124809468690524) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 828753594928267302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957261) (lf 1135026961925505114) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695334) (lf 8486511200076538052698) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1859779) (lf 8560009904213916385294) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 999907975236386886) (lf 3260685) (lf 3260685))) (node (node (lf 7969822190145161576596) (lf 1026915279751790636) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13490495683) (lf 1022408384407977998) (lf 13490495683) (lf 13490495683)) (node (lf 893027) (lf 114359142055956) (lf 893027) (lf 893027)) (lf 3227973)) (node (node (lf 125906229436579) (lf 9371783757939645825076) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535523106831) (lf 1022408385884373028) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856689) (lf 101165404979226) (lf 132507057856689) (lf 132507057856689)) (lf 3408249))) (node (node (node (lf 1253521) (lf 119855827861558) (lf 1253521) (lf 1253521)) (node (lf 1360147563826987022) (lf 8265123232001670463546) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 137453853434058) (lf 6051198665889813790732) (lf 137453853434058) (lf 137453853434058)) (node (lf 1024123) (lf 101166881374256) (lf 1024123) (lf 1024123))) (node (node (lf 1812111379) (lf 1035953265466703877) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 8486529217773582450784) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563847118798918) (lf 101164599672846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244321)) (node (node (lf 10738679956) (lf 1026915279751987244) (lf 10738679956) (lf 10738679956)) (node (lf 15503777987) (lf 1022418280415428628) (lf 15503777987) (lf 15503777987)) (node (lf 1958091) (lf 7969714098252183502870) (lf 1958091) (lf 1958091)) (lf 3178841)) (node (node (lf 92370185240710) (lf 8855446060660679245876) (lf 92370185240710) (lf 92370185240710)) (node (lf 16174948553) (lf 1022431475763118118) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 8560036935707285307424) (lf 811091) (lf 811091)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 8855464075059188760628) (lf 1384489) (lf 1384489)) (node (lf 132506252353681) (lf 16845684774) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056437) (lf 792721501521838112) (lf 2056437) (lf 2056437))) (node (node (lf 1646761) (lf 131950321729590) (lf 1646761) (lf 1646761)) (node (lf 3288702993) (lf 8412724206189379584058) (lf 3288702993) (lf 3288702993)) (node (lf 68725987057755) (lf 84671790792716) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089211) (lf 108863462883376) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 1117018059967332359) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 8855473106447699329120) (lf 1531963) (lf 1531963)) (node (lf 135805189808295) (lf 936853185627815950) (lf 135805189808295) (lf 135805189808295)) (lf 3227941)) (node (node (lf 2214813711) (lf 8265123224305089069100) (lf 2214813711) (lf 2214813711)) (node (lf 5973286983) (lf 124804502618132) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 6789140491931134230550) (lf 2056363) (lf 2056363)) (lf 3342681))) (node (node (node (lf 1597579) (lf 1008900883591462956) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 1008908577555300406) (lf 15637749925) (lf 15637749925)) (node (lf 16577667271) (lf 15235219512) (lf 16577667271) (lf 16577667271)) (node (lf 7852564533) (lf 114359947362336) (lf 7852564533) (lf 7852564533))) (node (node (lf 1155085) (lf 1035930177802911802) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 9298239979323086733370) (lf 12550840499) (lf 12550840499)) (node (lf 140202833862875) (lf 9395994636) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884832141422) (lf 122058139484216) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1482901) (lf 1117024657037197319) (lf 1482901) (lf 1482901)) (node (lf 68723570860085) (lf 9150666050922397696102) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642313) (lf 855766402504769556) (lf 66528037642313) (lf 66528037642313)) (lf 3375413)) (node (node (lf 1297089471455625232) (lf 9371972904725949218860) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638077641) (lf 15234940950) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 10066821142) (lf 15906676909) (lf 15906676909)) (lf 3490145))) (node (node (node (lf 188423) (lf 98964972421172) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 1144034160575987766) (lf 12550758539) (lf 12550758539)) (node (lf 12691900407449987383320) (lf 1022439174492110918) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800631) (lf 999889283538452516) (lf 8523800631) (lf 8523800631))) (node (node (lf 79174434898054) (lf 138547391594574) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973740197) (lf 1135032458745249870) (lf 101716973740197) (lf 101716973740197)) (node (lf 12986944728738600452128) (lf 5903651735997144842254) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3514795) (lf 114361960726608) (lf 3514795) (lf 3514795))) (node (node (lf 5973155865) (lf 8043591158634331406380) (lf 5973155865) (lf 5973155865)) (node (lf 12349472928) (lf 1022418279878557708) (lf 12349472928) (lf 12349472928)) (node (lf 136904835899593) (lf 96766955749396) (lf 136904835899593) (lf 136904835899593)) (lf 3473723)) (node (node (lf 12013887651) (lf 1116991671687888948) (lf 12013887651) (lf 12013887651)) (node (lf 14027366541) (lf 1022418281220735008) (lf 14027366541) (lf 14027366541)) (node (lf 17114734831) (lf 6789122479731647971354) (lf 17114734831) (lf 17114734831)) (lf 3285391))) (node (node (node (lf 598041) (lf 1035926879402246196) (lf 598041) (lf 598041)) (node (lf 130304007577765) (lf 1135043453861691446) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794139) (lf 14898978910) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 104464745463846) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805715087) (lf 1035951066443415557) (lf 10805715087) (lf 10805715087)) (node (lf 31339772813337) (lf 8486529214475047567450) (lf 31339772813337) (lf 31339772813337)) (node (lf 107598678076773038304280612) (lf 8191093037137563779086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227925) (lf 999913472794525776) (lf 3227925) (lf 3227925))) (node (node (lf 12550627475) (lf 837764093925867564) (lf 12550627475) (lf 12550627475)) (node (lf 15369576645) (lf 124804099964942) (lf 15369576645) (lf 15369576645)) (node (lf 909355) (lf 127553281785876) (lf 909355) (lf 909355)) (lf 3227975)) (node (node (lf 6641602578041397330052) (lf 1135006070466002996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364644900102929432590) (lf 1022425978070679588) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8892402629997261095088) (lf 999903581216423962) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 810742494416699399) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 8855473082258443518004) (lf 7046766631) (lf 7046766631)) (node (lf 16443449541) (lf 1022435874480783408) (lf 16443449541) (lf 16443449541)) (node (lf 2023651) (lf 8560118000500578123808) (lf 2023651) (lf 2023651))) (node (node (lf 1812045835) (lf 136348502523958) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914660876304) (lf 9298167921729048674362) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1826911) (lf 8191093036038052151308) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 122057602613296) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 1144039658604183652) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446215706) (lf 9298240000213807661152) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 9076843046387410583718) (lf 12751847438) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309863)) (node (node (lf 6375612431) (lf 9298140892434703007788) (lf 6375612431) (lf 6375612431)) (node (lf 7047028805) (lf 1022405086409916438) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 747680005542428694) (lf 7584194661) (lf 7584194661)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 1026915282100977708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1135009369000722486) (lf 1400875) (lf 1400875)) (node (lf 14966907031) (lf 15234465852) (lf 14966907031) (lf 14966907031)) (node (lf 16712114357) (lf 122056528871456) (lf 16712114357) (lf 16712114357))) (node (node (lf 1206988890464952324) (lf 1116994971229945914) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12550824083) (lf 9372080998813587701818) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 855765302590472206) (lf 1843297) (lf 1843297)) (node (lf 140204310257855) (lf 127556100358204) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256632912558071889926) (lf 1135039055815114759) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1423205656064114740) (lf 9372081023002843512934) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 108807751488355205487591464) (lf 693635710502256660) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424567)) (node (node (lf 15100813457) (lf 9371981911925203976236) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 1022413882771505178) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 891795195766030358) (lf 1957999) (lf 1957999)) (lf 3424613))) (node (node (node (lf 1237127) (lf 98964972617780) (lf 1237127) (lf 1237127)) (node (lf 33538124898341) (lf 1135030259721961526) (lf 33538124898341) (lf 33538124898341)) (node (lf 1777817) (lf 1022435876628267088) (lf 1777817) (lf 1777817)) (node (lf 2040055) (lf 118758262374436) (lf 2040055) (lf 2040055))) (node (node (lf 1187857) (lf 1026940570734198874) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 1135033558256894030) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709957996704) (lf 84671925010446) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211529) (lf 122058542137436) (lf 3211529) (lf 3211529))) (node (node (lf 14563877015) (lf 9150395803058917769260) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 1022439170599796748) (lf 13356277955) (lf 13356277955)) (node (lf 9150666052579048063176) (lf 101165002326036) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244349)) (node (node (lf 29140078370853) (lf 8043618184630142189620) (lf 29140078370853) (lf 29140078370853)) (node (lf 114362766885004) (lf 1022431475360464928) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129454063665) (lf 8560009910810986151962) (lf 62129454063665) (lf 62129454063665)) (lf 3457393))) (node (node (node (lf 1253511) (lf 1116991671687872519) (lf 1253511) (lf 1253511)) (node (lf 1062944631225090188) (lf 1008908577555464250) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398212635) (lf 16846225512) (lf 51133398212635) (lf 51133398212635)) (node (lf 136904835801273) (lf 8560226090190170095654) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456909) (lf 1117015861816655968) (lf 11879456909) (lf 11879456909)) (node (lf 66524279119913) (lf 9298194960918998990938) (lf 66524279119913) (lf 66524279119913)) (node (lf 9003074085041039229124) (lf 8191102044336818536462) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 14496268376) (lf 3162391) (lf 3162391))) (node (node (lf 14698373275) (lf 8486340038001930223660) (lf 14698373275) (lf 14698373275)) (node (lf 56630151028807) (lf 16845488142) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958125) (lf 693636812161368086) (lf 1958125) (lf 1958125)) (lf 3440975)) (node (node (lf 8412526040113757855876) (lf 8486484157588052852788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 62128917192783) (lf 15235055652) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 999883785980575770) (lf 974965) (lf 974965)) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 837764097616855084) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 9150666023434607001652) (lf 7046832169) (lf 7046832169)) (node (lf 16376332484) (lf 11812167728) (lf 16376332484) (lf 16376332484)) (node (lf 1859763) (lf 936853186835775520) (lf 1859763) (lf 1859763))) (node (node (lf 9597722763) (lf 139647037456438) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 9150611983537613340730) (lf 16174686381) (lf 16174686381)) (node (lf 69825498701903) (lf 8191147079233580695564) (lf 69825498701903) (lf 69825498701903)) (node (lf 14020088513050138345532) (lf 12348522552) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1243022086067363844) (lf 1117019159478976517) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 105015911276699) (lf 9372081019704308629600) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500755045) (lf 972855591012335630) (lf 66527500755045) (lf 66527500755045)) (lf 3408175)) (node (node (lf 6375530511) (lf 8855446056262632734764) (lf 6375530511) (lf 6375530511)) (node (lf 13490512069) (lf 1022418280549646358) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 96767089967126) (lf 7315693613) (lf 7315693613)) (lf 3277149))) (node (node (node (lf 303109) (lf 1080958477629521964) (lf 303109) (lf 303109)) (node (lf 483371) (lf 131948912164918) (lf 483371) (lf 483371)) (node (lf 122060287819926) (lf 124808529952848) (lf 122060287819926) (lf 122060287819926)) (node (lf 2007269) (lf 6789194542823244169252) (lf 2007269) (lf 2007269))) (node (node (lf 11611021453) (lf 119855827861582) (lf 11611021453) (lf 11611021453)) (node (lf 33538930286613) (lf 1117012562409111630) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332690018337) (lf 5903633721598635327502) (lf 53332690018337) (lf 53332690018337)) (node (lf 1148555360443547838) (lf 13959299132) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214797335) (lf 1135043453861691399) (lf 2214797335) (lf 2214797335)) (node (lf 12819308721) (lf 9372081032898448162936) (lf 12819308721) (lf 12819308721)) (node (lf 136905372803303) (lf 7674566191972782178324) (lf 136905372803303) (lf 136905372803303)) (lf 3178809)) (node (node (lf 2617548835) (lf 9298276000423524368428) (lf 2617548835) (lf 2617548835)) (node (lf 1794251) (lf 124804905271322) (lf 1794251) (lf 1794251)) (node (lf 925807) (lf 114359276273686) (lf 925807) (lf 925807)) (lf 3457383))) (node (node (node (lf 204807) (lf 981883680853491719) (lf 204807) (lf 204807)) (node (lf 59927477755949) (lf 1117018059967332406) (lf 59927477755949) (lf 59927477755949)) (node (lf 16711885001) (lf 124809066020952) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 6789194543922755797030) (lf 2039929) (lf 2039929))) (node (node (lf 5435957263) (lf 1117012563281772634) (lf 5435957263) (lf 5435957263)) (node (lf 1098977826827436180) (lf 1135043453861691470) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 811043) (lf 855771899660337166) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 122058944790596) (lf 3326217) (lf 3326217))) (node (node (lf 12416458905) (lf 94563234922540) (lf 12416458905) (lf 12416458905)) (node (lf 1459205866317692932) (lf 1022398488803180558) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9150666052579047833768) (lf 107762072190996) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)) (node (node (lf 88255274414891845003001860) (lf 8855274923874838855732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129756332327052) (lf 10738229280) (lf 129756332327052) (lf 129756332327052)) (node (lf 13577312605488510795824) (lf 96767358402586) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3424627))) (node (node (node (lf 1253509) (lf 102263507337270) (lf 1253509) (lf 1253509)) (node (lf 3288653839) (lf 1116994970222968890) (lf 3288653839) (lf 3288653839)) (node (lf 104576584825608357357895706) (lf 639588116927201292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531562716496056) (lf 127554489745446) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14027202705) (lf 1135030260460388448) (lf 14027202705) (lf 14027202705)) (node (lf 11511308765289750265880) (lf 9298276025712291807322) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892455) (lf 828740400788733966) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 15570108508) (lf 3490079) (lf 3490079))) (node (node (lf 10403094669) (lf 9371783753541599313964) (lf 10403094669) (lf 10403094669)) (node (lf 12027736546106405347334) (lf 1022407285298987028) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941675) (lf 6789122477532624715798) (lf 1941675) (lf 1941675)) (lf 3244369)) (node (node (lf 3691307043) (lf 9371927873127721943092) (lf 3691307043) (lf 3691307043)) (node (lf 101553901350691461298454544) (lf 124807321796646) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 6789140497428692369440) (lf 974947) (lf 974947)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 981879285692973100) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 9372062981116543303732) (lf 12416524455) (lf 12416524455)) (node (lf 16376168596) (lf 124807321944120) (lf 16376168596) (lf 16376168596)) (node (lf 8121131109) (lf 12751994912) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624270987) (lf 1008908577555300359) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 9150620990736868098106) (lf 1466419) (lf 1466419)) (node (lf 6376087631) (lf 999876089398919180) (lf 6376087631) (lf 6376087631)) (node (lf 16980590828) (lf 114361557975096) (lf 16980590828) (lf 16980590828))) (node (node (lf 12147925139) (lf 1135033558995271782) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998013082) (lf 9298240002412830916708) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642341) (lf 8560289127390813863950) (lf 66528037642341) (lf 66528037642341)) (lf 3522863)) (node (node (lf 1288081172219478030) (lf 8486529189186280128556) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 14027399365) (lf 1022435872735952918) (lf 14027399365) (lf 14027399365)) (node (lf 1974509) (lf 101165136543766) (lf 1974509) (lf 1974509)) (lf 3375457))) (node (node (node (lf 1351813) (lf 1116987274648551468) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 1026940568519524406) (lf 11611234467) (lf 11611234467)) (node (lf 1777753) (lf 16845930564) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 828752497564123172) (lf 8523817079) (lf 8523817079))) (node (node (lf 1171471) (lf 126452897726542) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1080987063388209230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555735073) (lf 675618015605342222) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227907) (lf 15570108476) (lf 3227907) (lf 3227907))) (node (node (lf 3825410069) (lf 1144052852877934716) (lf 3825410069) (lf 3825410069)) (node (lf 104465954111648) (lf 1022405085738827788) (lf 104465954111648) (lf 104465954111648)) (node (lf 136904835915945) (lf 738671708923527188) (lf 136904835915945) (lf 136904835915945)) (lf 3309881)) (node (node (lf 11476967587) (lf 981883680853508148) (lf 11476967587) (lf 11476967587)) (node (lf 14027415749) (lf 1022407286104293408) (lf 14027415749) (lf 14027415749)) (node (lf 8523735119) (lf 8560289131788860375062) (lf 8523735119) (lf 8523735119)) (lf 3359083))) (node (node (node (lf 598021) (lf 1026919680013271092) (lf 598021) (lf 598021)) (node (lf 90673421184014633310388236) (lf 1135033558256894006) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101272217) (lf 127558583386204) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164280) (lf 8560118003799113007142) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3288604689) (lf 1144034161046044762) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695318) (lf 8855446081551400173658) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1859747) (lf 87970459942926) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 13288308806) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1080958476085542956) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 792711606386950158) (lf 1614019) (lf 1614019)) (node (lf 893003) (lf 118757188632596) (lf 893003) (lf 893003)) (lf 3260741)) (node (node (lf 99517413531813) (lf 981883680853704756) (lf 99517413531813) (lf 99517413531813)) (node (lf 43435743043599) (lf 1022413883442593828) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057660081) (lf 104463939895322) (lf 132507057660081) (lf 132507057660081)) (lf 3424633))) (node (node (node (lf 1384593) (lf 123154362794038) (lf 1384593) (lf 1384593)) (node (lf 1360147563826954254) (lf 8486484160886587736122) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 137453853434010) (lf 81373255860236) (lf 137453853434010) (lf 137453853434010)) (node (lf 1040507) (lf 999895880608219184) (lf 1040507) (lf 1040507))) (node (node (lf 5570207763) (lf 1035953267681312868) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 8855464099248444571744) (lf 16711622837) (lf 16711622837)) (node (lf 108203214782563847118798886) (lf 104463134588942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277089)) (node (node (lf 10738679948) (lf 1035922479140945964) (lf 10738679948) (lf 10738679948)) (node (lf 1035937878814244998) (lf 124804502355988) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958059) (lf 720658409925640214) (lf 1958059) (lf 1958059)) (lf 3211609)) (node (node (lf 1035920284480454790) (lf 9150593965840568942644) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16175079633) (lf 1022435873809694758) (lf 16175079633) (lf 16175079633)) (node (lf 811059) (lf 91270202834976) (lf 811059) (lf 811059)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p29859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f963f8878a9fc70ef41dd802e876b0ee41da802e9e933d243c54fe18b5a3eb27efc16706413f763da88009f630ebc25185930b6619fc7d885a51412134c3ff8fdb8d861f047ecc2310ad93f5e2fc86a49fab137426f802e9fa716a42d28a1d1fa628227d8cfb10d493f4e31186929fa3174c7e7c7ef0fe21f2a7e6cf070f913f2e2c98fb70ba63f2638a87fd0f913f1e2d68f789f8b16cc7e1c67f0d4d3f0626c85a71ef13efe7ce87fa8e3f0ebc4f246c98d921c7a7dec4ff1f771c643dac7e10f693ee611b827a9f6f08c4144827a9f6b15fc2b7826a9f6715fc2bd831a9e173c2c2b64fb18c8e271a7d7c6ad1f3609ea7d6c0bd04dd3eae152830a84eb15842b585d704ea0f927d4c237054a0c4a7d3c14f02611a9633f86a49f4b15fc2b78f2c9f47128c4f24fa181d6032a7cfc7891f3b1ff43f6471b8fa21c6a7cdc71b0fa2200a7ccc6c510061aaa0fec05103f93e5e17b806b1f2b1cf47c9c7c70da53e461a7837e8a07014428181fe85b300fc10d81bd03d50b3e167860b05b13e3e028821d03f93e363728f8b8fd61bea7c4c1070c310176030805d011e02a27c3c2a706353e1621186189f0700f40a980889f0306f40f44f7f8c760b4a7bec3291e5d3dee1cb839907993de634582410b153dde028821f01113dd610a82f280030034000821103a53dce23d858a885b10b430c4f71873210227b7c053073a02227b6ce310b9e389a7b5c3371c113da626d86870ca218627b3c17305ad3d960bc82d69ec70ce419e8e828e0b1fac3824f5f84363d7a7b0c3391cd13d7e02881bd04013d76028821d04051d8e3f487629eb70fec04447438e861fc437a4f598cfa1d043a486cb0d8e1fb43c8847508ee17cc2af86989eaf03140cd4f558d0a168c318869a9ea70c0418180889ea319fc32386ac9e9f0e9c0444f4d8ffa1d027a5c67f054a191c1898f3b0d4d3d2636187fe9e67134c31385971e653d1e2bb831a9e7f0a9c16b4f3189b213ba78ec6891e613c16093817c9e0319fc2df83af0d4a17e42394b2b82ca0c4a565cf070f3d244e5658b271656244c58c8b289df70a9c7804b198c523c42489c49b0cfe3c1454e8efb0d961fb478e87ff0d861d0c48985f50c3618943118a0f16323cfc797830b02be08cc0938181017a26a279fc127065226a40f282ff05b1244e48a89131e7e1a543488329064e16342ca89a9141e2c6405e82ff0c5e13640f2826f05a20b6427a823f0486041c7a0c361005d3cfe48a8913090e2bb41db8f3f0c5a0ca419389a9141e16b405e82ff024e0f540c182d906ca06b4790c1a903be022277dc67f1df53c1624d867f1e0a1fb43658efb8ff63bea782cf210cfe3d047824f4583ca3ce626c836b09e93c1633f8f051e72057c7a285ef0be61aa43ff816f0d862bb43c584749e0b1a2c1908589048226a4782848709062bb27a2c67f02be3ce4348855b0abe1aac3ff816f0d862bb43c584769e830a9c18b8315141e189479289a91e821a442c680bd1e8709b419d817e9e831a2c2438f3115d93c9631285991e813c8633f8f21048226a42e085990d561fec36587ed1e4a0a9c50786251e830cac3494f258d160c7479c8f049e431a2c33f831f06360a9c77d8a0f0ffe1894361878b1e723c847928aec9e73121c79c4f3f8d2616342ca8599163226a405e836b076e0f5279ec67f1e793cbe33f8f2f0d961fb479387430d861ffc79ec6a90d5617bc2ad86929e4f0c342fa8f269e771ffc79bc7f10e853cbe33f87410ff60c342fd86a89e370a8c1854acb95962ca478d861f1632168c30d86a09e373cbc54e8acb16521a1479b8a0f054e18d479d857706423c6c79c4f3b95962ca4350c6850d413cde595849b0c7e19fc35487fb0d961f6c5658b291e6e19841748a5c9e7305bc5764f378ff61b2c3d58685087e18cc35084170b1a168c2d58355163226a479ac4d31e6707442744f2f95962ca4797815f02ca2bb43428f31876e120a797cb2b093618fc33f86a90ffe1b0c3a18acb16523cac50782a3046e0c4a796c0bd04d93cae31a8f118d0a3c42565cb2b0c7e126c33f861d1596121c5768689076e120c0af816f153a1aa43fd87ff0d961b0c3cf87ed0e863c9c19483271352283c2d680bd0c76049c1e9841b03060fac21f81a109913c9e18785610d252b2e595863f093619fc79387ed0d961fec5654f298d160c6a793c61d1656195c33f86910d2a16342ca8599163226a426c8f27153a0c9c50780bd0c72079413884f109ea0a441d185569e4f1a2c78d8aed076e05bc2414f258d1605bc18f4f238cfe1e243c586cb0d861fb43ff86910ab61a92790c68b0cfe3c743fd86cb0fda1a442af859908ee26a40af8241063d3c7633f8efa9e372cac33f849b0c7e1aa43ff86c30e861e2c78d8f15153a29743fd86cb0fda1f6c78b8b290c3a1a4478e858d0b2a182c30b82a71632283c1b582e909de144c32f4f1582ca08dc78a84749e3f1a1434f4f1d8d16187478286911352157c120847702be0c8278dc4871e332ca478bc6851e253c5630083129e2716a477e4f118b521a82787c67f0b8208c43538f0d8ada1ffc785c7f10f813c263408165061d3c1e3fe87fa9e0b1664348861b0c4a18745078b271e070bfc780c12705a53bfe34585771dfb18cc3504efb94ba191c565c6a50b7e2b2a2a8c6c71009153e2a780870aa1) (ReplayFast.packedGroup 6 0x3e8481946d99f161b62819c67b0d0e1a2481482031833301c5b782771831101e2038088a053134c46e893f123e0ffc2dc8645112a23dc0fc8493205213fa818c2a3054a2722397c7e10e5d40be31387d78fc21f5c301502d8fb21e02431c61510be1834303844d0cea0c0c43150278c8a16e421d9027087140a67ee86aca04f123c1b686ad1fba13f2431c5370c1a181c33a83371fb23d7448f8863112931be3db8746987f11640444bf98eea2fc63f586d891a3056407980888c2b161c42f86130c1a15ec30385e50bc619cc813822901ee18545f880891eee014c28588d1123d185630a8bf1807e01046378bf109c630fa5c6c329064e203230ac0f70c0e18343398229204e184c2bd868b01123ddc01080530a160bfc14b83370c2a23444548867106607441938e4291a331bc60384f91899218e0fc8bf88b0f217c309860d0af6181c81485870a8217942f184ef0ce613c411480f700820224010861584520bfc14b81e68b0f217c2bd86150b0e08a42a685e490bf18342bd86070a96178c1d286708b0f18548148587171a1a2c619829b10bd161e30a90290b0e15ec34585e9205e30cc42f80f104da0bfc43188d113a5218e193902c90bf0bfc4318f5311460c9c42f4863914a0c9c431502f921624342018088a04703d40444615a052183430386730a9a152c30a4b8d921624347ec4615985230cc8118615064a0c9c15b89a5205e2e32811c57b0d16229445190232066022230ac6150b0e15ec303902d05a600f4818890d01123f64819c5e901ea0d1a818c329007a40bc41780891fb206b41a3502f8b0e0a5c1a3817904d940b64318a0b10be0ca40448fd9129640ae05b826ca0531854306868b0c0e409c2a08c33060619d4614815902aa0b4c5c682b71416274c1a38329052e252a813c60d0c0e19c40ad867291a30cac4b648cf91a2233c04448e391c623940445023914a228c7ec46d38da604443e386e89fff111c7c9c06b1f261e0a7facff50da13ff61c881450982111c1fc8ff98f023fd63ec87768e0f1f643834feb81d602227f1c15b01113f6614d829901113f5e1198329061d3e661878f9908f13f4e11f802e9f630abc15683b49f571a041528165165611d47ccc74b0eae1e4a3a0c6870ca2172435a46c58d063fe218fc6c513b20c7c50f85770ae615bc199831b86361ad2362c7410d893d1e3d487729e2703dc04449e58eae1d2a3a0c74113c93bfe39887b78fa21eda3a0c6830b1a0ca43a087fd0fda3f4a3a0c3290e8208cc4e38efd8d063eaa353c7fb0e8219fc35385fb061527962d6894e8f833d343f6471f8d06059424a84768d9719142dc86a48d871e9c7eb46bb8c160ab420b86ab86be00ba34dc0e9019112062ce869a863f0c7c7fa868b09023c4c50e448189020c7c0af85c10d7619fc3d386aa890312042cf85ad1f62285a240c68b09023bf450e44818d760c7c4f281670902057c2e0867f0d561fec3ff86cb0d861eac3f6878b0f823bfc05e894f0462166438f8feb08f13bfe35d887110da0f4c1eb83ad076a0d541b58479055a28242f985fd1fb216540e584e893cb170433f89e51f321dc2240c31f090221c443685770b1209141238eff143a3ff44ff8167005e0d7c1ea83cd02ee132c20c431f8d160c7c50e8efd063e1b162d48a1c863f1aec2e08f4713e60c7c24389ff1ffe200c362877113ca3d0e0d88f4293cb0fac4f283af018a0f927a1c44909a121ae1d18088863f3d1c4f9868b10d628747f1894f048216b405e8f43063d3f8e2cc8fe713c93d1e438886d06411a7e0fc828086431a2c811832109060ab41578fe28d3b1a2c34e869f0c163d1a812cf9300d5408e34585890905408637e873b8fb21cea80fc2270aad40760628d20a0371e1439fc79d0e7d120624090198362405e22484cc8f1316cc3c4431b8c220c6a80ac5b30d49404e3e1856ca023171c359500f8ca61aca806c68b08fd1fbe36187eea0170ab415783b50b1540261b583cc8f131a043d387891fad401e1b284169f63253c7d889e49e5b16b47965005887e106a801c2411e591e263c486a50d9617bc3f68690a0031ff43c44fd78d0211dc23a85651fad3ffe35d8ffb938e3fde2e08f509bdf19fc3554dbb8b7e1aaa240c48110d71a2c789448193fe1a2c50e886b1ffa1202435c6bb1da63fec6dd8a1d13fe1aec769867d0d7621bc4358333143e271c7fc8e2f0ff60cec19c86cb1d1e3a9c3cf8ffe9b771aec0d0887102fa37bc091811d030a04c46dd4481890e3fdc24089f29ff3191c35447a78cfa1fec3ff86cb0d861fb43c58ff88d8f1b1c3d34fff842a131c26280e30722051c7cac06b1f2a0be27fec4871fe93fee0af8a1d0cfa1aec1998a1f0b821aac3fd87ff0d961b0c3f6878b02de27cc7fcc47708ea157c2f986909fef121c1db89f29f471a2c18f46bb891e1a2c7fb89f30d7615f40b784848d773e8c50f8653091e1a2c35d4ff7893e279235dc3330d753fd60b789f29fe717047f8c67f0c8e1a9a7f7c67f0c8a16e43534fed8442086c27841ff89b6137c0ff4f0d9e1a1a927f5c5fd0ad91efe36587bf0ad91e4636387909fb31a2c190815f08f217cc2fe8fad129e3f642cc86929fb31a3c7ec4fe98d160c827efc68b1fbd3f9e24e867f1e921a443f686cb0f121fec7804f49893a0ebc2df867f0bde17cc3528f4908e5)) (q (ReplayFast.packedGroup 6 0x3a9c32d8ef09e4f145c32e4f1b8c4e4182780c67f204d1aee15786ba87ef012c1fb4b2b806640f23fec6831f3109d62e182748fe319fc7d747eb84663fba063c04d018d1fa61448fca8fc319f479347df89aa3ef23ecc0e11ff90c6e343831a8fab127478047d18d062caa2dcc4d50b711f3e34490708f8f1a0c78d47c589aa1f523dec5a120951eee3418fd68f7316dc7db47b386723daa187c683061d139626984e489fb135427e41d5806e07520ebc03703ad074e01b81d286af00e41ab435980720d62056c033015902a601980a8815700cc05540af806602ba097c047025d044e01a811283f701240fd4117806a045a1adc03906b5045601a8114822300d4088437580960dd21b9c04b06e50dde02583768d5319fc35444ff89aa13fa3d6c7f10f591ebe3fe87b28e5b1ff4396475f8f8e1d7a384c7c70e111b763e386dc8f531f1c3dd47798f8e1de23b4c7c70ed11afe3ec86be8ecf1f643dc475d8fb21d72379c7d90de51b9e3ec86e68eaf1f643b341bb8eae06ea39ac7570e691c4e3ab87128def1ea437b479d8fa2404a3cdc7d10f9d1e563f087de8e531f8439447878fc21eba3aac7550f351d863aa87608ef71d543c3476b8eaa1dea3adc7550ed51d4e3ce87bc8e9b1e743a947238f3a1c8a387c79d0e1d1c2e3ce870a8e1b1fac3ca47018fd61d6a36bc7eb0e991af63f486bc8dab1fa4386456d8f8a15b20ddc701037501ae36b806a8d9f1b5403546cd8d9e01aa360c6cd00d5005636080148d7f1afc00a509d839613a23a5c74b0eae201c352509b8942059418686010cfe0c3c2b585fb0ace1a943c5c7ff0fe21e2c23c4dbb8cfe36ea185c68306150c4e3418312861b1a0c18643118d060c42348c67d0d211a6633e86988d2f19f434b44778d0211da23cc68108f111ce340847288eb1a0423a44e789a6139a274c4d309d141ce26e90729f4f013c7d34ff58d0e3fd234dc04d0d35218e26d8862a00716b4801505b8b3e416a2c3c6850b0d12063428480a0231a1c808500f8d0e403a281c21d0a05426610d81fc9fdb13647f64f9180a63e427c3c68b1f0d3e0610d8f8084030144100420580a208121bfc05306fd1ade34386b68d6b1a1c35a46b98d0e1ae2359c6870d65080e028820283d300fc0f4447f8d1211fa191c68b06451216344848489071a24241447d8d1211f20e4c4df03910d4e26e8352819b0134066451189b61442065c04d0195032602680c88263013c09844f189b213c2287c4db0a1d143626d850c8a17136c285450989b614220f3c03f03cd07be01f81ee83d700fc0f541ed807e07b218ec68b06393c9633e8f2489e7136427944f589b213d2844c67d211141fe33e907e9b9700fc6e544ef8b3613ba0ffc05103fd425e1998a2a9fdf0ca40b28f591e111fee12a825119211f0e7f788030fa21f0c3fd87fd0f56135433e85950c4613942b68355075a0f3235ec6bd002942563168672a127410c14043f7870a0fda063c0c7013a027c2c550919baa37fc0c38cf0a11f39dc2e78e70a11b160c30c47739c2a3adc2608eb88d5b160c2c080a51fa916e62dc84fe8aa319fc2df83e50d5a15443b9508b8c12183c33850898d021a0c54250878b82128c0628f51210b3e6c14050838c56150433850818b2e074412e507f8d0219fc57d48978c5a225a83ecd0f04ee39a233cd0750cf141ee327862d089a19d283cc44d086d41de3278438a0eb125c2498ab88cf32b0c24e8ae28cef19dc302867888cb1194268507387360e841a9446588c61192838c62d0c31372e038802103d535fe6e58d7f03223362837c62d08c219c2836cf070f5541ae26a85bd0c9207e427f50698b821a9e33e86a6a0cf04fc7cb50659f7609ea831c1f91cc5418626987ab0e4e139c15f851305c619ca82bc6230b2a1a4e33e86929c7b136c82b4e339c7a362416d8e328e231f44388505f9c92354c15d8e96a0bb117420c505b807601041ff83d6a0b30b8c16746958cfa1a5278dc2371e35415e29b864d10c5415682881f120a70a0c13d50518a6e3e762e285e48d4f1a4c7ce86a68ee31f443b8504f8b120f52826c683046e0c2a825c29704e140ee01d803f20751ec601e803f1e7d1cae15f87b10fa21caa824c041007a18b420f504790e60bfc16750458afe17a2821c71b0e8d3ef62de864903f23ef413f47158ffa1c52820c1d117c540fe1048c029f173e2c035503d80d63e2c057503b848209ba7fac5c70d6930a61ff85e290c7171428544ef89b218ac2a084ee8b0f161c01d80410b0b16141ea485f8fa21ec23eac5b909f91b463ec86d100d50fde1fb867b9fea01aa30ac7af0fc21fca306c14d0111161e2c386150cf6218c3ea857b0bd2217c306860705363f647a9889788b219d2377c7e90ddd119623280888fab165444b866f1851180e3f887d50c0530a602780530c1a10ea44bc04f0d121a1c30686070cea225c5d4903b05b630a281dc051180d225e43e887b08a6225c43f9039890e3f9a81bcba905b6301a431c61510be100c4315035864e0ca44084c1991520c9c43348638c1a181c60c86750bc2218c7a946d38da601aa819c77f0dcb1fac3725029864e25aa7d0c953064e25da7c5cbf10d9d1e063c087d9187f1bf40d34c19880617842a68c3f10c701340288c188cf7185429b854d0a26161c2bd88630bd219ec34386892052) (ReplayFast.packedGroup 6 0x7d431687c494bb1fdc34847c5890e1d0432886710a6629542ca86230d221fb4800871f212d19ae0fa85c90ca21a1c26d84210a121444335853f1f0a1ebe0e281fc8757186421d810b209507d67b58a5d075607d40428a370f8a128c5328451201e194c2be87ae9ed728dc520849f0f8929765258f390f8b0eac3e247af88720fdc24244fd86ae1d8403543ab875642e2231c46307f6430a1d5c4fd091e07d452e88870952114453286450d96200c3db83fb216e295485f836514c2153c28b90af075516ee3d787da89fb07d422590c514c2187452e8641091e021451b85bb1ed6299425686cb100620043db879509fa3e6630290069ed74314530861d1496123c0fa8087010229744438653095629042438f6b1f320b8c8544f6b8896021c04280810a9e3dbc1d186371ed5431e289865ca18b07d4443906f8c9e115c0438085010218b48378f6f07463daa861c1b109a143062d283671e6142fe3278463010e0214040906f1ede0e8c21d872320b942f617182d0a14b18b423086749ed7107421d8723820604c20facf6b03ea1c8c53250278fde1f720facf6b03ea409c80750778212412e0a681309f8f193c83b814d026210d4015837e9ed707d43e2ca371f8e031403e80cb1a4107d60fa8f6b0f8a29741718a610c82123c2548a650d9620043ca8fd7216e29523e2cf6b0f8a07d20d9c1b31ea51f163278453216e1f14809c22d0aa53dae24781f5209629947b58a5d0d9620043ca864505c629847eb8a55202618748524fd78c3e145c32f4f6b891e297436587ff0fde292c7eb8f6b148142ee1208fe89ed7429c05dc2ff138a221c4458f531e4a18944af83b7017616b47b583d50d260dac2ca8a549faf297436590a70ffe1fbc2438fd6a097292c0fa90b9146e12ac5208653091e0b8c52e84872096298430e90a9875e42a438f84771456057c19986b50afe3e8a854c6410f1a1e54852d0a90cbd412e2558a41090e28dc1d7848f1116221c7a98fd70fda400423b815f1fdf06b405c817e9faf0bfc4e286250d2a1a44792858d12be3dae445888705fe0c0c7a989c5110a02ec193826d048228aa779c45d0f8b18b4338474b8e96426a3bfc09b01990dc62d2904a86df38c4714865b1c2107d61b78fef03ea020c1b88fd708aa29842ab8f6b1df10dc68528a3686df3fbc0fa8a37217629745308641091e04cc22a84a914ca1b2c401885f0f6e42dc52a8ef30c3e145c3e2837106de42e42578595088613943bf870106ad42ee7eb81f48ddf0dac20b46c1825e1bbc3604fef949607d4041807d1fae29842ab8f999e723fbc0658f989fdf28dc52e8203019603146788cfd1fde348a7ebc64f0106116433b8fd70ce942e678b8a62a16f0dac2248637082d40262d290088d37026c34d50b581360322859c3b708f942c679c84871de942be1b687c48b47168c3504ef394c2297452a854f0a2e3bca856c2a3062542ae0b78a2a89fb3c7485484fd0cba0db421f83f7087542a6289851714aa41862d29060a14f2c6453141f583ea28dc24790a5893e128c5208a65201e15f423e4f39893228da3e1cf9f0d2107d63e181f507d6297451b80c51e72299485184a91a41428e07580caa13f1dc43c747c38f86427c0fa50a1830e131a84fca6114ba102451b807f01d60314101855719fa33c46918d211fdf196c27c8d190842344a3e1c1f507d629747f787c314ca3ce451b4fef9fde07d2838c6c709853fbe20480f501ee0d1a79cc645018a15441d683af1fde29020fac1f50ca63ce424786b3204f15f451b849f08fa290279cc1f514ba41ec5308fc7095228dc79c80c514c6409c52a854f0a2e348c06580cd01ca0ee42d483d2a04f07d47e384a91e72404e7aa8a629f8f28dc0628d21019603340738023013638bc0988df3030a370279cd07b14c2187433e8a5d0c8207d42de84d514963ce452a854f0b2a145c77c84ab146e29040628487075e348c34880cb0fea03a43db90270f393ce631b907b0b4a412c2ab82270b4a3ce27cccd21018a28da7bac22303dd3bee115855291130ebc2394885852a0a4404447c38ca612a4229843520ee0dfc015813083eb29940fa8723894628da1fbc109026107d65328a5d0d96200c400871b0f6e1e5483d8a610e463ef41fb8a6303ea3d5452a41f58c3e145c0fa43f794c2299436587ff0fde20043ca88030f6e1c6c30e81f50a2e295431b904b0b1a169c444869283eb299432285bd110a3aa477684ff09fa3b5432e81f50676051c7cc8e311a46038426080c507ed1c8e83d8a6114ca297436587ff0fde200c42f87230ade15c42ba858d0b52298c30e86930f86169c31b888992be3c9419489c51df628aa3e1ca6114ba153c52a851709ce3b547488251066a3f1c4af4723a0f629845328a5d0d9620043ca88030f6e217c32285bd110a22243e18a6320e21c8c8098a548e47187c28b865f0cba3bb427e8e91042a0e1c0a380e30d9e1cfc3918ebf1eea0a3c15a859709cd41c62a790138c621a823e1d07b14c2299452e86cb10061edc80987c314aa418631b904b86d63cc281ec6cf0e460a3a3e1c6450b7a145c3e1902789fe09cc74850138a9e155c1138ffd86d618dc27a4fef894a11f27ebc62b0aa53f2e11b83129f7b08ac2ab4fb781d2032a7d7c2310f393e66141888b110e02fc074827d011208c4148895e9ed7))) (q (q (ReplayFast.packedGroup 6 0x199e33386550aa9463e0e081eaa31b13b42ac518b80ce018c03481d30e161bac36f91818226002c054401180ce018c00680112301462638386db015d461e3378304a30b1c2c36f51838db602a28c0c0a922ff452c088517d81fa04428bdc70b0dd5039604b80e5019145e67e191779e760c2a8bac24121760a9c156917384da09bc8b8c22303d53f467e88690a2df18ec093916d85a60b5c11281e8a2d7121c24990f890d7010443551698f2a197a8b3c63b083945962ad8fc28bf717ec1854cd381c2035c6694d3d806a00e401b8d3ca2c708dc13e51618f2a20028afc1b703a5457613281e88e87010401d83d0861f08dc7ab8743061d456e3ab8720a2b307e484351578c163fa28aac0e70195454e08986e50de145460c88cd6a29f0ccc8a6c31d1f4618442bf86b4a2971b7437451498c7e1aa2239c5f90aca11ca8a3c2a105bd451611890f2a28737bc354855b0bde1a428a0c63b0c3144fe2d586a08fe317043f8513d83a2189c273513b85421f5a89ccf370fa144de6f786a90ace17ec1895135864e1f1a899c5c11bdd438619990df21c21a82898c2370fa144be11b879313ca1f42896c0d9015d44ae0b28310a253074415f51278b2a16644d0508d854e42347c35125824e3dfa891c3af0b860fa2890c4e106b1447e2e485108adb1b242b6511d8d223efc354511ba11a3fa2781c62d054e3c0a88cc4db0caa186288bc6391e6143f6312859921f93f1e289906a9f6741ec226906f1f8d1ae619986b70d7218447d951158c961ada889c097005d44462cc8690a21f03143ef510d8b7e3d42885c64b0c5f18bc17f8674a21315fc7c35107829204c2882c2a71fd1440e0f284f09fbb3f7483551018caa142a87fc64903f241ac77fceff05b943f619586989ff30fd47fc8444a1f70a9c18e50f98f4e1aa2837c07b20dd3ebe2e18faea1ef144c28550f5854a0594189856b0e3d3d1631b8f44a1e703142e1827ca1e31d3c3738112a1df07e473450ed8b1209b2875c3af018a170c1f250e99eb20c32873c21f0405439623b90e3875e2b42870c56f0aee0c6a86fc6050c163ecc35a50dd8c76049c20d50db9f3e11da86cc35f082d435e1228f28a1ab02f4869c1270305434615382d2a19f052c09850cd8dca1b32865c1e52193169c27a50c5876e429a85fc16f1e3942c621f90af85c61982855c2411e513ce6153861894cb16b405e83d6946f19ec1fa49c58ffe1fbc348466b8b2a188c348409d813a0332299c2411f0d07d60938418816307d4058901883eb42e405881f52152299452585330cd6290479c89c5146d19ae858866a8a6714cc05890b28a6702c45208a4b1e2242c453143718a660dc2854c6510b921aca853c5ad017a0f4a791cf2308e6157c2b286911f7e1a9284bc2ff0ce5402e3d0879f0fde3c1c2d1c6910ab61a9205dc51306da1422058ca370162168c53280bb2172123c4e2c61b0b7e18b431b863b14c229544e2863f0b2a1a943ff87ef0d260c9c8558f1c9fdb1dfc0628d0e8f5f0edc2d2836b0dde132c1e640bb946e168c532848f01762984058868903ea136c32a8619053e16fc31f86a50ffe3cdc78e815f02de3f2c5154273887e197205dc1f50c9a02c434484db0c321ebc1398a5503ea1934443844d20de41ec338851301753dae7df86928177188c2ca80bb0fea217c2728355082d1ebe32685330ce21084284850f0ade3fb43d74f698382079a355c16f064119ae3198a628c630db428845a3895602c229fc12705521aac20f453d8d261f0418644518b120f3a216c5c90ca2144428482210ab109ce7888a62816309cc51b8a41091e07d4254865514ca16fc0588a610c7e1a9440187ff216e295430f842d1e2e298c29e808506f611441b2843b0e46106229ec7ef1116221c2ca86930c762714792832712be28ac80180bd036222140918182885b42dc52a90b909a6217c2df83af0d0216543ce822f0892105c20d8355024e13a44e281cb03a23f844af40b184e607d432a84530c5a19c429e8273095229042478a3701620314687877f019a032c6f4802300fa039c0988e1f075706146d543158262008c06640b183ea114c32a86710a6614fc33a8a3714ca16fc4458887066a3d4c17f8337214e29543458a37018a134c0fa8655075e1a0426d888b110e165430c83ab062a0abc156836d06fa07ac01783e90eda3c2c118895f016209a2139c1f5095a19442e48273010a021c1bd85090a220ea40fe8029026210ea139cf6914c618cc7b48a63146e12b40fa866b14c21724328868709b618c406282730a16142421681c503fa01fc10f80cb19fa348c32d8d1884e728dc06285c31ed2298c52084ad03ea1d0433585c90ca21a1c1d7848f09b6168c288836d085a0fa414f876d1e6e3d542ac807f04560ccc0658cf5145633c413987d08b4708842d185589ed328dc5208a4b095a07d43a0866b14c217243288687075e123c243861d0b8603147b4900b0eda0fa41b68f6b0a11402e3f786910b2a18dc52a4f6b83ea144411086370ab13da651b80c50b86298430e848703ea136c7b585091ed214427b5c487075e123c445888706da10b41f4876d1fca1fbc38f86911456163418a900a9ed328dc062822103fa00940668d1c8f8b08840fe46318b92194421085090a2208840fe8559038a18c47b4466b949629041d7866b214e) (ReplayFast.packedGroup 6 0x49a6934819aa4d712ac23e52698dee2012684c0c51a11499e2c891cca4cb18742f65263846e3d2a930c5c50a11464609a9190a4bf166c278525d811a49727fec5a51ff9497606880aaa4b71694278525980720e2c812439b8736022292bc6db0155493e7c5924ea35746ac92742718e7e0be2134c2690aee09c23b2c1590ec94956276841ea4a700a40fe525189da15528c3c15b230d493e06e80aaa49b023c055524b870a0dca924c22d0111491e07380c88a8315042cd85e4a48b056c7bb52438df6069a920c2271edd48fe02591a0a47b006400f8088a47707041585239802e007404442cd859a0b1c30c518197e246028dbd1b7022d48de025834909f9004603482530022075438387090db61ba4054800b022145f609e917ca46b00d40d386fb0dfa1b94003c6d1000e044290bc21b242d1b4e01a86d2a46702340544765807603b4044470186ae1c043b2523181fa46d28c2c0ad230a457a8c6c3a3231948be367873f05e51c3e024838909f21b3c38781faa06705040889033088548b60848fa68ed308240db81d680071da4812800306e548ae204859f07a93d3e07b8f4ea4530804913c0250191307601c838d20492f8604d8fd496ff2dfc5f08c1d057a2df2912c0d316c9488e30486a0a44303740574113856e04fc089521f89b2136c5028a090a36281a81fd21f207e2fb28b8c2bd22bd1cf6812865b0e7a0be2627c4d909be45c25f1cc4f14212dfe5f18b7f056a2dda5f1c2b705762f8a90fc213041e2f728d9d1b30d99487606c80e11695471636886cd0db646063729180a3671b9408b478385961e0a881c0970191406e80d8c110416300a80dc217041e2fca7c9c79d0e8e0c4262bc27716d531462c791c4989f145450b4bcb940e145c507478389b2137c3c14b0797962bf428f8b069797145c28d8afe920f3d3439348c389c62f2a437c0df2079218630784db09ba0dfc21d47a98f52130425f8c568f53314425e8c4e8ec3136426f822703d51d4e3a986ce85270a4c11685e48a5b00f4296435b80d61d841ad4783844a07aa391c13d041e46c2296c10501323f52283c3a70bc2141607b8408888b05b40b4802e886716cc31f8fc285ef18e48814057808e015c66242d99f26110a02cc2f72036111202bc04b0092344c67887230a0a141c4308057085219c202bc04b1a26230c16c84e10866012467891b319fa012c68987230a0a348c27b805b00b2196c29687a90f06015a16cc433009233c48d98cfd0096344c39185051a460b6467489071a32196c4379219856a341249dc1c50561241e02584291a2521860258d13009233c439185051a46141c2198b6f16da182c316863723660b6467e8ce9120e34648cc84131a22218465a4723809233c40258d1316de2db43918201038a24ec0258d13009233c439184291a323d7c67484330c5a18dc8d98cfd120e348c1ce8554920f18dc31689070cb634444378415057632d2391c04919e23d7c674804b1a261c8c461c4291a311c8e0248cf1043e33f41108d23010610cc21f865b0cee21bc15d8723196910ce0258d1316da2dbc31d8433237e04c40248cf116da2dbc0258d130c7624ec0e284290106230c10040578096344c02b805b0852111468c49078cb6138c48348618576138c430493b88661862461c04b1a2610bc6908b6d16de10cc8df8d19009233c428292192152348c461865b209633f2461c93b0946230a90dc21f0401486628285070ce1485e0de81e6a1af0ab486b52158a221f14284521389ea089c79851dd8b4a0d8427a4e7f8b5a09ba723c61f23b91ad632586b4993f327c72382531cfd484607780f707a1483e07390b4a41b177c2ed858aa4171d4c37552099ea602242a68676a39f473c3ed5207844a07ba902c5950a2e42f2901c4db0caa45022f6cf6b0d4917ae2f6856f0bd530a62cf8c28a4031a447cf88888d6b0ccc35a50278d22409c32e50a187de0ebc2da8591090e1a443fa87ed0fee1dc480086c707ca428423b4c3f8da230fa8ffc5a704d947f628f865ca3f70ad427351f990021e5432e51f793ca201c7e151f5894a11fa8f9c4a5216547c61558f8905ad47be32f87950f9947b629885c50bc547ae2e3900ea3d345847e151e7844e07ba8f2c48711121e443fb8696a3c708cc18551e186d613ba8e2c5b30c7e147c8e28fc29e8b16b47a250bd9006200442f879509ce197c0e590bca3bf184416851d1a3a2200a3d6c7ad0f9545a68b48800a3bb147c27251db8f5a1f728ecc127083d475e7838fc2a3ab0aac08d82d2a3a7049c16751d18f36174a8e7cf070d49473631283270d25472e7e686a4a13b0d5484e51c9853e057c18951c786d6107a881c5a722054236345908ca38b3f342e851c392262c1a8e0c2bb03a546fe085861887af03ec08943cf87ae15d41e751bd855a09147f451bb822646e617991b78e7e1baa8dac383069204448d38356a367053410f8304a3630364019804701f61b4a8d7c5770b120f4a032c06900ca01843c0c781088546b61a48356a3570d5c370c7610dc103c60788408a35315bc2be83d2a34f1d8437651a58b9e3be28d1c08700fe10227e8c5911fa146861c486d0a33f0bec19f43c987820f242c5519d842200dc02381392049466e11683a90cde15628ccc40f0c31465e1548304a32b092c0f35193821a18628c8c0fb0221)) (q (ReplayFast.packedGroup 6 0x3eee7dd8280a71b0884101532b83f24caa9c5c67d0c061f5c3ff87f322c94e2631f9014920f0a8c11981d10622241c16251798b8208dc8bc47ab9e9a1eaa9c3c3eb21d54e163ff8f3723c54e0e29885e4a6630ebc9985381933a0cac501537f852e0d129bec5c124c94dee2cd8f30a2cb4594348537994de4dde2df84a30d4916e628b85b8a6eb168413653738a2e44f2834c32904661664834509d87aa42743de5085a10a3f0a9b8c2a306194aa619392a8a6df163c3ce536d8b324aea9b5c17d030602640b85369a24e1a429b3c233051243ca9b2c57d09094d8e25591eaa6c3194c30c4485895612129afc5c1080d446e32a911aa6bb17047e151d7a3ae1fb29add35b09461284558535b95ca127c56252a9a5521f1a9accd05031e38529abc99d0942261a9aac3b724d54d4e32984ab0d6d4d4668c818b1b714d3e255900e8e8701ec020803b00ea48ac3a1534d82be05f29a5d2f524294d264d0851713514d1e13783d4a68b172428453438fc619729a0c041007e13d221ac6530869265694a8994a67f0edc1e9533d872a3ffa99dc5a507a14ce61c986d0a66f0e4c1f953358e7e1b7a999c049008a09fa998c5c30f394cbe02880530a214cb60fc87b897f32fe41f9532b8b62146c32084fea6530fac85353278a36190432f52a58b6a174a31cc63925494c9608d82cea64702f48d78f2ca64300b41b092f08f5b1eb42e852ef8a164bbc288531f84f63eec27f50f78e361e6c13d85d303e243da96cc2a925b14c762e486510a151e36341878d0f261f5c4f28569062509ae2d381db04d54c6e3e4871522c533767168cdd032e360a96cc23f25b109be2ba858904dd4c66072817ea62f00fc01d8268a62b05c40828182a62707c4285402b805605c2988d19302e14c3e05c83cea277190c89d530d8caa218a985c1d904dd4c2605e8182a60f08e435e45bb83f216ea982c51b0fbd3d0631c8f4096532cc458f851716514c0e28f8b2c87970f0c1e5858aa60306840c152ff8b1e147c72387ad0ba54bf62be83cca5f716dc2e94f418b4a3cc47a084f0a5f301ac3b583f2a5ef144c0e584f0a5eb014c1be802e8147028c04c83d2a5e7484c2ab8f308b7719042d8851b09fe16ec32f4f4183ba3d02978c4f52426079a3dfc7bf0f914bbe1ce8558a5db0a5c2d085e8a5d707e416e827b0e361cc2974ce4b04b2328a8efc60523bd4b9e42f879b09ce09442e952e58a26174a971c5671f854b862ca862309cd4b7e96f844508fd4b7e1dd847ca5bb0edc05e85ad07a94b6e017805324f54b660ec81c8a5af0a9c85d4f5b88023d6a96ac3bb077a111401792d3823605f2968c6930f823bf22b6c3af0ada43ca967c51f257345a4219506583f2419495c4f938d063e4a8e8c5b30b1e10cc28f91d09dff07e477f92a78a2e41aa82ac7ed0ace4a9a3fed0551c79159625081651bde1aa42b385650bf21ff2966c6931f7e3fda965cf251f7e44ca964c6270a3e4ada963c5c10946031493486a4a2e716b48b952c5894e3c7c2ba847ca3df47bc2e952c3a56e4b068b08432a57f0cac11882891e4a4204389c7130ff1101e7b58fc2880b101420352bd8b22189431f84330a3e200c40087ff10be1e543f784e70cbe0ad434952bba39a1f0489a52b98a2a41aa8f1c2a3064a478a95bc2e90c86197a91ac13d246901660a38058a2371a2c88d4f0189aa3c024e2c59113894abe2c892aea46f0e0c91b518584124612387c20f0e1d000e0258002a3cb12448f251bb827e46ea95ac637238d199e1d086669e2b1a0c78a51f78c8e47da942c3952509499631f9264a36304dc8d850a1893242823a5c4a10e951fa62db87e8a5670a948f1527b8b9249ea7f8c5b31fe11b8611586e0888f0e542235281827e4a02811c04f204549ce1149272a2e308248b842938b420a4a944c13d0221470610891c09faf126c7fb44d78c823f5a0ddc4d7037549461139250a2cf089c944411f823e459a8c6c2272319461e1169186a2bf08248af4e478b1e391a8f6c59b23d94576111915c99a7038c66943718c560dc2893c591224d4436251910ca56318dc37745b98c8a16e2865c21d04013ea63418fa880af011402b50998c72432a2c3c5730b0d3e460de9098872f0e5c7c84f81807e3e028fbd1f71df949ee3289214938b27147f84fdf855649ea7d8c3b51f623f7a957cf6b1fe14ab67cd90f29fa702f426c83b709060f542c5816902da0d847e952ab82be120a875c49f21d54aa64f287f90d294a9e7a6830aa54b150c86052a38c7207947f091dd048608fc01782ab02360b5a950c49d08ed0c6e120833306354a7e14b9002a53b156c2b091789fc708a47f1529b8446079a94cc3a70bc24a5e1158558a4a30e8c92852958caa143a949c04702761b4288bc1e7222e07a2948c1b703a94a3e31584f08dc31774133829c80c301a403080af0dc20d62946c0eb21694a2e2298436a51313b40f5528781fa0504088528584324a0e0a386d0888f051c32d8446801300e43ae86d100120d5a940c2bb022d1b6636c81a68023019c0318010a4ff056407a886a9e9f08ac7a740a1814602842c5527d81ee08ac2f0829ca4f70aa401750238296408a93cc6531fe93ce63458f38a4ef05ac0b38fd4818f03a4063527587320dfa939c22504d116762ce8f1ea4e316dc13e526f8c161a82936c8071bdd) (ReplayFast.packedGroup 6 0x47442c83b486133c744f64293886620043ca8c51097647f211dcf17047610cc40087ff0f2a1fbc28482930c424b2495b851324ce418458142938a1208ec21987ff1e6e3c5c1528293061219941e18ae28ccb3c5c2848309047610cc3ff8f3705264e444cd4309852608ec28484331002200c42f864327d6252431d812727c64ad44c942939e2e08ec28484331006217c40086430526280431d8795024e43749f1843f16060bdc0f28513059e0b8c33242938476187495782a50c8610cc400872f0ad214249fd829324c6057c18486431022049c56d82f703ca144c16782e325712b6e9fa8ada90233c744f54509a7f614222b4c049008e0b82284c23b036214242b4859108661ffc3f791cd27d6204431b8c1d024e471a60ec6370f5e251a408c59108661ffc3f791cd27d64f744a5880f0525142611d8509036215a2284c1b10b9a3c5c28486371022057c0be81270f5e4f2a408c63708661ffc79b82a5062608cc3d7898e8a1310cc401885f100216cc2848233270a4b9c7a593db141514263ca8643134a4b249f1863b12a10a4e30e89c5086620043ca880310be190c8e892cf18a2391c8fe80e305da0bac60e8797091108ee28493cd27d60c9c11d829313fa265c347c127017a4ec40c0429383620a4c2b4c0bd276205fa149c50904764f3419393eb27a6253211ec389187d08ee11d82970526059479685c1272508ee284829310220a94321861d08ce4f3419393eb0d461a0c4108825129218ec093816526ae1b1487c880310021ffc347885f0f2a3cdc3e88569047a08ec3eb840d0816106c20f86bd087e0d541b587030cc2264c17581d309d12656152868326ba498c40193f11001204630e93cd064e4fac0d8881127aa4dfa408c1b127ba190c408880d26ba0ffc40084d10f2a10fc22d845f0cc23f649da42938a124f3419393b3132a47d44f581270c76233414b93170d460c1c19a9263269a057c0d681a9030202cc064829303be022497e90dc85270a5c16b82cf05520a4c7b181fd20f9265628493cd064e4fac30e8643130e209c41189490c76049c86e841f087e0e849c788031002217c3ca865d0cc2144c17182cf05a6072c15492df1f6a06b40d480890842078c10d89950a2e264a7dac63b024e107c1aa8823104e05f496a84451f6a0d8c2b084e91325459e0de9166a767195c0d886a3060e0cd49d9834505324f249eec127269b4d3493145099e2e142458781b10c860a949ae92630ffe057c79b817f27ba02f44d953fb82ca498a284c5090c864d749fcc7ff27ef3cdc9f9c2a522614fc63eb847127d1401680286608a133c5c9f9850915c647d6321823727e9142678b8643054a14249ae88010e5e06c48f9898f052e3c841a38aef05c607e416e47af8f5e42ca284cf170c860a940d893f110021cbc3ca850915d6263c30f8297068e0b8c16e84d70cbe07c45778513261914260d886a3060e14240d88f17060e269430f91f4a7e708cc78b864327e62b8c9fac3b71f694fce119824b1e2e0a940d893f10ffe3cdc189815f02fa049c78e93d6a7e306c4362848f202d4fbe14b8f20a5574aac93153ed846e4fa41d68fb4a7d70ca49e653e38f2a4f8a9c8c2a527214b9e30f84330ffe3cdc40185b30b264b9a9f4c6830b8208dc3ce46358c6a12029d0c61f054a0ba40e891e3064a4e843a253e78c424ada9f2c6830466164c3ce52e7a5ce4aca9f1ce4723fa0d5421f8416a3fb187c8fe53e18c3e4b9a1e1c99b0466478c1898a0102be18ec093848303020f0c20f52fd8742107a614c59f07fe0ea41d092fd185140ae442902aa7bf022418280b703ca09a29eec23323c60c4c50c93db82be3c129ecc45b09a14f5e4c791e313e94f5635183070669159684d8f3b0ac94f4e22490dca7a310e49e7c655072d4f36321861d25c54f2e4fa898f270a2bca9d2c5bf093a1a92971c2a5253a1a4c9d293a6a3eb129415286a30c8647d426693b302be10fc17186610fba1f6c79b8f0725c54f26182815b278f0ffc26853c58aea15f42f253c380fe01f418253c183620d129dfc26304ce162a971d2e306254ef619a8340a77706c41a353b99f1e0d1a9dbc3ff0bd514362e2850c8a130cd49bf437b8a7219542e2837b0a114ed61718346a7670cd41a153b182be498e2e09262a28b0a248a253af816a4eb61dc83d2a75316941da93a9005d47fe12091fea75703142518d0ca7530d841e65123818a448a8a3c2e9228d4d969b2934ea74f4a7420353a58fda159c7a68efc8fd3146c0fc87e89fa708dc7e9469f8e361a7a12fc2310512097a9c7d10d12f54c4e32a9312a717171432a85310a114e0e15283128b430a5c796857f0b41475e2cf82970b424e927e9c30b0f821a62790c5c5270516862d082970bca4bb41d380bd08064e3c3de8f21068d158e9c5855d0ac6475c34845ab8b563c7a7d2cfa51fa54abe2d992aea5cf147c97353a58bca0a5c05e8f2d25ba1ef49d1c23f22cd4e8639482be8e87167c3a1539fa5ea14428d4c56f23514e762c88690a35346a41ea839f08114e6e1148f82a73301f414e5397894211d29c7c2fd05f63f6404484030bd14e169c284329f6b0a9423e8483091e057c9c786a8852708947da829298df3ea4637906aa72b0cac2035159846245629c1c59b270527162d989c4a72708bc7a5539184661f429c7cf3b0625)))) (q (q (q (ReplayFast.packedGroup 6 0x4b5c0b58167054e18ec120937f024e0b5c0ec81df005e107c86e835d02b640ac0445407813200ba9d3c33316294a763448618a0ab4a749d390550d2550163e0904ca80733f46cf818b1c213ebe3418faea2570594895860108e9500605e93478b5a4d1a3ddc3290f761f0482b4faf893e05941d7909f1f5d21be24c8165075e1bd44378faf8e8e1e3c9ff486f834603142e183af046e1a0c269871b0ee2427c7d790f3050243ac2c7820b07da21ba37ac165075e3d5c37a8fe51e6e4ffe23c86011f954fee0b7914e9f5f134c7d75301859e06fc1244abb89322aea8fec63f23f94b8e97181c6a5832a1411d8a44a3fb4b048fe52ef84c2036c12e52e594f208ec51d52e38476297a7d7c5971f5d40860a181a720420bca8b0c63f271245848fe52d1893644ca7dfcfbf1bdd45a619492e2a2a7443456045fb9bde1aa42b385faa1b7057c86d509f846e4cc23c6c78d08f140661998ff49fdb200c8994f1581f604d48a94aa3893a36ea267c1b1099d2a862d98dee953f08c4549c28924e12a26119832925a129fe3ff913294e7191c97149d5a0023d3478a496f9f22077c97748a9a13e43aa453c63f22d24e22357c7090ea117b628d85151641105622e862d0ce9071e53981c70c5a2a7c3578aa30c7e2a2453f8f1d02be42cc2478633154218dc54985950c76275430d85bf0bda0cac4b792dd017a105498092c68d5f2a249aa8a7e838f2a2453f88a711521abc4b781c7047e16242418445153b0d7c96e41c78d5e25bc0e38a8914fe406486292dd1e5a0d9414a84088d5f071c54e8f1715422a2453f8f1d02da05a42c988a7115216dc14486af0a7e275479292bf0fea2a4c3cd92e520c11abe78b8aa1114e22a45448a7f1e3a05b40b48fd521661a2430c93fb15461abc7f68a72a7f7123c96589d5084643720e3ca8914fe229c454859d154242cc78e848f02d205b47ea93fb1546071c9fe896f259627541e1c53f07854ff614b8f2c838f2a2453f8f1d114e22a40e392dd047e0d7c22241c7951229fc2ce8aa127f62a8c78e816d2166123c4b78249259606fc0e389d5024e0b5a9fdca8926c629fa9bac29726e94fe631290a0a623028498853f5a2964642544d01915123c5c550848727ea29cc0628d1d27ef03943bf817e94bb1e9c361916b1bde1e442f7855b14b94fd680c8a891e2e2a8424391551a3a031453953f3894636ea9f8c3650831406680c93f1094a29fa9f8c1b127d62a8c80c848f2266200c3b8844909a24e1c53953eb895240629f4c3c708314f8e0728d04a7bf4e1c2685249874e49229eecd21031637029edc63f0d494f5e243866aa7ab071c15853cd889a10e29e5c5f30d21070e10e81c303f94f26098864f237d4ed61d08041009a03a47f153b386aa10629d8c3b70e854e4e2d682411fc202f41b581db1f620f529c7c63b05ad4dfe09390d18c7643429b9c355021e107a931c59f24c54d5e07d86d2a69b144c9f353458b2e4dca990c5a526411ebe31b87ae8e87416c3a1513d8b2e44f2902c623240942f630f90bc8a7f182c29f51f585f647d2395c597227a074439552ed8b3e1792973c53120c1476e2cb8517227a476c26b52d59e8e1d2295bc6512689498e1ff85e8a3eb089c16751d7864a26ea8e3c5131d9d46be25390b2a2cb171c976516384460d1a87cc18722c542761ff90c286270a940c28312a0eb0a5c796857f23ad3e9698b86891f493eee29884f29f6b1e842614ecf8b6a0fbc2e8468f83f23eec953450b8b92142c9a281f106da0a041f3855d9e8e1c72184c2a520990a4e25491ea84773c5c11d830923ea157415287ff1e6e3b3c11991f505260c2478b86430fa21ffc79b93d71f6a165c30f868e9f6b4f5c8278aea9d9f1ffc79b91f505260c2478b93f3131d30761f785d68d8b16cc2e84293a3ea0c2411d8f170cae0a4c30f86210d8a236c46e8aeb13ea049c17b81e521320b3c1d18c1c8d8b124c9fc86c4983b0bec17e888527bd157683a86c485270a4c78b823b061212bc35183070cf20cd42568ece8527190c9ae880105261e5432182728527190c78b823b06124d743ff8f37100202f425786a3054a1a0c1838c1d0ac2157418987d708da2bac149867915e60a5c7968ab91f6a46ba60ec6431e2e08ec184935d1006217c3ff85ad017a4fdc57584d305264fa457983ad21390f0e3448f8521b90c268fa8309047630741e1904f824e4ad21e1d3cd064e4fac30e8643128e121c1e18272983b0c249f58c1d0ac2156c2ca8f4b02ca262260ec643047618749f593cd064e0c2460e866513121a3c7e185bf12f11a3e31d81271006200442f879521ba107c21f83550d1d30764a58c1d128d3ed606284ad066a428c6864c1d8b2a19921e1c7dd0fb61fbc783916486130f0c1848adb86d64b721e1c3090c3a190c1e1855b1f8627b6400879504e718dc830836b0a2609cc20b43c386120f0c9e683270c3a08ec32186651e8a169c4f88859852e02f41b58811a09e3cb2347c4e90cc2072c82c43098d1e4f34193861d0476190c257830909a6165433286a3060e4d74931880302be4fa478e83ad214e0cd485184ad2756277a332c493090e4472184c66527620c22332c16522d50f0e34783c28a1302f40c043c38c8608ec30e89c50526121c9e6832724c6057c18486370b4e4d0405e836b1ffa4ad478e83d503b6) (ReplayFast.packedGroup 6 0x182c03284870d2219ac2c68b1d06a20d8405e8fb106a60f441cc92f28d3f0194243869f154a09041998fa302be438c58484768d3f019424382a302ca43a22b2c46d142e2cc4032848721fa1fd4195859904622b4434091e50bfa4cc2236cb3108da2a942b2869586663e1c2c1863b0ca63ce22b2c065090e2ccc52687a702be0d72236cb3108da26c4194823300ca121c34a87ed20023d34185860111122b42236c46d02be4b5c0b28aa488db2cc45448065090e24a449292a3163a188c8728065090e1f0a032c06514c10fa6193856486bb4dfc09390fb067205f2032c69f15a24434401885f03b211240328b310c66105c2d5835513620d7450b8f1f1eaa163458e86271e690d769e981d880cb07649e981d908921d2c552869f15a244343ff87ef1fca200c3b891f315e20ebc2df84a1124e248c50b846d06ba43f40af89b12176182c15781b1083605fc06290eb220e039468b83e919b203841c28cbf027601947ff446d942e189415081d908921a7c568910d0ffe191c8f98af10d021f64236860309a642dc58e47d9942e0a843a58aa50d3e2b4488687ff0fde2004394880310be1f647848f2513613c263128929124a09049c98fe1163a072c2ca84e9058a0d5408784188fb307648f98af1142e1d2c552869f15a2443440187710c8e0cac4d890031f6e031496390eb0fb234623a5c69f15a244343ff8f370b7e191c0ec91f315e20a943a587d1046626c49e985ab142e0c9c5984b27828630fa34fcad11e122a940ec8b3314c247cc57881650952403c85485af046e03147d48b270d3e1d1a784cb3303b22c56199827f89521ada13cc27f0ace09e2544c929124a1654544427b8b7a09ea589c32904662c362e085ee96133e7c34a4b0184520a72570c59927292b0649489250d552a269518b1c8d2b1a5c5448694951b061c6864a898c4a285c3118b1d0b323d144d84a4d9b762b4235bc6530d6d1a9e2fa869283b32a240af8a4d03b22a3411b86a715c23ea43a389e50e36201c8a98b15158203142e1828103f22c2425590a895131a9c57083b70d4e120c57049ff816a05fa3fcc59915111a9e3538b130b521fe24ccc49f08ed23ce269936e91df08dc87990431e111fe63538f1f16251b0e05a83d48d4f1fe435386c313fd1fe60ec8a8d02ca07645468a4d054a26642cc832904660c444f287f903b22a348e6905713fe413c58046a78c763c4458986a711de4d5457048ef8c763c4458988ef11e64a8c580859509a607645468faf1581265626d84d90aa91b0e0ec8a8d226a1d1c3db8a4d257616342c88b0d052e4ff42bf86c30bca3f1c5844859816e09a2361c5950b322c049f789988d4f1a9c2cc89990b2a2c042c68f2b10b22c32353c1d9151a1a9c193832913fe26648428b15149a191c0ec8a8d1602134c31186c3132a2b82361c1d9151a0edc95546a7962a1b0c58a81d9151a17bc0ec8237151917be35385ef0bea45da2f7cfc30bde1a9a795cb15149a16cc2c881d9151a191c7e188030ffe3cdc3f7926713fe40ac4cc8f2b15c2421458084d327d9421647988ef25453cae0ec8a8d0b66191c7e187ff1e6e40ac7958998a0570ca49594f2b83b22a342d986471f861ffc3f7926713fe164447988ef25462c04269862313291d4e2c886928d8716fc560427b861207e4821827a83b323cc47781d913321b0c8de8a4d0ea62c5419990e1063a2c4c153902b13fe47641958f2a8ea707644cc8a4d0ea62c248ac8ac091e308b418247538d861d4c88d48ed844e07a23a9d17510061c6c42f81d913324c84580913d0a261d4c32a81d91332218c9504753a6422c0431381d91332165c36191751006217c0e884e9227a0e3c52682a110021cbc38d84f70c8e46f447888ed03e207f484287b905c20b7410380c10a5e04e43a953218d864c8488dc9ff0c760a9c88d53218b8245d44019321274e0a0c79053a78b3614c438d871103b22664118827b03e2218c302848109e22c4c0e5859906560972990d17510061c6c0ec899925432c348a28ac0a3b346f418e8fa30c16184415785770afe091c9789215069e00ba842ca4d0c8e17040ec8999046207c48424323855a09141915175a2a62932361c6c302de2b826d0ccff1c26062c6d050639b4e062c6824fc199ee062c6cc4f2b9612081483146c38d862c548708b13066623cc477816702d6435c795802e9ed70d841ea4f2b83b20d7c795841f024e45d2795c63b0c6e40aa361c4a10d8607644cc8b130b3223bc479816702d61a0479583171ed627fc31d8a4d0c8e08c43548803024e0b5c7e081dd1602134c9988ac09f83049c31d802f22de0d8c20f4f6b83b226645898599065618947b58fc09e5707643618b1302d6059c47988ef21ae00bc795860b054e45d6990902a9e5723cc477816702d6435c01781d91e5215dc795863706c647649784f2b8d863cac589502b9602435c0ec899913fe07b480ec32b03a2390a795d0d703b22664965916f13fd1b0e7aa8b011e5627fc3138fc1100207644cc859709a61a04526864705423c3c3eb846b1f821ffc7f2815f0d863c5c5894fc19b762b021aec3af254107660ec8b0111e623bc9c943518666435c2e48fc106a249ea0ecc1d909c2090405e917321ae4e9c27085ad017a45d447788f30d562b8425086a320061a6c56084ad203907662d688f311de)) (q (ReplayFast.packedGroup 6 0x4e45cf421b808a02fc03882070d9a2dd409c8b9f02063b92099cb4b24ba1b6c3738bf101a200cc02280bf09b6137c13b81331612080410f821b040e30945f68b75250231642088b8882670f1c26d84df0c120e2410b86cd0266043c5bd813f083606049168b9324362e5a099c3c70082136c26f8133175a013c3568103040a2de25d6c3c700822eb4208811d0d5a01445ff813b172504ce09983f702e62eb626d84df16f22dc4100821f02722df25c7c14b07ed2dee09a935696970f1c5a94b3f87462cfc06880d516960f1c5b98b44967f0e8c59f86db24ba2d2c1e38b73168a09dc5f08b4296972d2c2c085830c2e136426f8609214e05d462b817911da3fa416b8c2d170a30c45f44b3f97c22cfc5fe8277181a0cec61b4b3f97c20e8c1e38b73167e00cc5a1827716892dce26c84db16e52cfe59f8be10dce01145f98bf706722fd410a8b7517fe10445bc92811a361d845ee4b3f8dce011413b8b3f0bc2302c5bd833918112dee37384d90b06137c1068b75181e10445bd928127fa23b45ef4b75870e4a0a59fc4d90746183c26d86090aa6153c8098efb044e30245ef928116f6104433a437789b2136c5e7839f078e2cfc019808d01a202ac36d837717c22f0413b8bc516e7178477d43778eae01145ea838916e62f442088b7506ee2f1c09f82190da10dde7f58bd507120db4815837696e70e240228609087e4a1420d8bc70f062efc109929307362e3a245c48b17a6122c5b9469986521a625b9c3eb0e1a16042c1861709b2137c304817518ae05e47f48c2f170e429c8b684d909be07b46188bea891716041f58c3d0b06185c26c84df09162f64386817518ae05e47f48bb116e6429c8b781ed175a30c615e8945939a279c194894495670474772470d8b0215c41e9448b8b020fac0af848309161c3424390a712f2136455985830c2e137c7f4916f14da277c0f6832920811c362c0815f090615c4304870d0d422ae2386c15f02ca160c30b8c571fd229e2245c58102be120c1f5838501ae01042c186170ae2137c26e860907e61dd43868c311fd21a842459223113229bc9d781b1005e04740be522382ca0ca485389788917122c0b28a78a3cb136c1cb5175809e04248ba51d9809e014c21d51d7960e07628bbc17907a9444e0269112960f136426d8b06a2eb137c26e803b280d454e04780db0151446e10b923ea20f182420f4aa5845a19bc55250fd8092083c36650e9801a02a2872c6170c120b4c62750e38b0215c41e650e184b2457a772c03d1dc9433628b851500c942168428185030e2d627e7c5d31f9e1d4a863c4db09be432a846c11700960e248665085971e06445ad507981f204c27cfcf9f155e475c510505983f2071a815d02b1799410e1c4838718b140ae5e084f917a930166028c6c9fd7136c26f921a980b301427c8c4a97df31b461e84e317dd3f6e4618bd49dcf160c30b8ee69f8f29ac4e5832714611eae89e87ab23c53f0e1168aa49f43136426f8b329f3f3e84195832913b93d2613681e89e6b1fcc7924999875e2662795c5e1068d3c9e62284bf18813c2632d8f969dcf49dc7f448c391862efa772c17902e61ab276ec2bb2375346e30b860905a5345e01b8211187d1b0e2c085710d85336606f902098af15c49114c0397de30541298b5297c308840ff4b33844607a2598c00b25112c760848be09613315c6014af1856e0aec7224ad185420b72560c3a508112a961d38994951315dc2bf85e494c318ec8464a4d874a3faa50bc5911fcd26c67158ee909723bd2494ce2b1dde13047744927897e12f4772489b889a19c22a6c54b0a9a02223edc7db089222823f2cee71a360f7476e47e19dd63b841ee8d208fb7249c3ed889b0d8e42ca3edc7db092222623edc899090e1b1c029804f087e1f6c26183ef115a11b445a8fe71e921654452938b038e1b2c32288010f2a41e483090c7115d11b6329846c8fb7014c02787a10f3e3f9478387d5116a194c21e46c7913211343f084491142123c026843f115e3d54459861d20c2144c494865d0fba1f6c3f28fe51e0e1b1c49188b50956226c1d7848708ee34740c384c4925318fc32088b50fb2071a3f0c7e1124f3c5c45947e1914a188c247805300a210fc3f088b5089a22bc31f892310021e5432e85130a2e4a540e347e1914a1f841f5844d0fb2071c31184491142123c21f88af0c82145c255865d11361f9424390708fc3229422488a1091e10fc78b88b30c46113445787e10fe61fb43ca8f07124622d43ec81c7124b190479349238b7e4f6a3f0c8a50c460084038866b090e226c25590c5116a20640f4863f26ee3c94400884d0f2a049c82c86608fb31724328932e8f870f7465f474b8b323f6a34fc03f2481159610f81fc88db013c029843c87a31aa479d8fca87870ec423c439b8206441a1a8c053073501960328aa506a22b0457840659e2e0d4457883d11666019449489251662126c52687ff1e6e1fbc2368f1d02be05b40b487e11faa0c9c50b863b078511b61a890b315e10f461a8935515e10d461a886331e220d46032835109222b421a8cb3108da285c2b289b106a22ccc1e883e915490f4603284871252249452687ff0fde19ac9c98b1c86a3189403284870d3e0c9c552824106663e8c0af90e308ee1e443fb8925066609047d18f29021a05ac49490d7005e) (ReplayFast.packedGroup 6 0x16041e98b1d0402001c2f3c77700960e142f34201847a136c26f82070402406a2f3c133156604f44308b7b177245d45d24007963a179c1c2804b0f52056c2b8823d0db212e461e858107a604cc559813d0742010405c8f77170221845bd8007175e45d45ca45e78e461ea42bc8571047a1b642f38a710eef1ea40998c49084210a45934007806a0e4c2e783f90eee1b9c0034b1d8e461ea42bc8571047a1b642f38c5314e311248eb4723889a1ea236cc7a909b2136c36c844d0a9d1b6611e85790ae217a228ccab3027a069a25cc23d0266038406f8c0c85af037c0d3423d987a1ea420883a1008216042b882d707a603dc5b9851917122c245c1823d0432083c5be924516f108f60998519187a1ea420886d916fa050c16b8b3b01b200cc1d085710b020f4c5b98b890972012c11e46d982660b5c61e87a90822146459d80d900660e842b8858107a62dcc5c480f700824ed47f18b57009e010c029925d16e22e0c36d81372341146625c8c3d0f520e842b884110b020b5c1e98b730266185c26d86090db203640698b5116720e5c86393b516922d0c87282d5168e13e45a082bb13f60ffc22e85188db31c8c36c81328e4730f416b84db16b22c74391839716911c8e5ac8b1d0e4604cc09e8c3d0f520e842b8858105ae0f4c5b9804116ba4974055808b000a002c3698b61031a29c402784291faa04245d94a7189b60e5c5384b618f5230f426d8b61072e4a345d94b6196c610845b44b59987a1ea41d085710b020b5c1e98b7302662d445ae925d167f2ee49468b6a964f31940c68ba4963b012c099813d006a15c461e87a90b020b5c1e980f7074201041c4872316f61b3436986e50016045c05582b3167a313c0278b411fc64a045a347238ae230f43d4858105ae0f4c07b83a1008208641078723168e49145a14723987a1ea41d085710b020b5c1e98b73026644b41258fa1218e40fa36cc13d0db212e616b8133156612e45a680d9161231143918b59176d2c268f28c3c8e4704cc61e87a905ae12e45a680d9074215c42c083d316e6317c559813d006a0e243918b6724ba1b6c5f8923f21fa08646008feb18451c8e61e87a9074215c42c082d707a62dcc25c8c5f169a2acc0998041009a431c58e8c010e462e8225cc5710b020b5c1e98b09251a30f43d483a10ae210442c082d707a62dcc58490c7276a439481f84db072e2cfc5598133027a30f43d483a10ae2160416b83d316e631b45a98bbb1896036425c4b0996122c9a5aec0d916b345f48a5924c964f04cc25a8c6896132acc61e87a9074215c42c082d707a62dcc07b8133008210842128b0916722dac5b18b59071246c410c820f16c249145ae4b09956604cc069813d006a30f43d483a10ae2160416b83d316e6136c26f818b167a29c45d2925d21962fc487e8b92956730f43d48411171512e61c4886085af03bc26f84d922ba30f41e387a90742104409980410c2e182416b8b2709724ed47f18b09009e014c5598b6516ee2e6c5ac8b9117320f7415e885096ef04cc09e8b7723212d965b281329567014c0288043009e04cc5848f2715662d965b2818b17392ace09984bf070a2fac5d08c0104122dea25cc133164e04f461e87a90822137c26c915d15662dfc08b86e9170e2e7c5d884bf09722fac6118c5d04221084622804b177f0e148124bb1987a0f1c62a4bad871240925cfcc3d172f0f1c09980e516112e1e61e813301de0f1c5c3910316112e1e61e87a9164e04cc09e84df09b245742088b7f170b045c5bbc6e524852c9e61e87a90822137c26c915d156603bc1e383a1026601045c38b85097e03845bb804f029e10a47f1808917062df4103804b070a2c9a5bbc133187a1ea420883c7170a03845c384bf09be13648ae8b7716e22e5c5bf8b7d218e08445bc82db20412e5e0998c3d0f5210449da818b16ad2e0626c84df2036457481f4b6d8b0613642b884df1e922f7a430c0fd0da51ea6304841b023a048c0988c3d0f520e8c4304b4b870e30fa3d4c6090836048c08e8131187a1ea41cf8860960f037c06c8b448f5304cc0d084d102661ea42bc8571160d2cfe025804917f52c1e84581d90bc62c1c6364b0981c24892559c035006e2dda4bfc97f019129c65d28389173525fe04b809b0301146626d921f0a32433428f8a0e83ff251c2438948826704cc0ff8bd88e1b08b47c1451989b62f8c90f437781ca2db20ffd15516d904ce0628c3d09b604cc0ff8397179907fe61e81ff078e47945a4925d0db61b9c05f83771736013c5598b83186a0ce46108c2b027e0adc08b4377a4ba1b6c373819123222ecc0b98b8283ff30f426d8397187a0ddc2c084d90b06185c26f860903fe429c3868b8311da05d462b8be71eca30ac7f48c3086ef07fc1bb85830c2e136426d91e518922e0c3868175017a315c5d98c2b1fd21ab428c8acf038e0ca44bf46ad958e25f41948a708a3300d41c980d7008a145428c8a37026a05045cd8c43032a1094623448b8dba02a21bbc4db04370e5c6204133987a122c099837683ff05e43864133967e31545a5925d0db61b9c09981ff0d5a086c19d8c148437302c5c08c1f21ca4a045f241ff826607fc10d86ad867a0ce4605421b98120cec60f41ff8822410c5a584d9073e49745f886db01a200cc022804109be086c81181ff024e07ac81f86cd16ea))) (q (q (ReplayFast.packedGroup 6 0x5e01d803f0f7a3c5c03b8019003601e4310803103fa0c1459386532032005c09888a31162205c43b832b03a238ca018c03b007e1ef4277884309de3c5c49e832b164e243c0e88f1709de24f401f905b276223e4722848711bd005e00d803b007e1ef47fa8077003204c403c81fd1e2e005c448936d1025005e00b807501923c5c1748643006221041938fc11cba33dc5028277067639e2018c2a30d0600f401d8031007e010419291e31c66326c7498d491836397467b8d990e8a073412987d70092023407d8e7906961af419d86e32512382a13dc23704f51a8631391288c6b38ec40d8c9889e738dc12c8c9489df3c5c36c803d007e18d436c887309e600f401f84ef0d423502277c6d900ea13bc03c8761053a224432388230f5222c2350c76109e600fc15b86a1066e392a3b0c76109e600fc71d47618db213bc3b0892c89e71b64277892d09e61d8614187b089e713cc36c803d007e411c36c84ef125a13cc3b088411056242c2c7803d0082207c3e488d709c6355c15e8eb2903f1b647838ff311211d8627986d903a21d8448544f38db200ec49a84f319324c5c420881b84b23a02279c6d909de24b427991d1121513ce03a84ef00f20a7436c892d007e01042d3909909ea13cc439861b0a264b0c44847b185124c5c42044ef89de206c01d881f0f62094c65047b1903613bc3d8881f807600fc3fd44ef8b3a13ba350c03d007e390415e8d4e89df1b6401e803f09de21cc31ac63b059e3cfc44882ff116208ec49a44ef8db2206c11884ef036223d431a92d089df1b6440d84ef064a22c411885c1007a00ec0bd816f11b612846f7863590061c6c87988c689df206c11885cd0db218d42ce881f09de242c5a186a11239208e15191788d431b6449a863f10e6170444886a105424baa40fc6d90b3a18d4439881b03a21ec601f8e488c6b18d440d82310b821b643d8889123ee22c240dc6d90b3a00ec01f87bd10811ea601d803f048239fa36cc5e70db2173459847438c7e198236cc7a910461d0c40d8b2720b64ec436c881e8e8700ec01f826f0e85208e41187a9007e21a441a8ffd0b5a24042ca92bb207622aa411c7a910aa216a40fc81f2072208a443c2371619215601e803b007e1ef416788551025216e3d4803d007e221c167885585fe2d023d4c7a9109f18ec58345ef865217ba3d4c5990f52191c42788690b8218949ca484fa092213c79287ed1e0e3fca3d4d049110e213c82d87a90c7e3c943f68f0726b9213e5a2859920d2212c427905b10b640e485f8854968b1874312886c9687166c01f80411f751ec631d87b0968318ec01e803b007e2d0411d8f3f102e1ef44554b41807600fc03287bd10752c761508b1c8ec318ac3b04b3f9e9a3c1c24d85fa967b200c3cd86c4967718ec84b4b398c8e45a246bc5b30ba520ae01f8041105513be020890b09de24b2460c04716f5179e01e803b0bcd0afe17482a1057d1b0602386c08f533c5c49a803f1ffa24142ca81d900ea00ec020807b118240e43d488d6966301ec03a8777807601043bb4b27807e010431b859b09e92c76269902e9613095471c4b07807a010420f4ab38e3e15ac8954aa5832a06446c04a7199b6064c65b4a05807a00fc6998df7057a382a476c605083d21866e491511af11ea61db87a8905718ac86447a9a4560f3a3bbc409079d1d862d293408db316542cc882a8d43224443982e91269179e0d881828b07128425188b68a3349741ee8bf8813f027c06644138826186211ec51f0b66165431f901510064994453885f23f5016632d80588237001c1aa85810ae20f341b985190e4605e43b081770db2137c26c915d000e0d540bc821b1fb6185c0bb85831fd22f242b886090d42136c86385e7047a40ac08d81c7140a0c9c58d47618a321c8c1b98179178a03545ad811d0bcd1c8e0038355220d1b668428baa8bcf00ec26f84dd222514660038355097316042b883d486e70dcc06c80d31672428c90e4377800e0d54871437381a60dda11ec4db09ba49d210dc3a716e504ce1a48372800f30f4099823d000e2e5c583400798c204cc3d484b9000e2acc11e84b50bce086c28c8207042e084c5b645e789722acc3d481330bce2d745a784211691179e09984b90ae216041e98b6103161ea42f38c4708522e8a2f3c421084a2e6a10dc133000e12d43d484b904362acc09e803500961b341c485198a321b6c373919118d210945d3451982662acc2b8858107a62d4c5ae823d09b2137c92e912d04962cfc4768c028973318461e83c7000e04cc25f8c54843730f455981330dca45f400382012322086c1e384b922ea2e7425f8ba08973001c0998bb5097e2eda10dc0070f5204cc5a68b3d096a10945a7400782662acc09e8035047a30f400383c7160e086c58484b90df61bf41008b4522362d2225cc133187a001c1e3823d160e146210dc133187a001c1e3823d160e2acc09e84b90436490c099823d160e2acc09e86e50402045c5a382b305761d845a0421b826630f400383c7047a2c1c559813d043512e60998c3d0f52001c1e3823d160e2acc09e8aa504372d44921820197e21b9459880aa800f08f42c0857107a612e436c80070402314c60885e7042a3092100c007047a086c1008219042e302210dcc3d09b60e4c1c4821a840312e455992350265001e2b886d90972) (ReplayFast.packedGroup 6 0x48ba473c28925f5234e05e826f214d1ad619991090d6922f60d681a90a99097e2c9825e90cb18b422e88318c9619d2404c0ef05391a5e15090fe83670c0c18081b3121a134230ac0370072189c274426184c23c5c48d426184c21a5c4698b411062166430a87f510be2cc447e8637117a00e400383290656071c43282a716863f9c455892084c318543fa8711168220c42cc8033006e08c413046978c2a1fd43888b41106216644048033006e2c9c1308233161918565a088311e4a219431d81270d2e234c593841f0c2a0dac47e4697968220c47928865024e16645a281c70652185434b869311fa121c30e88e7122e0dac82e4b45968220c479288651686444430e8f03122d2d0e24393d311cd18562ca90570c2a2cc25a0c8bd018a16b45a08b4301ca4eb40664b43806602f463d4b41806600e48518d11078e31ea598c0370072188c2744b2790120ca4586c6ab038d097e019803704bd2c1e06d820b1f16454a526d171057a1c2437483d6940b082c16d893f856e46ea00bc017149924f600b8ee68a9b005c2a64351802e0d4249cc017272524d600b90748b43005c2d04931802e4d2a496c017273d247600b93a89223005c97a490f802e3d02486c0171eb5242e00b92de920f005c96d4405802e1012482c0172045240600b8fb091f7005c95148f9802e3f7a47ac0171fc51aae00b86aa888b005c22248eb802e3d3a471c017241114fe00b853e8367005c0d94885802e2212232c01708c9234600b88d091c3005c7ec46bb802e1aea190c01706410ed600b83b491bf005c7ea48db802e3dda463c0171edd00be00b802e8113005c04448b582760b62459c03304aa40f2458c25504a231ca456cca104a63922455c68726c1228e85193aa8c07134c31382a10c05159e2b085671f7e1a4244dcfbf0ea5226600b83a51e251a3e2de868e9123165c9f0481f8096207a100c0d9040100ee151803a911b012c5ba474b8cfa1d2a340c681213d1a662cc8698908b0c9442248358c3e20d243bc63b1ecd0f5e09a83d690eb03f40894133870604ca1e1c40b078521ce31d8f3890db18ec8ea446d895611b2285c6510a1515b6340856c90d318ec902485b8c7642f242ac5a51f49213e2be91a89097188496145b18b624192423c6491dfd1cae313872a908b189c48348438c4a4aa2420c681266120ee310913a906f18fc95c48358c7e4b3a415c039246d00f631d91f0801f005c1d4822b11a1002600486db01560014007803c903f03845df481d9c3e3b4c0c78d0e90371fbc79b82a3239a158418547e58c9e45023f0c6cb1fee220a3e1cdbd1a3a062c71547bb830e32fa2c1c655265d15669c4906d1c8d103e22684ee8187030c2c183b7081e4024488440f81863c5c49f8583076e4314241884502be05bc3dd88b48187103c3f284970fc2160c02980c307de0edc78b8483103615643e183dd1c491f0e0af92691b75156620787e50186160c3f083ef1e2e0edc241881b0ab20fb41f88497097e068c0c58dbb0ffe1fbc3e1859f267e01440268ced0086008403890c503d2339401b8209204a1ba40bb919119651f0e498866b120515662ac84bf0f85206e0af8175218a05bc99f859f1262240c45687bb106d1f0e029804d009e32dc1ee8d7a8ab3014c026804f0f8636ba061c7e10fca206c40e8583076e120c0b790c502be3c5c061840f092e1f5c2ac859f079a0d5440f890d105e3df4452481f903e22cc49c823b1129207e2ca862300a601446dd88030ffe217c3f784e509d2415c28982bd0a1a207c3dd87db21ba213240fc83f0a2e20ca2acc05300a2010c027807100e615647768edb1b6e39c41c4820f16f520762c183b70906013c6db8d5d031605cc713481b809a345240bc0fb102704d48da480d8c0a10ea3f2c7e10b0622ec4068f1d02be42fc86288990f7620723f0c583076e4022207c40f0b051f5e029804f089a193c21d46c7828a050c330440f917216fc251806f00da014c027807100e60edc80488e3081e10ec327865510fe07644748f5110061edc953440f80de01c40368073076e402447184a3087e113420781d922c223aa207c3b71e3a42cc037806d00e201cc2cf933f079a0dac20788e3017a057c41390bf0d8e3c443dd88f68b0712b42c188fb11c2232c24887d7090e3c5c49f4583895a014c02685830fca1f8477a88b7090e203678b88c88fcb160c2568053009a1f8445c47d780a601343f242d58c760b52218c14d026210c48df47b18a763e723d4c25522a51dde00b8f528ec3005c92446d98b1e164452c435986920e0c1ac4683836e1da428b81fa8c1b1b442f3c6db24b913f634582a7240513be316841a869709648c242d3873e1062168c64f0c5a226a0e6c59304620a2412e407b85420ba435040798c760b4203bc26904da06fc0f54075802e013c30640418c760cdc16782d3044607040f4403f802e049c31d82d323aa14fa01ec039071613f200bc84f002d00ee31283271fa5005e00b807500f6179c3bb40318c4a4e7200dc591257500668f181d11e9a3c6a00bd049007600fc3de8f1700ee006400d8079002e21b441d8935065607f4182888d164e24140e881311c65005e01d803f0f7a01dc03c8017060a211c4068f1710e613bc43a803b007e00c45c6884b06664ba2018c079003607f403b80191d2e399416d81311b4d)) (q (ReplayFast.packedGroup 6 0x49c0be9125053e21b40a180df03422de410b82b302be2e4c01a811717121ba437586e50e7e1bec17c81a70c86149c87e9025009601145cb82e10e661bdc0cf84b5172236ba5c9c12703422de42e78b93172a34a25c9c12710da2e4a5cac1270c76060c1e3841e96f32de409382b310da2e547078d4d01be04f408b86e50df6069c5cb8d9d030a062c6ed8cfb251a3a7425f8ea2972f049c5c9c63b17252e568928b79170e2e5409c8215024e18ec1598183083e2e441e38b97006a2e248c882db0dd237f4735881f1cdd2e5e69c8d5b1ac212fc10a8d431a720b6c66c4b9596f23c145bc90d3056608545bc8b95027e045c3748035224a049c31d90dd083e2e449168d831b62207c1e38db49723014c5c84b9590da049c31d8d2b17273e9c20d4b91824e060c0be81270c76026420f834f11f12de65bc8b87824e3e441674b799d522e1c1418b7905662e445c482db1ced2e460938d66971b052c5c5c86d02612e2609f91b9022d2e1e0d4886d0262370a5c1c5a70c563cc25bfc1ad0111246e17d891a9577125455d4b7d87160d248d54b7b8c760b2430c4b7996f22dec10b820b1cbd2dee5bc8e57041e39ea5bcc20d0432085472c4b779cc2082c73e4b75837a3e3a5b9c2b7065911ee2c5847b26210d668d3835896e3050c68b4b6d829e0d425b4c21926712d9e132929a96cb195421d4b6385da0b7c09d866096c3147c3d54b5d9ada37240c58cca90c321840c38185197526265388989030a06246604a7196ba26245384b5d998e35a40cb8dcc84a7094c6798c7504b233825add3f501512d6609f86d296af32d41ee8d5896a7084410a8e3a80130e2c00446358c6a22b63fd88ac96a30d7c0174b13a63a071a584c599046219f41d785c316121e743c787f5111217cc8884b098bfa17c49004aa583f233aa551c54f073a0e5c9794097809a025c1da8a7386a600ba353c0ef16010c2e19482330b321a9c185476182ae03d43b045ef846617ba52ec5991625269e7ee8ff2802f013400b49a58c16105a4d1c395028a12dc16c49a1806a47124cfc1bd0a0601442768f81076a4efa4c9c0b105d201924c4c1871549020e041939885630094158497d825235fc0c2818b199925b615182a5139524f6151893c92bb0a2413d494b81d20222158c023056124f61508a268443014411080888cef07bc8f383010ced22c60e081ec80330a8c1928018907708cc9c1482f993e20bc1288259192d20be5848c8e905b03142a847fd8102021c14e47d18c9e4f32354cdd71bd6173c6fa42539162338c1298c768c5300e401b8033191911ce32382dc88c728c415089dc83fb41ac51441b98d5226240fe89a703722a8c4be41b98d5226240dc899310061dc422481b127be25f20dcc1b90d5226220dcc46312da1f440fe89a708e61ffc3f788010e5e200c38d849312ba17043238f17134a45ac0af835d1296189415086650ace4da4791858d0372268c3fe86288d53118c35448298c4a0c9c5394463860e118c0fe83348d3b126c55043bd8936059452e43bb87760ef40174485855207a2231c48508c62624414896d0d3a07f44d3882f1e3a42cc0af816d091e3cbc193894b05fe00fa231ced10d3a20bc2438463132520a634e8829132620bc231c1b108c60d0a414ced10fa220a2314c629133d06e60fe89a7047625b40dc8ff28d5342fc4b6469d92ba07f44d389a3047625b441489a312ba07f44d3823b12da1a744d2867f094230e47fb81b910021aa441d894a83ab06dc10481d522f64642414d0bf13111f4624384859e2e26920fec97d090a267c414898912ba07e406286b312da0ccc73481fd1a1d12162428741066625b4416836d0fa212ac4c447d192ba0a9411b8485091e1f443a38771224625f2416c96d0b92194493d8511004a00a4414898902e205944be81fd018a333a414c4ab09091ace0fc85bd046e0a9484987d083fb0334065802500fe07f2242c95d2152267c2de81f91052268c32591150d660ccc4be857d12da031411b82a505021c5c79b8fa90fa2057c2428988905347ac32b90a9133e07e44d0854f0a364cac73b87b721ce08147c087e3038a4f9c03c894a8fcb12a48074703842a30fa354c2a7105e24f434586a90fca268a354c2a722de18fc25086a916a21ffa0dcc61d10021e5431f81b912964374858937e837318043ff87ef10021e54397863f0c3a06e4243936912ba0ba49f3851305ba07c40fc930d133d06e6206840b0c0217f430e88010f2a1ca4401863f0cfa264c22481b112ba0ba49f3897d0cc216fc1d7839520660b0c10981b90f3a4f1c89341b9905220b40dc81d5260e1c0a5a8cfe5237a057c0b78989094211e41d7897c969f085c16c4b4d8c32105c1aa800696930ba43218660968f1f8c9f34b458eee41ea16ac227045a0b524e7c9470652273a5a1d2fd08352d06226844903b12cc607e8edc964f01e415481fc822703ec0894b0d8066036c812481b864e206a239c4930b521aa46f7879108e524862d3928e88c7117423181b292370d04342c22300f118a6323864f089a41ec16882e30a260b7c0948f008b53124c4028def092620148a48aa11242246c03284af0d961a8c8e185bf0c9a136c56986850c5216a49378618924320143fb8493090e450a48dc805092637bc2ce8805092616fc7fb8a3a922f15bc35948fd828e) (q (ReplayFast.packedGroup 6 0x262460dcd73031a37ca60ac3a5079d30468318e1485930b24113918e97332e647184c0f81a6036463d4ba19742389a606ce111b0a0b6c6ff4c0b826a04fc6cf41ff98160c9c0ff4c0b92d6121c4b44c098b5a09b2601c1370286367a600cdc31b2e173c6db4bfb8b9e3b525e4c2db1d3100460778010972f03944be43ab9c3e0eac6f44b85844e3da24becb8512fa333c0c58d7292fb061c0c28cc48f772fec4be87bb1afd281607d8a0487732e5c5e440a587720292242c4851efd2ffe1da8b5114e5121624282ce97fb360c71681931b9d2e760238b9c97f725f46b74bf982b60c125fbc14310552fd6115886097e7050c7ca4beda636175a5f5c57521d92fa61198f92929748f44a54be5a41e03940c04be3949e0fbc51d4be190fe0fbc43d4bdf936e0c9c4b94bdd864e0cac4b345ed8bda4c0c58d4bd3851206e428f894e97a318943a94bcf8752407a5cec04b17392f362558170805700d401b803318f9009e013802a9793347c0c68cc2978f060c5e2c411079d2f065e08185031236fa5e0cd71031a37c25dfc4210a212ee607281de976f182c20f4117a322045a5dac0e1072630fa271c03901c2138a5d7c185031a379a08bcbaf022d004611580109767028401744e3871630fa0abc2b702ad0ac6158817086b700dc271838f06b52ec6028821d01112ebe5d78d87057a36625d7c2b7057636225d5cbab1bad2eb667a8dd70322365a5d5ce09030a365a5d3c4c10e652e7e6878e1f031636aa39ec0dd01a234522bdc035236515be10c873c859b18ec2b7857b059a13d25aec025005205c24bfc0e1174d252e91c817091a332949198d1490c301344a541df90c22d72002d0dd0b9a00141d281df03621a9e0d68408800b00140ef9323035a06c40d48127022a18ec19e833b017a4dfc4368181168648e4468817126a6030a0efc1272612001208ac1df05f60b3a002c6a7000a039c093897e81db06b40d88ac0800b1a9c07685cd173e43740938181000a48b45d581151a8d2eae0028c98973f06b40938b9f0539045608a86db0dce46446cb4b9f844608a41674115a4ba33d2076c6a701da04545cf80051ec51a9e09386a70305122623484888d4f03b43534b859ba2337c0c88d8481db01c40768b848d4f049c3538182974334540c58db68d4f039486e800517420b5c08a8b9f0b9a1a9a5d3c0d31a292e8e76884bf1d912e465c88d3a9743049c916817c973f049c1679125055241840f44b93972632ba5c2c2fb22490456093840f022906be0d581af0111045608a85cd21ba413c8cd41158b9a04525bfc4bf1d1114862c8861d1f9d0b5e67a8e090316365a08ac1270c761484167400585ae0bfc00282d70b9a43748cd8115058e3ff208ac5cd024e001431d8115083d19d648883528aa70b6c91742d7800a0b5c2e68127059e089c1d4937f050618ec33a8552920f04e46964553a4aa154a33ac6750fb24ef23b2cd9f1bba064467e4675868e05645bf4521a31a107a16bc63b05ae19d4308912485af1734002812703ea463416742718d0e1724050890682af04fc8db82f8822b46349c740ed855602d429f40118aae1f6404440058506049c1598b8500221aa400280ed0b9e357407e81150dd21b7413840ed856632ac6b380fd022a1ba436e87a91d7d001607685cf170a0b5c00283391d9103b616b80ed170a004414186a9000a055c09382b31ace03f408a86e90e121d7c86e85211dda038c6e18b9f044a0d447718385235a230476c820b07421d925cfcebf1ace18ec72a825122e22d0c3b2c8db211d148686e82b3024e2e146b3801105061aa407e81150dd21d7c38482d701da00140278521173e2e84112876516da0e8477191ad1db12e8675f8d67271e3954154825122e215948474b9f870a10a47714521970a3bb2008c00505ae055c5c2812702ea2e7c2e782171aba329475b80db04aa0fdc6db88c116b60e041c48521011a3b6c0088d1500a63934073822501112e7e1598cab1ace036c75f8255015e1b6c37383d7022a41e46e142d7970a3db486e812705660b5c5d085cf1aba3ba45cf84b51db610847754ba19dda12fc77b42d79eda2e842e782d71ab92e867b682d71acd2e7e01a821701be04f48464b9580a22e525cec04519792e6e07d812e916b011c45a4b999b86062c6914b97831e062c6df4b9591f200bc0de938e9727062c6934b919a5a062c65a4b79a7d2060a002cb790b9e00145c28e9e970f012c5d64b85972a03d42e693d31582437216bc13d022e3e3416b4733827a2e12138c5cf0506329475b87a90d5100165bc82b3042e2e4c5c485cf0506049c31d85cd16862e5c00280cf08120d1c5c68b871b6e0b6c738400596f21ccc5c981270c76107c1598217027e045c375873f05f2149c37486dd0dca00d42e78271204a43f4025800517222e541e38b8d170e320c6c7825501512e468928b91171a2e1c6c84b919722388a5cbc28327751cf61ca873c97272de42e78733024e18ec20f8b9917262e5c0938b790b9e1ccc31d841f17322e4c0c18b87171a085c1598d2d0272354c63f8d4504aa0b6c1799335015d2e66093863b083e06041e38d5c972f035406d8c71009a026c01f4b9382ea0f1c69b47338286037c5bc821705661ccc5c98271822e2304375852704e12e4e2e781a1172a068409381830316039465847338342) (ReplayFast.packedGroup 6 0x13746da8401000e0d5425c84cb0b0211f41d284d909b61c8c22f852d121a081c1b9878311b631a46028bbb17de11a22bcc57906ed0dce1b9800718962fdc613446988d22b9a2bcc21b09b2136c2bc854e8c1303dc1d288f48af33f0c795421b8b02001c1aa857107aa086c0bc8722843715e430786091bb619cc10d83769363001c1aa84d909b62fbc4d84ddb8ae2184c2bc822902b6001c1aa85812422438c1d2801700eb01d419b8b9e8af30d1c309866f0ae215e42f2800706aa438c25c83a501e2114c3094dd185fe346a6e7c22700f137361ca929291cb0764472851711d126560398071132928de1ee8a36813f171c2cf809d013d35de09c81431b0934fe14d857f0aee23842a185e3073e4dea66ac6891ee52dde69f8b76997303cc14e409f813e162a64dcc9b197233540c88d769973061c0c28cb8979339a45e48daa9b8f3aec75c84bb1d6d33ae042808706092ebe5d78ecc99cf113c0ae4ce399d6339c6718e0c883b181420e4dbf84d24e8c1364db59ef60dfa6d8c43d06a210e26abc63f23d21982605c20f170d241e6058906807300d401c8d569b5f303c69c8c889b530a244c6427d8b8209f26ced07d1d05366e2bb90449b23193c84a4b4d969a105c9e784368e030d241c1870106e9363e2a190609b1704fc6c5415382a623c26c5c1391a4936263028438884f109c30c4d878b9e0fe2675c14519d531b632a8c6c88af116422b80889963076450189c104762742458c8b1038232c26c1c22703cd2f8e1c882d880ef16b403b4a6397c6298a6c0c2a505b932ae3138caa9aff3234826495d955626dc0328a6712ba2cb26bdc5131af52d263108b48946f0e1451b4d7da0c206e25c1c62b0a8e43023d6c58f0f590da62a38369170535ee8308b289af318749ce4d73930208ec4ab4b298bda2ca26b8c61d0cb935be4e4823b143935ae9728ad68f63022447087b0839b1c440e64add95ba41ac51e4d69854a43fa340c68113c1356e2d28d5a9ac31d1c2e48c5486c70d8c20e4d5b86d618dc9784d518a3e44f26a6c6250c4627e21e6c5750799352e06b92f88393091415681c88aeb15d42be85e297f72fec74146178c2e38726a4cd311b91350e2b293b89a7f083410a8e5a9a73303c0688cde96b3085406a8b589a2f021468b4d3789b218dc8c94545844e30ba2a1c5450a8602220dfc1bf16650256047809518f534ce6868de7032236a25d7cec909763b42110c3a304410f261c383951d81092600e8021017a09241e44a8d951a379a30bc6170cdb2ebc6b646698cda19a430c4d31832635e230bc1851b51184e30b86090c26183c5a64d2ba1b200ba694c0cd17f9216e28f885a9a4f0a7c7bf4d1f847628f268dcd1f1a360cac8144d1f9402274419489489a37266c1928a8e9a2f01f42044cfb84ca30e2675c13b19d533ce10c923e99d7051c6bb4ce7828604dc6cd4ce599ce362c0c58df896a316b45f58f2d07aa090c11f8b50967b2cf45504cdd92e20cac4eb4cdb99ba336c25d84bd1c2d15be0a3856e99c704e46be4ce1878e05dc20c4353873e0e641a94c778b3231da66eccdb1d8a12fc70c4cdb9d963b1c2608e1a925318fc8e7865e924f187c32f44b7924e24a225ac4b5096d3366316841699af3cdc3f7830a999b15343384cc988060ff40444cc7837e088c88b4cc3847e00ba25bce2b1dde12dc77a4cc19d9a12f470f4927924e38a425d8e26896b12d4660478b875e1e2c9d24cc19c5e12f477844b5896212d47144c8f991e2a3a5f3c5750afa17a21adc00706b620ac5f34cbd8c7e1fc265bcb05150e08ec5244cb381ca428c1e74c8f991e2c5a525cb11151608ec5254cb18b4a4bc2657c00706aa02f425c4cab90021ca4401885f03a23ccc9b982c4993f36cc6e184f91b292ece5ae802702122eca64dcd6b1992062c6e34c9795ee4b0457d4c9587520e942f54c1587423052647c23b149d32364f2926c9907252c4c44c7d892a126455a430995020c245204c778b2a06e200cc597003126c660288fe896726c42598e27096a3baa259c4b3097e38ba3c4c5910f1131d62e6850498e7065466b4c719a1e36ac0c88de898db244421e4c658b9a468a5fecbfd184330849ee4c5f8c3a3f42004c0dd0011226e2d9889a8a330e1428c4c41a1ce3102231c96d08c50ef624383bc98bb127c89148e78b26239a62cc38323591bd624f86f4973704d45cd4c5784124a420f0c54903c131562db90f692df07944b7450b8b86142a2b6c5c30ad921a632088688d07083c3414ab3892a2aca28cc0dd0a3108f6310823c92631954498492d8caa24b2480c5891201314e0e385151531313e6ff8d95031633c25fdcbfb1d912aee9ad849b15751616700813f1a6115ce2b985849893359475382bb1ca5311e77591a51d1d3116144899c8f5b1eb42734c4380a600bc1a7841e91af3f147e688d698833e4410282a900f130f618b83349873088c61749219aa2352c15a8d3e87770eec24141e183c2248261bc03520cd30d68e585d69863163c2c981b8985f12140f741cd8396073260dcc1b1ba236140c98e2e9837306c0c281891b81245e7888f1f0c0a245a616c3d50b1207241da4c2b82ee25f2612c2ff068d308e1d48fbc9843063c0c68cc487730ee466e4bfd9b0a38bc0cb8cde97832f045fe4c1f81b603747444a71827a050c6a7498994e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29dc54182310b3215b201ec33706660cec01e8f5d038e09bc0fc82719bfe39d40c4818f1baa2d8c678426f866600f40e38f5d06760cdc35882710ffa020c7de934f1f6e0e741fb826e873b15e45cc9403189e009c27c82db06fe36ca138c33b06660c4c01e8f5d0d6209c21a7c1f91ba909c60e38687269e3edc3308fb7038e09bc2d689b084df07e4848403d86760ccc19b90a91f6e00f495b931d277200a4217802504e100f619d8333066e004401e85c921523edc13787fd010649f41a7839d2772070c014813112fa001c5ae439d8ca21724854868d0a2210bc25484211822500c6278c0d1742346c16d84c11b710d3e2d2929684df16b41374271979a25f2137c271069e0e7494b80bd079e0f4c276826e869f09c432885c90a223e444694271a53209c493d81db047e3eb2138c295215212a47b8403d8ca217247db86870c760ee498e8511073a4a5c23d82cf007a01e41cd82a9069e169c138434f88f60b3c1cd83b9263a08ac1598fb710123044a018c4f05b633146c68c8504b202348c2427189ea0d3c138447b87724c7432885c90a220e7494b822b03ca13ac40486510b9242a4343847b0ca21a1c4f7427184e225f223dc63b02f60284980847a8773087431740118ca60042148cbc116c60ee2008c31306660cec14182910c66004485481c70bba3d545558aa714f2031498245dd86660044854833b06260a443198283122e071c53c8b29221d004678b82910d620cec19983130c660e6c0088aa70d0e0a0c1fb934f010629e44d885dd018a169c0e38c530fbd00460bd80bd01de2a9c55587fd010625d40088bb10fd22c4a319c5c707361a1c2cf9363136205f22eecb5d085e49ea148c3330522120678b8aaa85230cec19983370902071c2ee8f171f6e0a444ed82e928050a462e48633052a0a444b78b27059e144498e8121118d18ce85487fd154e12a453c8a8f0a0a0fbc5d045dd86760ccc19b8481038e3edc9b185b192fa13fe14c829b16ba009c93d8d43263a17744638271023a339a240c4f71eba0cec7db866086270ccc19d804f009a01443ec8313038e198443c4313866e0ccc19d89cf0626120458c8895064e0ca44248815151a001444544818fb20c4c441804d009e01c4039888f090222547aa85551102145c5cc4481911e220c026804f00e60ca440a8a8d11163ef428d8b9886271f64039828309fe0c4c1938329046e120448c8871107e2a340328fbd0b620bdc48444818c660a5c240463380a201340278661106512060368051009a013c0388073053a3ef4240866110cd120611b805105ee001448a890303f2145c3478dfd030e31ba189c31300da01c448f8633090244fc14e4313846e0a9432481f90b7a2f5438c87170e5e3cdc1708fcb00a2013418944ff854a1f64028804d163213fc48f864903f216f411b8bd50e321c5c3978f3705c23f2c189c3130322334227fc3290c9608dc5ec864903f216f45ea87190f6a13fc289909497b31f6460c8833151a001448a49cf809e0cec0268c10912f225c85288e08e271c4c4e7832b064e25a2389ca85131e0c944fa425d8b3214b4389825c97ab414c1a34bbb87ca1dc47f642f181c60bc45f14bb396821bba552c0c51549216e31f885b08652e96956910c972b191c9af4b3f89360c9c59f881b0fda1ffc79e4ab3890e2aca3ddc17f02fa03941cd87ba9703193c3168618953b101447085e88c5f3e44593458b867a2e7a296c5990d2512e678e8169153a090a22cc63b0c9e0bfc317867308b21532121c24319850efe1e283bf0b150c5625c83150a592dee30e902696d7061c6904b638d360d1a573cae718352d3e321914696630b8c41b4b07947207e45664ae7a16a2ff2546c297068d290619b8f28800f001c66a409f800e027a213c007084d092600382488cd3001c33449ef800e2dea4d8c00717650b3600382cc84e3001c138447b800e11ea4cfc007133d10c600384308797001c1e548ab800e22aa209c00708252656003929c920f001c9e440a1800e0282063c007018d21ce003887291ff001c8c948f5800e483246fc0072281230e00391be807b001c01e48b5800e46623e7c0070f9d22c60038f888f13001c7c24783800e3de22c5c0070b15186600386188e4708dc85646c386da317234bc2e90d2d19b633680648cc307e462745e38aee15fc2f1415d8cbe2d3c3304125824a0572336caf5148208ec5404617a5c62cba309c4a10f11183e28a8a588bdf26fc0fc89ee8b032e5496c45799f6e25f225cc617097219b46a445719476279c1748ad68a7f18fc32f452d8a5a14fc6398dc88a7f06240c78cca8a5b2a3470e44df8726361a26ec5c11afd136e30588b089b30b8c48344b9831234c2234c0a71a7106fe13181be86ef190c5b1437380662c1a1adc38711690ac6155853e8437043415841a38b3217ba08dc2111661001e08d800706aa16042b891770e45046e10d800706aa136426d84df06ee01c40288053132a046c8158bd511fe230c65781e882370ddc027811b043626540298051008601c41b9800706aa13642b884db09be11a447284b9195e2e0488b81a306b511a610d8377132a013c0268ba503162daa1bbc00706aa1b0c46f811d0e450dce10d800706aa0ddc0288053132a1c8c25c8bd917020dcc3c189b086ef2f642bc83770c2631842c0857109b6) (ReplayFast.packedGroup 6 0x40407d82d71bad0f860a583f707c239f419c8e8287c3375c2ae86e30ec60fe474485791d0a16c421484251d0e3a3c09983e1214633d22d8c579073610622bcc3f91d120e6c1e381808abb0e6c6a388751d010fe6741839b1a8e06843d98e7d1d022e3c6eb887507f2109474586ed0ef610bc7438387027e110c25d8e8c87f3052c5c78dd70262008c7478195248e33d21f9c219170d0b5e0b98d4681d745fc92e40ab82ea326204dcc1f015502460d080eb17560b5c2d88d97031a3a3c9468e890b4e026c2bc80470aba305c6098e8d16fe30fc2e981a70baa326437d86ff17e21de489680ab07e60fe42c9809301224a942da87be8bab084c1078e3b1f22396a2e9c0eb0342039416b45b1806a00cc6a381771931169e1c883851d16108474345718212412c5b140eb81d60684825834681d704246eb818719ea040c6a380f9004615c474580c901d63a242608391206515c621285708af3033c0644571829e3a3c0c483f71bad157609b813d1b2e0e6c6a3453d83624f64442452d8e7a488446844f5856e08342bd41c184821a2c05e86ab20063f8411184f50382435c0d5829506660cec256818302460e6c0448c151b122d32288c4bb1de106be0d08ba109824d420d5c2411fc2400c11180bd0a2206ac0d7890d06ca0f3a288c2411fc2400c11180bd2612048c48683cf06ca221227fc2af02ce42ea27ac241017a24e48b9447b84620a2462a445f910a2d420ccc4a1033109e6324827888b7117484e4453809e25f21ddc16f07750bae1d491f5011109e62de81f9263d09be0988db084c3048c673403d99e20b6c6624011866e41ec78b935504c200f4008833706660cec14182eb0ca60a9411b91310e8e1d1438d872f21e6142c561845304f207e456785c9220209bc23d4279854a0a0c17591310e8a1cbc11b87470e3643cc2298ad70c86059417082791f7204a40c585b70b7a371456984ff159d114e56b864303e20ee42b882dc85d70a9455c8af7046e43cc38b8f371f96057c0be817f0736049c0728c9b05d227d2148c45f08b62382130d355007a004419b833b04c2114c193832905220c9c194823705063edc27a80050b6e164442b89f313be214c30e80c521e633f466f87170d92050c17587ef0fa64e7495285d7097e2ed2148c333052e0a444a344f5846e0a0c55a89f1131643cc38b8f37024e3ea4167815f04ca05ea229c33306763edc70a8d051822061c1cd8de502124daa130c45300220594346803d054a0c4c19b833306761a1c13085c70526076430e85111bca2d8c27a4511852e0a4468d44f58a7a3794608858d13610986229801102ca00f41528283046e3f2c3a387450e361e6c397879521e613d42c885b724e24ccc7dc85d30bae03040f881f303f2144c1c9931d04c22c1c30e837725f113d60088237050600f415281651f961d1c38d90f309ea2afa285c4a9202d0e7624a848707391156002894e88a7004424a8487007a0e7615282371f5617cc24a848702ca27547e587ed0e921a443c8855f0e3d00f60088313066e0a0c01e9355073a114c22a82970a16121c24a81650fd625844ea861d0fda210c34889410abe31dc23b86390f2623844f281211a4e44c2285ca4312b208dc30e83290b324aec296825d137e1fb40e58f4d00f20a7c82644558162115400d8005137d115624384950fd6275422a87ed1af2258222ac01b13aa1fb49ce866b0c3a295c47d89c688a74d5401e801106260cec14184530b8e0a5c14c84550b3e4f1c614845f1539115651e895b06521152229c03d002202c42c884f52576114a27ac44909e9141e4618fa689eb0cec25484cc88ab23bc5194453800a270201ec03d26c63c5c008803d052e258c522833305060a444e4832511de28ea148c337067621b4093936a807b004419b833b050602c401e864b163208dc1488a45082a08dc58c8a3b14c643cc2ae90ea852316dc3258a3b018a43cc38e86c91e8e1f4c1488a4f14c612641f2855f0baa144c339850b0c56183c52f429188a6129c266403d8162004419b833b050600f478b8a67147608dc87987171fca3cdc2758a45094e42a42668a5f1846146c22a936507ee0a42275c165093e0ebc9ff403d807a139e78b8a4e807b0044141803d0ac216342ad855f1e3e28ec5318499018a43cc2ae83e4807b0a0c01e80b109ce3d5451a85c3018a0fbc5f644e7816228ec53182370b6e43cc7e485d6807b02c41418f1714ce08dc2db851f0ba61f2438a90f31475004618983370666004401e84d59e2e28ba01ec4d509ce13ac01e8a2c89d71354273829712aa16641188a270506187427586910fea1c6c8798a2289d7121c9b18a2489cf289c1418a2b0b6e41ec51684eb090e139a275cc5f1d4a144c28d865b038e3bbc8548421256d139e9aa8a2489ab0a4c26a8865145913565158f17145e16dc14184d5216e28a226ac61d0b22147c97f85d30a420d543e6878709ce072c00289bd065650044aa447b8a0e12da008c011073b0cdc83d426fa15217245df403d8c96225a008c33706660cec01e8011038e09bc32885c70a2242a47db9363085e16c2137d0a91f6e4ee40128029179a25f4020c39b02f9004626a803d052e171c008831306661a1c14193631f6e09bc27b8f5d052e0cdc19d81f91cc242446788c4f05d203141cd89b1139a166c020426f92e6)) (q (ReplayFast.packedGroup 6 0xc4c029804d00c23b241ee8ec286270c4c2bc848f099d15e624791eb0185143600885e88627143429e85c7062615d62cf85e88a7b1574465450d8b3a14f4286855d809a0314030450d918a23248a4880310021ffc42f87b70f2a1fbc28688bb23da22fc2ae906b10f5157628985752011143631f805300a2415c2ae85130a2e143445f455d8c3a197c97082e3056a072c8e988508a7b1a8c22d80c28a6b0c9c080430b84760c2c40a452da17e12b2283d035217e2132234c5a5267d0fe633488f087c316d460e43d1892222221b9c63f23f210ca1adc6210c3e00145054359894616fc0628bba869703349d543498736060218fc49513a90b5e4a0832913910406080826f827a09bc8f989f2827b0b5c13789f310e204f44a782d9a18a4b741cf80bd2346141442a8076827b09bc4f9813d13b229749aa8a1e85af04f44ec826f13e64d8c50f887114ba24d44a742cb854a191c1e8426f84de04f44ec839d138d09be1378a1f058f4fac0ec426f827a276413783bd03b109be09e89d910e229744a78201836202f49848123023a2d4422f83fb0a7904f609e84af16820c7c09e8f1f143a080450f88710d5627cc2508ffb04de01942d981b10382253c2cc88030f3613441f582890bad09be0d884af16824f1a09ec871027a1aac4f9413d83b204f450f820186661d0486b89c714220814877413d8b823c5c50e84931bde1ffc3f78871090e1e9c335815f141207048de8d5a82033c5c50e40e7886e36249e8841681bf050c06f8702815f38446ee81891d4d02160408085010e09ba056c42b0a0d026ea028692812b181420b40619a0a018466f809502ea039c67e804f067231c204ac06119be014c689805119e2013c662802100e2015c63d8033013605cc6678095020202bc6888383069204f41ab87590eba1af436d81b7015a4654674413d98f6018466f809b02e6333c04a80e719fa014467882b305960d2c67440af809e33140308cdf013605cc6678c7b01ce33f40298d1300a233c402b835b0822346409d833d00ba09541b9409b98f6018466f80e719fa0144678804f198a00840388cb5026a026c674813d015e079c6e5824b05ae0b1a057c04f198a01446788cb5013633a40308cdf01ce33f4010807105660f5c37486dd040207a412580af05af036c7b14201996a013c66282b307ae1ba40288cf1013633a40738cfd026a018466f80531a26015c2768d23041e0e245868f62827b04f4688409b84b2293203ac4e106b20442030c0531a26013c662802100e204dc03a809b19d2079c6e5824b09c2080463d8c0f058e34441a4806100a6344c68883830496013c662813700ae2caa163c0531a260144678805709da348c10783891655080603a809b19d201c401080bd03cd026e0278cc5026e014c689805119e200dc10482c71a220b5c1008cb501361ba41e3881f1a2908060278cc502ee080216bc2c71a2201446788209006e013c662813700a6344c02b8c7b181e09645268cb506b6104468e8d19097a0b62163c05119e208240278cc5026e014c689805707060b1c63d8c0f04b22caa163c13d05ae32d209ec04f198a014c40b8d1280eb014c689804f198a04f465a8075181e25fc1e388171a2101d6159804f198a04f465a83d70dd21d7c36e86e5006a04dc0d080e719fa014c689805119e2008402b8c0b1a460f8467482c707f21b34105805d08d234441a4912100a233c4105805d01ce33f40298d13004201c40f4915d049631ec2968075253219bc68c446989da45740c143f980a6344c0388b6f07060e1c6888d1909da199c45a43e18566013c662813d196a0f5c3748709006a04dc0298d1300a233c402b820921c2207c8128c7b1a2a0e0c1e38d10827b0acc0738cfd00a233c41658ce9027a0b5c63d82592312438216bc04f034230aa09ec1a1181e05dc22940e780a2013c662803d027a0b5c0738cb486b70e0c1c38d110822346216bc127027a0144027803d109104f6171802100e20acc90c8ce903ce04f41328d05056e32d40bc8346827b0b5c09e8cb485af31ec028804f007a331409c82d719be05cc6828ccf020204bc3788bf10f52017419d8d0e85af347403882b30042486467481e7003e16ac6e5863718f600cc027801d0342303c0bf8b9f17fa0b5c56d817085af0144027803d19e208340298d13198a2dbc18b816f112a21f43c4848706b63462100c185199d04f615b8d0481cf3c545cd4075840e039c1058cfd00ba0e9c07b807481cf0e1c106805708d2337c09e803304021b32055c20d05b61b0204dc2bd07ad02461c881470d9d01760488e0907c2365c02380ab1bae2eb40c98e831d1e0ce473e813900ba05e464c803321463a2460f809b0b4e1b6c3688b6916ee2d4c74881bd0f89026e0558dd70122382402e81791932023c04d405d812238241f080ab175a01740728c9880bb351c0488e0907c202ac6cb8dd71d060ce473e81011d020adc08986e901ce06a402e91ba81cf024470483e101562eb46cb8dd71d060ce473e81931d1e0b6c72d90a31f223a2460f8e3b0b4e467202ecd47012238241f080ab175a365c6eb8e83067239f474081130dd21b74073804d040e2ddc5a9821900ba0224748824b245214d42a240ab8122382416b80911c1202ac0488e09241e33d40b98d47012238241f08d97026a03aa16bc3e11b2e) (ReplayFast.packedGroup 6 0x85410886ab1d023924759807519f5023e047842f1d69023e35e8de5011e00cc3648e971d721aec44692568d771af46f2808f0d923a5c1f9814b042a08643558e811d7e1aec1858eb68d930fcc360c3391d611af65c783f28d772df475946ab9d2e08443558e4887e7109475c842f1d6a385435d83f31d720e1c70a81450f011aee06c80d327c632821f9c4bd1d750f7e74b8709194200cc07a805d01b608541f990251d7e0e0c1c38eb31d7205641ef8221044e3994724863522be104482f46b980a64cea355ce971866083410a82191cca3a0475f916710da267a347c22324a519be17d916300f119a621588de849308ac12441df873605e40ef45ff9a6617fc0ca8193197517fe66581971ad910e621c843d08960dfa245c53705a10f5e2df849707c90aee20b8397087500360238211057626841eb918b0dd2003424545f7990a31ec0c58c888be3147c0e887ac87670ebc24f81651f5e17f42f885f70bfe1e321d8c3b107661af2333c3551e650b860c282e08cc3091c0b58fa28c9332348f14639800a2732319d36b11fe05f2137c6250c3a09bc00280648c5f02243c4423f847e4c2a307d31502fd18262e6801c8bbb15240f1928e8bab0cac5ca42d98c4218fc570401d803a0b62100c01d04010bae00e82ea835700740d54291803a0a420e0c01d0381117e00e845e877700741dd44b9803a12e222cc01d08b1090e00e82428ba700745a245cb803a18222d8c01d1a7d169e00e87608b4300746c74457803a115a2cec01d0f61150e00e85428b0700749cd4579803a34aa2aec01d1999153600e8cc88a7b00745a84507803a30b227dc01d14e513e600e8bfe899f007445e41b3803a06ca265c01d113100fe00e803e801f007400744c9803a1c32254c01d0a99129600e893888f7007449a446d803a1682232c01d1239114e00e890e888b00744864409803a242a202c01d08090f7e00e927e87bb007448043b5803a23e2190c01d08890c2e00e88ea856300744714249803a21aa044c01d056101ce00e888480e30074232406f803a2382036c01d0d75018600e832080a700741da4051803a3e0a017c01d005d013e00e8088809b00743bb40438b2611ea010cba31c3d007e2d98c34803b01bc859807300da3c5c47b806111ba124c039806d1e2e23dc029804f00de10dc21f806100860fac028801f003a00840268c6d099e01c46c9818b19dd01ce027806f009a01ca036c04f00de0134036807383622ff2036c06f21660184124806d00c201cc7fb887e80e701b4029804f00de10dc21f8061003e007401088010f2a1f5c5a08c6d0c7e18746b8827311c901b6021806d00e61024030849b06161e843cf8fe51e0e1b2c1ee85c50b050f7646a88bf090e1f52185c04300c2126c029804f00de10dc21f83eb009a3084264406f80c21a8c03781b1095a0c2c21f806f03620684247806100860fac78e815f02de1f6c1ee84c90f421e7c79b8f07226d0f7645c93f3100a1bdc7ab430b80de014c027880d06163c740b9841a86170184351806f027b06c4256407189922b2c968406f808601b4039806f08121674038855d119101c63eb848f00de0f7403086a3095a05bc038815f061622bc7be8b3f107e435409e430b87ba01bc03086a3095a05bc247807102be0c2c3ed8f7d167e08ec42490d510290c2e30e816f00c2010c029804f101a2d9486e92b1082e372c1e387e10f7a200c3ff8c7710be3cdc3f786930616306428388a5268a2062038c15f091e01844508f7d1e5e0c9c41390d510b901be1ee8043003e007426584a502e21a2c029804f101a010c03086a300de01c49e987d7082e2d94182834306320ffc2e583be8493128424d88cc80c30184124853c87bb013422942498952010c1ff806d00e2092414e8011036201bc03880bd03060d0c09383048493092485981b100da01c435c806f009a013c0398c82849306c42538687008601bc036807100e60d143588333129609240bf406180c214f21a7c01124f101861a7804d00c23c5c06288c8869f0134030834f018a22e21a7c7d9009a018402183eb00a60144027846d0ca61f5c21e91d9091e10fc1a78e731b7a3b7c26187a30f421e547f287ef0cd60f741ef88bf118a13ec27c8d7087bf0f7c0c8847687bb01bc036807100e6235446c88cf09f61874139434f809a018424380c5116d02ae09c80aa818700141b58a651ab5010e0218f430185010e0218051009a1f642ae834f117e15e443d806103f2065c73a434f87ba1f64028801f003a013445f80610af2064443d8bcd069d15e643d87d9117e014402781f91b29133e48f81f9112912a6029804f09524a2a1eec33304fe133c19987d9009a0f7447488bf018a0fbc68343dd86660f7402890ee899f0ccc1ee87d900a243bc48a43dd8666222c026887b018a341c13f8be086270fbc776420985120172021c3dd06261734029804d009e01846d58ec91d860e1402184cf1aa9010e02182b306263b240298ec3070a013403080d7009e36ac1ee85cd07ae1ba43bc83f480870c4c76480531d860e14026806101ae0144734804f1b560f742e68043004201c42bc8d55006a04d41fa8a370eea082c1048bf100ba392c92e81e704ca328a2bcc3131d92014c7618385009a01840278dab07ba1734267c0d707ea1dd45f8819124ba37a40bb8ca287bb))) (q (q (ReplayFast.packedGroup 6 0xc6e18d89f6867727d452282e915ed0c6e52382e915f10c5e6b28dc11d4e281473a4311971e0e6c0c142f58d361f0a16bc59f07420ea41e642bf889e112c0374213a1e20cb2105c16902de4f5400340f1a0c20dac2d2900907aa0e9c07842078a2a235a0cec63706d63ff426d88aa831308cc194849502ca3d6455983110f2217d43fb869882a33bac8518d2082974ecc2724095873e02520a2c49b1ea1050606e8c24809b013426785c701ba4bb2026c0dd0b8e167c2f4840325da152c0268346827703ec49f41378c6e2eca09ac141088504ce19b858a823702f429e410b8c420afa079c61f124901d603a8340807b00f467e40eb82ce0cd2070c16b005d037614c907b06061534327829b0532115c83d83030aba182c026837b1eba152c19b9083052e116433b845b1632003c2f18f2919b6195c6e88eab1c263ab47218e631d5e051407080370426012499e408f82de12b203ac00f0685008e085808e801f0cf4011800f024e0b3c95a8c3880b3289c194895a8047003c02c8009004606c419e833b01ba03cc08590d7229a4fec94d817302ea03ac243807482171a34085832b064e2552079c95b06562702075c9bf0656256206ec0590676037486b914d21be059c0b5817301bf310c27c40dd801e00240118f17011f258c51783251391003e0d480590012008c0d8833d06760a5c2d580b101ba023c00789c91d320adc6aa839b0235023e0d4807300b20cec86b914d011e059c0b590ab063600bc308857d20e60de421d400f8e823d7400783271d3203cc73481310736083407c91bb1aa9003e1418a27137a16dc06f8a2d0c5a003a06fc6250e82071c28d8fd1090e4d4c51240dd80460a5c09a40599e2e016203ac0dd194e394412c894080b3016406f81c100b2037c19d90d70012008c19e929b01d62504974817902ea01d206fc33d01be054486840eb9d320ad4725405980b2008c19e833b026603aa09ac005016104ce1598009077203ce0798e991b5639a409c820d05e61ce437281131aaa05cc0658c7081d7016419d80eb023705cc7db8c7081d7008c004805903620cf419d828301d5042e16b89bc81d73f1c74c8dab1aaa136415b80fb022627044de91bb0dd6126c11b820d0e7e32f417a40df8c760cf419d90d70a663e1c153891b00f232e42d88b3280b30cf45c680eb01be002478b808f00460cf419d8f9f0936052c74c8ed3084a10bc766805906162eba02cced50792086402c40759bd23a646aa807501fa0adc8dd9217041a39a2075cb8f0736142206fc33d0362008c0048f17011e293c5138b8d064e270206ecd63056e3a92047c33b00d501d66aa8e991c96046c6f4402380460e6c0b980f3067a0cec5e48c71244e3e3a011c33d0676008c86b806b1f1e2f22035cb8f00e9008e78b833d06763a64004808f03620cf419d802301ba0adc4e882b700d627743a08f5d21de071a035c2b70342191c7eb849b100a1bdc0358e6905b6067406289cc80d70a0c0f88f911f1e1fc47258029036a08c486791c11b5645ec0894023811e0adc09f81b101e60cec06f80eb00463e447c78e4b005206d410890cf1b56044c37486eb0e121cfc8e082f9049608ec7cf4023856e04fc734806b041a2e3c8678de9004621d406486eb1a1e1cfc17c823b020703144f440eb8e823d7473481f9142627ec9a9839d0bdd037e19e833b01bb0ee45c6806a801f192c418800f0ce503466c682591909023e19d8d5480d701ac6d54075863a0abc867406b85b639a202ac0bd04d2234c9a3839f00e500e605e845e801300e46d380091aa603ec09a806b00aa483c0ba8d0501d6328202ac06b00720152035c0391b4e379403581851c2901ae6f280391b4e06448aa8d0480ab1dfc6084009801201ac02a8eb70072369c0c890a31a09015602a83eb001205e45e240559d720e4401c8da7027601d46f283eb1b8e015465080dd249a1b6c816844280eb05cc004406b82e6379202ac179001301546508ebb00123ae40bf8e15097a048c08e812701b200cc01c8da7026e011c6088eb1251a1a6c75b805d0722037c74b806b1d7e085c33d84de80d7385406c80330072369c09b804718660fe40a983171276195c732820b1ffd002675d8e150072002425f8eb721463042004cca108223acc093817f006600e46d38e15026e011c608928d0d363adc02e838b0012037c10b8e97230e3afa02ac0391b4e38540bb81851bc9012e6d38e15031a3af201cc0391c2a015475e9359031215c46f24039873601545c780391aa6379475c8ebd1d7612c494386ed0eaa122201ccc33085210ac75a806b074a241410390cf01f2042c08188b51aa63acc01c86c11d2e04fc758833b022201741c1804b0dd240941ef80d527c501ae02a8ebd08523ad475b83db070a012c2158c331f4e0e6c0858d53006a3ac419d805d01c622d475981330eb60ce474b8075027e01aa02ac42500a901d674b820d042a08447328e810d1e392202ac07500aa328406880db1a0a3edc7404055885e3ad402a8eb307e61b2474b86bd02f237946a98eb9028e48c202ac3f30d923a5c35e807502f237946a980fd1d72015474092870dda1dec0a583c71d6e371c06b84471a0a3afc1d18bf480ab354c02a806316b22f9468240759d720fcc0478ca102f21af46f28d5301fa1b2474b8147085e3ad402583870da6) (ReplayFast.packedGroup 6 0x3c5c4db45a39e2e2b5a2c5cf17161d162678b8ae28aef3c5c4ed45759e2e2bda2b8cf171509155678b8aee8aa73c5c50c454b9e2e280229ecf17161514ce78b8b168a2b3c5c51d45119e2e29aa287cf17151d142e78b8b2c8a133c5c53344fb9e2e2cda26fcf171585136e78b8ace89b33c5c55744cf9e2e2cba264cf17163d130e78b8ad289733c5c56c44b19e2e2cd2254cf171375129e78b8aa689273c5c55c44899e2e2bea23acf1715e5117e78b892e88b73c5c4e444599e2e2882223cf1713e910f678b8950886f3c5c509442b9e2e263a213cf171305107678b899a88133c5c4ba44019e2e26b21ffcf1713650fee78b8aea87f33c5c56343f39e2e2a621f4cf1716350f7e157802e857b0af449043db819e032c669434da1464554268409fa0de174a047cf17013e256c4b191f312b211249e990b71282023c4ab81b1093e134428593c708020fec4b2895f0ba608f44b0409f87b60d3404f8f1707b6258c243935512b1027e4ab80c507b61a1c04f8d1c87b73c5c1ef895512c6259459f89410c760f6c4ac86891e3a42cc86e816d0c5d0f7e1ed90bf12b10f6e78b89650926258c24383db12c2187431f837b0f2a255c81c827318ed0f6e1ed895f12ca255c78b89632072478463b43db9e2e25944b18487142e255a1a6c95f000a3c5c4ab8963069a258430e90a107b625621a6cf1712ae258c1a68959000a0f6e4a0801b27f625521a6cf1712c60d349fc89550d6a25021e6cef50a223baa1d5c0470272154a0a6c14d120d0e667cd827c86af22c491d861886a742fc1ab8689081e3c74859935502be05b424783990c7602241a943998fda3d34783810107322ab47fb8a2c87330c9c9b84357881e0e6420f836b06ad0e6685f863b02023c941cc897323e612e405e937500390e6631d81010c6e473419385951e3a42cc9aa815f091e3cbc59143578d12103c20d8b431682113c1db90b324d6120c1a9842302da23fc0b78357011204041cc8b3f152d0e660808f250d1a415c01c8bde86af2ab459180890b2a473408043538f12106a10ac2150f550d362438165092a0c7c3f6939d0be617d4897847486932e7c3bf83aa840f1914103432187de2cf20ddc5c1046207442cb84d30cfe0a8432386a510062004403885f0f3a1cbc58e8615227a3ccc1a68569081a0e3c1ab8759076207dc0dd421583a2165c3138233064a0a8c3a3874510be1c443948f3321024bbc35082c5071e085461b4313a5663cec7fb42f18f2a1ca49f392f702150bbe41a91d118a247f417782f081e30edc3d780f08623099440442d5817a05fc0c0800f023a046a166c31106910a4e33a802e84f30e9c07a804e848b0554039423f84ca088c1e0880911ea177c1e38cc6837f1934287400b8016460a087c10f108906264ce81d912b608ec4b541519c82393c32d8e54824b09e4047c08f147e06fc5248245011e28fc0a8936314a9023e0478a2902a229540b2812514b60a4c5248487031206e40a88a5522ca28d41f588a9133104960478a2902a2295411f83bd1491023e0a88a55011e296c11f8124811f05440478a54824b049452441bf82a2295414981bf14b509160928a5a84530ca40044151848a29241148a3507de1264062815084530914524822914b6123c166843f095628fc51a83af0b6a0fbc06283e50ee21e9478b84c3090e2962166ca350452296c16682d5095628fa16ac22914b60ccc51483b31e2e1b62166c245149208a452d85cd0e82294c1668a570a9e146c51a80c50626428c69142cd848a29241148a5b1632442c52c86d91386189495d8a35214228a49fd8a3e848b091413ccf1714b109161148a5b04f20ccc5148245147e16441d98a3484f308a413f8a5a848b08a452d84a70d6e08a452d92c514b2129c85486d906660044514805d25760a244e181b918824b6420442299e2e08a452c423f87fe3d0a114c125149206fc51f84a1000a270c96581b903560fa451441bf824a47cc52441419e4a06e2092c125145228d40a08a3f090e40e450b8c77253e29520a0c125217e28a2092cb3f077a270c51f8a351e3a16fc0d181b925ba02f42d6823f06be0c8203fc017045201fc0df8d9b07b60bf4092407f802e0a9c0df85eb00fe09140a085c50ae9050600b8229028206fc2f5863b0aaa0e8c20b424584520a9c00b81bf0bd6166c2f481271efe4e3c276841d059901fe043807f048a0b52114c1270451091602784c91b9d08a60df8141054e005c6cd8fe90bd618ec3458f7f271e41dc3c48427087a480c92888ec837f049c153863b1efe4e3c52082fd0b6206fa112c23104f107a617e82fb009d005e00b808f8ca6406200bc403054e07a47f48017044a19ba00bc3cd054e07a47f483f7002e10140278399011e10da0f4c3cd054e18ec2c48247048209141ef80f7045216c402781e906a601e49c7802f066e041487d43df854e15fc2bb83cd07be0fcc1fc80f50672013c6e78a8887f30f342a682a70cdd0fce1d385e487bf0f342a690fb054e467c112c17310ee08947bf43db854e3fa483b814921a10f3617e812121a1005e1d282a7024e3dfc0ad938f044a013c07a80170c761a2c3c4866917f90f262c48247048a13ea114c2290d090e8625485ea870b0e6c20d437b8fe620042d143798b9a345a1a0c0c515b10af65788e3f057a3a5219ec16f2019)) (q (ReplayFast.packedGroup 6 0x1020e9c61d0c861a2c0a8800904b6096406480a7056a13d40a18717001e12843328ff70e66069c3ff8c7f1aca1be40be8fe501ca1d8c0af83c3172213042178d5d16ae492c6ac41358012054412780a7056a022c14180d1974a277a064c0a70012054415a808b0e2e0cdc007839b0192010434d8177189e17dc12c90e112821c1c2f3803c81930e6c0538009056a00440078f8f0e120cd40da869b02ee0c1c2fb8259065a1abc09a408b866e01e415380ae8083022c007897d001e0102045c011066a0c1c27a80a70012054400780e901ca032404581d304b2321c0bd81850736034227acfb709e90f061e0821d038623d440444f5801e36bc38b897f0782034c5b780cf014e05441088009056a004419b8335098225f418c88f502ee1ff40418b91176200f45c444c187820e6c1dc831907ee23d404143b9801e05f2000c70517e20ad412c8001015105467db8ce90e32003c26081511c6a0124053814300120e6c6a083b9245a393c03484f4877333a40c38dd282a31c5c7c78029015e46f434d8ce902a2020c098871882a33e3c05791bd0d3633a400784c100520cdc1dc80a7001203740a8871d020105460c58d8d07363e9c6a08e4f02a20adc2f08ba71c9909fe13f81008ceb19d408044c181a613040728ce88e2f1c5c057471d856e35041cd87198316363238bc2411fc11b760048dfb056a0cb43a78707026a457c0da93b91bfd13066fd80d91921074e15a832d0e9e1d4438386dd22be02a46494135856a08440e940af80220cd2053c337014e32740078e110e3202bc0728cfd030e377421283371d42003c7088717015e1c6434d8cfd01a63a9425e81a70dfa40b41cd842f1a9e3a6c1c38134814f0cdc0078e11014e1c6405784250e3902be7088ea7015e063c260471d9d4212f475247199b3e3844a0181850d363772053c337001e384406c8717034e1bec5f88337001e029c0bf869b24ba33f238bca710736300a260c69b19f90c461118310892f130466f443782e6103a121c24318110e961cd8d3a86270c4c414894c843f3844714856f1c61055e69681571b3d05660e38437064a100207ac159043e0e9407a88db0b960ce402e8f6104ee4554687421f843e18ec24b83390012003c02e85eb18763b2476a8bfb015a038c1c98217016236ac023800f00ba04ac38b88b319451c5e0ba80e518e1087e0078339035a1c5c10f91551b391c5e22b8bf8892f08b40d686ac802f005c03f800f1b3644147c3817306724342190c49706411c4e0d481ad009d105632784148e1b0bfc03a47099f1e46f419a4703a0ae06e21c2c3850fa11c060b392d287a3121c7f287ef27960f421a7c34f0959130668c84c11a291b1e3638bb48de3083481046ed8cd208ec01146eb83b219e40c48a2714ba294236cc54b13a2280c52e89488d0b19dc00441cd839a1d1a038c45d082a01c40d945fb90361ffc19385fb0f823cf22fcc5fd0bf23c32328c283200610c602185b70b5616442e684311b5219444b98685137212846f788030ffe115442f87710f6e1fbc1378031090e26048758c5d0b9e023c83586d9026e06e236cc70109c91a162d58b1503b211549fc89808ca316ac2c883b3130110c602185ab217e25cc00d845480870a2402140bf866e0172021c24b00861b3402e80bf00e90eae10683aa817f173458080e9278630ec40e8b9f0c7610c2021c6cd00860cd4004824b0b26173402e8083066e194485f86eb0a1218bc30c84fb0aea08c43238ff30942235c40187f1003e083c38d81f11526303405f8c2118062ed425784ac8ca30e6c1fb817c87c3384c67f8da1030e0fdc6ef427f86560c94240404380861944342827f0b260f82342c6ed0085194602186ed0ca2010c183824b0b26173434283e1a5761b8a13fc043060e08c414485930496173428486851ac23bf2021c6d904fe0f843298a610202168c51c8f250fea1c6c021932d15990f8653b827f85121b6413f81d90b260f843e4871522891bb619286e28dd70cac371c00502011b6600882088087172402146d3875e17043a58a7e8d9f004413f43bb838a106c86e88b1077624ea044cf1d02da0222366c00f00b91b260b28d0f0efe37a2360c23116be15b235ac6250c46274a349c69320ae18944e9454180a60f52232c0dd0a810c8e9d78464863b144c6be42af955a2aa435a8a30848f0c8c7d1831d0afe091c15789308d7b31f456f849f157d1aee6f98dc103223482040c98b132e121c1ff4071810e020403883a71de501a603482b702ae110439946b5800a277435a8a7a8d6f06c40be46b58c861ad4289851f20c22a6a35ac5b509b2164417482b30c3a47bc9f382830fc61f743cd87ef0ba22f441f593230cd114362e3850c899705542654045808a352a356c3a902b6013a355c6890861160601280290b010cee78b833a86833c5c1a040239e2e008a1adcf1706b51a9678b87128d333c5c6b546179e2e185a347cf17192d1a3678b8d7a8d0b3c5c4ae467b9e2e35ba33ccf17191d19de78b8d1a8bdb3c5c2f646759e2e2f7a339cf170d5919be78b89448cd33c5c7cf465b9e2e4222326cf170cf1192e78b907e8c8b3c5c818462f9e2e24ca30ccf17126d185678b8b028c233c5c495460b9e2e2c922facf17112517be78b8a5e8bc73c5c52245df9e2e29e22e9cf1713cd16c678b8b208b57) (ReplayFast.packedGroup 6 0xa54003800104ca092c0538d770446002419b804119123edc0198daf19be023405486db0eae1b9c37981131a760124718805b1c5204bc00980671c4a0e1c4468375041a13dc7af8dfe80cf048c34f405b87520912024c04704322da46e68e27099638a2003c00f1b0a000401f8265190a036401982970496029c6bb800900223edc02b8cc5011a02a436d86df17e21d3437d81a7095e001c0de8d95041a016a003c0a7001e000401f8267052a2b9c7db897d04ca32141258d8501b2331404680a91aee2fc437d81a7095e098c0088049000e12b2024c00f014e35dc6c28001007e099464280d904963edc662808d01522fc437d81a7095e1b7c3a686db00ae00cc14b80090022012402dc6d1070201cc19a830716e634b40aa8505035d012610c820d1b86140c6ca403f9f6e029c02d80671b2a0834024800f1b0a00fc64280d9006635dc662860d00220cd4007897d00b6361401f8c8501b2029c6bb80010632022c5f886fb034e02bc04b8ba0815f2ea411180f724fa0a746e185db077e0e3c6d6408b80b6331401f925d1909019e7c8800080b700047c880a700b608340078c4f014e016c10682191cee301c000822301d20a7437085d9018d016e02d800f014e00040458f8100ce0b6c0c28c4f0d363752033c0a70002022c7ba82b300b6088c0c580af00ce0a72057c00f019e03a407b902101922e82045c05b008e00fc00780a71aee0004111808b01061ff414e8861019e03dc0c585f7174200cc05781a7019312fc68e40af9aee1bf437f8b6924b22e642768d108117003c05380010536019c16d8f910196313a033c05b008e00fc00780a71aee019c6d7808b2042062c2fb8033057e48bc68c8497072a49f45cc408b80b600240088283011e0cac288818b031a44cc118839880cf0a6c065405b807e003c0538d7700020cdc0208fb7001e0004053805b041a3e446ff405b801e32240198daf00b6389c66f808d008e029c004813b1a76019c1c8838b1c52104471040678066493a02dc0470002088c0538337001e03dc93e829d1c62086415f8e2906de0e547cb403f80b6000405383370622039401f80671f2200f4045903700c5022e069818b00ae003c6bb8d951b6e08340458097897e36f2045cdb723da13842e681a709c61bf46d6876709da370c1c9852b072e327a033c0e500020c4402d80a7001200fc0338177011649f403183c70c0e4dea045c00f12fe47b47af82f517222e8462784bf056e1bc2033c00f12f9018e93e823e807f0cdc7ba8b33004a00fa02dc00f00020cdc6c2804101ca30ac0008311014e002419b800f1a7633ec07d893f043208347188dff0a623d7a020cb7518190006053800900220cdc007871700822f6c6fd82b50422022c03180670002322402d8d3b015e025c6c280fb2376303410e81c304060f0440485c51c4e0f2c1c58e20815f003c02083370022029c38b808b00c6019c0008c891c520e441c68e27078e388204bc05b245a0ee202dc05b001e010419b8011014e1c5c045806300ce00046448177172d016e0078041066e004405387170116018c0338001191203bc02d8381001237ec15a80370292013c1158e31043e0e242148e24800337ec1088009056a0964000873905f21b7418391d30dd9022e0078041066e022c03c82cf05524ee404b839b1819025e0078041066e022c03c82a9277237fc02482cf264a029c6fd821100120ad401b8717011e048412c8c8901de02bc115830b118e09240278e27012e0ea466f8e2901ae23f2057c041001e002419b871700f20a9c1678dfb011e0aa49dc8dff23be029c10882b5002238c459d80af05e60e6c6bb40af836e1cdc39c86d50e0a07ec34185bd145a14240d18a688117029c0078041066e022c36e8307015d022e0458009001e01046fd8259191203940608cde8117004419a800f008237ec00482591912029c15a80110506039402b8cdf217e040c0048dfb056a093c108825b006e022c064922f17120e946bb40c99c5637ec01b8bd709423fdc40286f70c8e1fc478783ab08de0662045c0d1137d010638b80a7001200440a18151006e0ad410884f501160324020815f0d3602bc0b783070262015c0758b710da22fcc3a78657065e04d418d84870af6358a09ac0a70012054415a871709ea022c02080af060e050c108869b00ae00440af816f026203ac5b884af0192126c2bd84ad1ac904c621e895312820cb44a386470dae45ac92140eb82a213d40458041015e0c1c0538009056a05bc108814300220a0c12780eb065e116c22c84470e9e1b5c7f9864709421cec38386fb10021fc417c81a70f2a1da4220861f0a461972075c1510012096c020869b0192029c15a808b09ea08440a18717002203ac0b781310cae055c0e98643026a3e3c18d81b5044a069c50186fb0e0a075c29183c305230a4484e42258c3a110424384950d222dec3fb839320e1055e30e89cb137e408431f866482630044075869b014e050c0048337001e040417c80dd0e72020c37281311722044c0ab41d38392029c0048151056a022c020816f02d60044075869b019213d438b82830cae04d418d81d3142a08941e185c512590f0e008800f0506020c50d81310b6e317c5c884870e65089628985270a46286c50688630c0a497a0e9c51d044904d6020816f03a604d2020c0110e12)))) (q (q (q (ReplayFast.packedGroup 6 0x14c01a408980ae007425080b1006a3fdc400872f27a604a41cd840f00ca08ec5a7805393ae016c0d584d3129a1b4c4f1403f80ae06c401f839b20ee05f201fc01d094202c401a80571fee20043ca864700ce09bc17180650cbe4f4c3ff87ef089200fc5b28035007a08045e58f25269100fe02b93d3003a019c0d884a1016200d47fb88010f2a191c13782e300ca197c9e18ceb089200f4100920700a600fc8618b79023a048c2c188db03920d344be816b02ee244431a934880e3059c07040578162191c00e84a10d4600d47fb88010ffe1e543f78057007a2bfc82b80711516292c2fd8b4121ba27f2038c035007a2bfc311806f21ba4dfc21f90af168101be01a89fd038201ba02bc0b1006a00742508ff70ffe1fbc9eb864722d6057c1de8051007a00d416a835d00ae06e2037c32b132d00fe00e84a11fee1ffc3f78035007e0c4c349406788ba06c40388f990365018e3f7867d0c06050202bcf2500b5014e01a803d18ed014601e8a94803b014400e805313e200d402b8af50666435c01e81c115d207b480e898a80af0074058803500a627c43128051007a070463b85d51315014e00e8051006a21cc27e82a70c7a194c3278aed15ea01949ae886900c5014600e805100ae00d4540832913160c9c4f881270d0e194c46f82ab055218ec029841b214e02f4076818280af007403387ed1e9a0c22028c01d150219b400e844d15ea02c401a882921ba27c200ed0bf01620144327844d09de0e6c21d862d0ce242cc15d850119b200f478e87cf053e4d548f9803500d205cc105801d078a00fc3b98b11157e27f44cb8aff19564432028d355216647cc01a80650c3a014455487f9136a01a400e4051a3e642cc01e8065006a123c02b823b0ffe2a543f7905700a201a6344863b21ba02243c44067806a415c031c03d15d1016e01e8a0680af45240324051803a00fa024c1b1006700cc1a340418d4e03b4169403f99ba0c9c194894c807b3ff4830822706d6169431b803f0d1600f415381dd09fa2e042ab8bcf15460e9c08f83c909f21ae404c8fe8807b00fc34590611ffa18dc37784a5089a2f3c5c29118806b00f401a803f8c6e3ff4830836b0dde089c1d4841f089a113c5e78127009e195405c857306ad00d6264803d094e00fc2c5803508ea184422f886f098500f602083332172435c261803d1f46091c102809d154a3c6201ec0410ca60ccc53081c107fe435c1ee816b02ce00bc2a9803d06be356c1498cb3099207b478c81d1009218b4032899323b5012627c802f06be15e420f8429084205cc6724041a17201242588f0309fa0102024c4b1007e162c2e0814510021e5401a84750d1600f42a981c107fe01240dd82ad09922e04830934d00c901262a9803d006a11d41ff81bb1ab61322020cf190d1a269a01fc4c308924fac25890b9221a200c3b8803508ea4e1c861403d806a11d424f84c2806b00d48f9858a806b00d424c84c2806b3c740af9355096202c485f82cb094d00860108ed10b963302009c5710d4a208c223400b8016004c007806f006a05240be403580de0a6414d803500a2004c000800f177205ea01ac00f04c1002e000800f0016037467583428027000493c800b052e0a4400980350a5a1a1201ac2bf006641dc073401380020afc00780128067000403a401399823b42008c4590cf615da005c29b000201d40f4800b0b960e7c0fa400b8536000403a81e905ae000414d807503d2049c9f84007a1a20cd2001c27f0ce900067db8001000e2dd40538011066e003c02b80130066000c19a803d015a48b413191568007003c003800100220cdc001839b066a434400591bd16ce05ea005c00b001e004419a816f099a2aec7174003801e0024053800116ea015c00983370286034c0c3818f000600fc01a820d212209c4005c0070016000201fc001000e37b4778800b859a004419a816f001e0c449e3834e8007001c00580030736357a005c00f014e001c0008b7500260cdc10c820d212235141388e77029210bc18581771cda39c464984b70a31000e009818f01a6029c0a18007001635942178d59070e00fc0d386ff018a000a01fc4bd1ac500ce345868917b6301c0a180d3030e063c1068bbd18d604240b884250132316c5aa8033085e318c62684bd169500f60a78fa7171600f201ac2b700d215ea009c0a70002001c5ba8cf1041a003c66f814300262dbc111800900220cdc01f839b066a30bc65a90d1056e4a6c01a80291f4e346201fcdaf00c625fa01ec029253500d601a80570ade348c2768d11071a15ea009c0a7001e337c0a18057000e0004111800904960a541328daf18f600cc7c88cf1041a004c6898b6d1a3200f465a82b700d2268201ec057029210bc34f8d211346348a009c0a700023e44678820d04ca31ec0078daf052e092c66f81430012002c65a82b723021ce402b89a105f20e241c186571a464634688400b8736001e0008223014e002419b800f007e092c14a8265000e004c0c58fb7001636bc2fb8b991f22086401980471aee313c01e813b1722010468980491a320e54784404982aa0d42020c03319e61c3c36d90e88017001c009818b001e00fc14a800104ca092c0538d7700120cdc7db8daf0bee3e44627803d041a04ec5c8805b00ce3464689820d0066011c1c380ab0da2002a009c00f007e) (ReplayFast.packedGroup 6 0x8ac0008d8303ce021c04481ab03250226035800702e646f411581e7010e360c0f681ad02f200040538151029e032c9158fe9014a0d84046400780c20cf403580090002017419c808b000e3e440308089171e2aec18b4089845646f46ad81ec80c3022c030816f027901860308088819b34bc692819119590226045813c80d70224035401da78208ac035869b003a06c40418b9e80d701ac0668c7103624c62066c06b07361ada035c0bb00d6198492385ff0187022c29640bb82fe05f407281de810741dc1fb8083067d02c6326820680df4e9403787ff0c0244e2042c001047d009e00285d28037172424f81650b6a0ebc00d808b0cb630c40428233004e11e43c788f301761852042cc310b92107421e81b90176147c5a3808e804f18042fe816527ca2fa43a383252722116a012c02701ee03140b28085004a03346674085893e16d41d780850eda0f941f582d5018630c41d940859fca3cdc2754027811603dc0b2849f004e2d7404280b1043a10841cb802f023a1062058c08b16ba009c07b8165093e02143298687043a00bc07c811d1a6e042408685ed016210ec45a8ee31ace370c4098ed8843b087434380a10d620314364421d8b1a0eca042c653011637cc0138439021202149168434810b194c042837e838b43ac96a913081ef001407b801b0116196c2e981650b6e08dc39187470f364ac41fc858f16c223cc28f85d1043a109a07bc6530896096c21082610b92447c07b86371156071490a42618036136c320851b087e059400285d30c4219743ee8f370e45096e9f584df092a0594329808b1be642a4916849502ca10e40138df281770fbc2da87710f360f8c05d8ece84a72ff43bf8c1a80370b1c129808b00362a0c53b81b32141006e12980050036040212cc591090e0f4424883ef1f69094e12c85c90aea022c24085a30fca094c0ec42598aea142c2d1808b09020314359850884a707ec30c862f10de076c2d840e1a5762ab206ec0e101ba013a0a1c6cf01a6050a127c653095605aa0a9c0d30016013401981530291092631f86431461091e85181ba848b2e4c69a423f801e0d220c9cc470d52064c600422b838209047c380012005089606284de8447088c21b82d4844718b405e81830246047401c8461200d087e1008f1d02d2046a10ec3ad2651076e05e85ad256a3ff41b5811d03b6150210cc23b20b108465488a510ff22672106c61d0c4215da0cbc25104aa20bc12981971901082e33c81d8840f14cc24a8488840b36646ec819119ed080e0908444808b1e6c2eb83930e364ccc388823104be1ee454f804303e601120fdc0430b5501163638bc31c021e7417683d90089077614484a880cf019c83d41d78b5a02f46df881083a7049c1a941c985fe41ea08dd0c525ba0e7c08d8c750015025e24484a909720d042c982890d81007604b801c808317340204017802e00720e1d2790039002e005801c837b1734157403f807e00720ddc50d003901fe03f801c81e3173407841b7874200720dac48b00390136026801c807b00f400e41b38b9a09ba0d7c5a1003906ae2e686a6834f498400e41998b3a00720c7c465003906362a1801c83172f9c00e41858aba00720b8c54d003905ae808801c82cf325400e40ed8b9a03b20abc5cd1581020e2e6808282ab4b9c00e4151a78a00720a7ca8900390526976801c8287498c00e4141a7fa007209dd3c7003904e623d801c826b11b400e4133a61a0072098c5cd109d04be94f801c825b3c8400e411f880a007208ac5cd2319044e8f0801c82070ac400e40fba3d6007207bc5cd085903be828801c81d738f400e40e98b0e0072073c5cd1ee1038629d801c81bb14e400e40d98a6e0072069c5c7003903462e2801c819f167c00e40c98b360072063c403003902c62e6854e815f0ff400e40ab8bd20072054c5e50039029e2f5801c813b18743128100813318b41c2409780164f02046c2ad07bd022e199914f011301d486b90770efe15940998d9c81030c1c37640718b1e081a037c49d0f1501a6251882c80b30164273405b80d242ca028c61d06b500fe0059050807b002c9db4035845a1ab2006c13900190076004803f27d600d40288327003a00f44fe848700b64f5c18f87ec807b02c401a805106520074233803d00ca265c04081b927ae1fb48008f4d21e90196093863b022a02f40c181ad03522d0c027403f806a0144194801d007e26d40588201073a2c42028c035007e0074028848700ca2aa40458b1080cb01440328653006a00742438b1510e601ba032c035003a014424393eb15150146032808900e2007401a8a75075e2c2402889710cd6436c16a40718d2a0ccc03890d7011a025a038d0d724f6091c1be8070812f00d4507832b038226a2046c0b109ee07e41028e66811300fc554808d162202249bf84fd0162439c48981f91ce5022601a803f0111023601a803f1552022e9e9808994360cac0e089b480cb00fc00e849f15aa007423393eb0d79015e0af82d480a716940ee8322807f00fc02b8053082a0192029c03f00ae11240d8808919c6007425080b1006a3fdc3ff87ef10021e543978729095e191c33e86570c3a08ec02982a11e4a2d249f38b4f132615a42398395088604b43c2877d20661c2c1618c57006e06dc2ca8b1d0762170420593070bf1014e9e9801d0942)) (q (ReplayFast.packedGroup 6 0xb241db848302be05dc1cd83bb27aa0aec73f80eb0cee30c4186874710be139431186270a95013600d81d900c20c1c025804d14a2016c65893a1043e2672026c04b009a1654030830703b2187c31f823b146616fc203821f00b1018600d804b0116076402690bf04922a4444f889d00c220043ca808d01de437421f90b31ae203cc21084230a26069c0e340ef8036022c85f8a91009601342ca81d90492187453785bf080e087c33b408d80360764025800505de32c2045d0bf0036012c2878a91144e188c04582b301de023495740ef8036289c54880cf0272033601f8a6f12d645640e3408b83922742025c01b011603340ec804b196e2c1411581b90b820b644fc80dd800a005a025d04f0095021e00d808714f9012e04580cd03b6012a056c2a105d2190c394872f02160b0416f81d505b9012e056804b03b2006c30e8210809702b411590bf01ba012a056c1d90c3a18fc05689c113da3fca056c1d90c7e1874056832705464152056c01b0c6e076407780ad144e16940ed82f11e6a0622056d0bf0097001c00d868b0c6e4ac425680ad009503be0ec861d065603bc115808f0b820ba46ab843f256103be0ed867681bb006c9c040cd819a034e32b8136819b006c0e48125019a2c144fc808b01a620a454340d38036002c58280cf025e03bc0dc8abd22b22bf2066c01b160a27e40458d4d255e20a41958a87038206e2052c2ff03ca0bdc0f082cf0a8e0484027807310b1022e30a808b1e8a1074045801b014a19e40e481d8814b005c00d80a18a66139c32380a48117006c29984e70c8e022c050841d014b3f14401828904621c6c1129270814308ac00d850f0a66139c323808b1f8a1ffc79b854b054244c42c4801b0a96143c151853309be128c26e808d8c1219da045c01b011a15f40c781d90cf208ac045408d811602342bf8140811b006c064818f0f06082a045c41d003614cc27384df22b2055429e404d8036076485f8678804b1fbc66b87028037006c0a18025011601340ec408b804a022c00d8143014a02842a5408b804a006c0a1824f0116023451e8a27013e0ecc519408d8036070c04580a5004a050c12780a113d627444f082a501190286093863b0036022c329824f0d0e4374319844f035a0bac05040a5814a033400d808b028600941278a7d144e29bc0e18621019e02840dd851307d6031c057869721d6071c3b7815503321e1c543844f024616540a540cd8036070c05291350e8a1e543a387b70ee21c6c329816b091e050c012808b127a033c05081bb0a260fac06693e71465033611b80250036050c12785c3018a071414083e715ba07c408440a58036050c012824f0b120acc26f808b0386143c322808d838a02341d9409f8b2a166409281db011d009600d813f004a033c123402b85d204c2012c0250056006c019808b0016034c127868726d6060c0be810d0292027c8c3865311bd027e9f484b68057006c0938152804b028409f801b013e06a40d6818d067205ec8f380dd271a002c06980cf015600940158419134a04740bc85068057194c1cb83c7059a10ea012c01b0016034c06780ab014204fc04f81a9035a063419c817b23ce05bc06e938d0a2603ec0d0808b049e10fc2128421173a064c0158175078e34f420f861b004a1a940118643014a0ba415e8663090e1f8c0ac815110be1edc192934503f9029633780c50dea02942438576804b081401280cd1b16045c374875f18b2369468181911bc500ae00480a1027e006c04f81a9035a063419c817b23ce064c01580fb084210945ce816f0116002c0a1824f0d4a008c0c082e9057a03dc0ff81508327006c07d8421084a2e74050813f013e06a40d6818d067205ec8f3816f0116002c1278173082205e431480090d4a008c3b282e9030319bc31a81b910de250a04fc01b0016027c0eb416f8352006c0d680a1031a04fc19c816f02f7049c8fa848482df006c045804d000600220a8c1b9084e21bc20440dd80360374050413f8036070a098c64303f22b42050c01b01a6002c0a4409f803604d2046c58d07d606ea00dc01b001100966f08da30322340200dc005003600948d78608804b006c0458687040202f42d68025001e0a5409882d50142183a012c0bd03b601dc63293228037022c00d93eb0ced006e045815108ce006c04586871702027c10d8fee803704fc045800308ce022c2578653011a16d41f7816f004a067400d416f8116083420485770be206741f9413f811604fc0a8d3550d4904fe2c88653011604fc001813d214209641e8861b087e1f2c8e38670827f022c30e90a1027b2f7433741098b9218c207ed2c9037103e622088c081ef13cc12a82511915035606783d2814b33b465f82db19f102362ef80f7092502266328278805b00b42c040879a3e2b92030d379152100360038033001a41dc129400d9c5e05ec6f980e516d5001e035800106720184003805d0012021c5c7920f02ea05cc0cb80891a423a9c6548dc11aca394c06a800c811306c4043816f01162aea043c06b0012000402e800700c2021c0c080e5011209447298dd3032a33a2044c08700c201ac004800706720c1c0448df31d4e3594624813f01fa084a044c061011640340d88aba810f01840d681b1201a022c1cd80cb15761aea003c1b100d60ce49bf806b000e05cc8de839b00c2) (ReplayFast.packedGroup 6 0x3ec09f80bd00820ce4769404183560e7c76b800f00ba0de40448ef9042e06b40738ee101da3bc47538147008232a406d882a808305e402040bd806601dc6328379000a0c12028c0770d123c740b4816d017a42cc06f848f217e31941f5800501e2087c67081ef186200140048033000604bc17180510c7e229c00f851f115a06e206fcc6506f2055c2108423017213e40c18033232e104a05ecf1d00ee06ac076817327e101de00c807707de038400380bd1e3a43140ba800908d20f3c06f867306aa42cc2478559019a04241948086817b0384003807701f604fc0078c470012039405e85ad04da09a408a845081cb003c02e85cf00320fbc06f8ef5079a12ec07a8ea7000a19bc09782b906e5038600c807707de12cc24780fb217e431400480050cde04bc09e85b30bbe192421340df9302168c1948a7680ef006403b8f1d01c2037c25940e1a18a06a40d6800f241e05d402e80091a2a11a41e78ca504ee095473881b904423bb428f843081bf006425b8425174203945e3407781f604fc775402980ca02f40e0802924e601560858074805302f406f802900aa01dc0c1810502fd01de2d680bd035a003c0278beb06ce0f5202ac1a901c100a606f8029017a019403b81eb001e0154070c1190305037e1008065038202f406f800f030605fc0ed811b024601545ae81ea81bf16b405e806517d6090c7b58076805b18ec09383b7090605b4016816901bd006e00d80e08163006c0584151803607720a6c01b0379025e00d80968023006c0084081803602020a5c01b0c2d050e00d868e827f006c55d4139803630f209bc01b08c504c600d896c825f006c3344121803625da08bc01b0c15043600d89ca8217006c19a4109803629ea083c01b155903ee00d84ac81ef006c51840f380361442077c01b09f503a600d84d881c7006c26740cd803612e2051c01b0951028600d8488813f006c22c4099803627a2049c01b1429023600d89dc8117006c4a940878036261203ec01b1321018600d89ae80bf006c564405980362832026d2b113a5012e00d804b009a42fc256800d800e00341cd8252809b006c0268a7b130a4aec2ca81db1591013600d8335018a01342568d0d0efe032c8aa807d0629013600d80c500323c740af877f1a16013410f8976809b03142e1881b25760c9c187876d0abe12fc1f2404b8036006459f804b009a016402f90bf095a25e400380c500c24c64003898907360032030c77f1a41017e00d80191fee201437b88010f2a2cfc4b48967066a3c74062815f0efe066c68584bd16923424226897280b3006c00c8b3f03820cd40e0821f003616b42568a6d05aa228c051834a809b006c00c808f2266200c40287710dee070405e8a25066a288c78e92dd218a03140af877f07d6067c0cd8d0b18f20f5c09481a1034a12f40498b5b048a1044684404b80321894243804b22661ffc3f7809f0d21012e31284870c8e2714150916b223a158c805837b0ace11c42ad840b0e5e058c0b0815f0096013426381a10f7501367fb88030e36013407180d704f901367fb88030e360a84323804d00b209f414081f3051d016615081870322131416f8b4f07220b9c7fc404d8ad21c84392876b07ea017c1c886bf098a07dc170404b8b523d1c3238ba5210e01a462e81f303f20fb41f8837522b60a3a00cc01b0096013402c80610016021c311808b03b200641158007002e2aec046899d011e2524410882512f618fc8a485c105420ba406283af100224a46ab85510e5e1e5429283db06ee2f8a046c01b009a012c03080191576005c043805909a6023450186d313c10236043832b0011006600d8019152201642508a271fee1ffc02580870c46165496680610016013432584d314de0ebc2df8f0b045e05044b5824d00b9022e00d801900c2022c5138a910446033c066408b80360184074862d009a001c019814d06060c040678171275e12b469440878036006428784e70a66018402c804b09423fdc401880110be1edc397808703b208ac9538017083a14f42a5913d01a20a841748513262611ca043c01b0a66006428784e700b212847fb88010e5e001c03081c90a9600cc15082e308e607e40da853c80c3006c00c80611522143c02c804b000a2744043801b0032018400289d11522143c4b58f250fda289c7838ff0810f088c0ec84a104790186030808704561072043c01b0142018600d8061009601ac0009003133a08c462284d300b2163c2b68ac480c3006c025862300d6000402c804d0942226c55088032006001403081d9168212b404c40618b66012c95e88911291016600d804d003229f451e805915ca3fc4401871b00d600048018987228a2ac202cc01b009a2b9400c8a7d0b8228f4323804b0b121654311812f130e005c9ca89ea8033006c0268059060e006404381d90b122b9441481c913d5006600d804b003214cc2ca83b31589006600c804b0c46016411d81d903922ce441482231291006602c823b03b2088c02c823b03b207242a5862d00961074327801880b3139c03080590096165400d83070116023400281350dd50236183808b03b218fc026804b09a627ac9ae86811005022e00d81c904461b62030c04b0b2a0c9c443805980362942026c061060e1a2402584e1009a193c5c0844d081e18b414f8107134a437433883550a26))) (q (q (ReplayFast.packedGroup 6 0x6c00e801f0032428401392bf010d009e0128021000a006c00e801f0032428404c401d8c46189402c401b803a0a2400d806b0002017200ec015000a009401480210116189403380192142021a00dc00500520084097801b024203dc0468027038e00743fa8bd0803b1c6c996401b802a009400d848701a5006e0028029004204bc00a802d0c4a006c086827b06e20072016c0210b22001409b8029025e3f4a013c371002900960148021001200940358047217e01f2012c02900420054085870d025d00762c88021038e00ec00e40218042010400a84af0c5a113420d839b01f61f42010c021217e042a010c021002a0014316844d08364ac420b8123023a0d9401c802d0082009c24d806b0d4a1a7444d87ff004a1ad2010c043068a0a0c01080748087005421b8f1c805b00b485f802d004e010c115842a8087009c020869d10061c6c028402d8086010424d8015008a00b459e85131b2100b6022802d002a193c020869d0ffe3cdc25780270ac2157c2c7859300c2018c02986090c5606e2031c359092501862c9858f0ac20054327863b00a610ac05283fa80a73c748e48994808b00b4020869d0ffe3cdc01383eb07de124c78e90c502be109c41d8514805b010434e88030e3612bc01385710bbe4514204802d0c11010e02080150086014c00482ff0d3a200c01087ff1e6e2004397885f05c6126c2d990bf1e3a008c0af864700620fbc0228d811e9615ac13b8550806300c42ef402180821b3402e80010041014e00a82ff0082126c01385b308560224035804780020822021c041002a0bfc25780270086182424940438082005417f84af004e010c30485e2808701041f7869d10061e6c3b8871b002a0bfc24d84af004e16cc3238069018a09d42af828107ce0c8430481f103f20db428981bf0aa900c62e991e3084d009e01b80270062010c2ef4045800a15dc00a844d0c5a4ac411183f3082e199c2044043804e00dc020869d0ffe3cdc002804300624e4401484268087135484d80290045010600f8018806f01ac003868b002a11345c0813913fe01b2018c3af003e00641f78358804f00542c880272072019c00c4027894244cc3ff87ef003e00641de84870c2600c40af8639000e1eea00fc06700290076002809280370a240454015803e06cc0148041002a00040d880bb0106021200ac0150052009a00ac01b003e00743ff87ef0ea64e7400a863f10021e54401879b0e361c442d98591008206c42578f2504be0a243dc8a9f11ce4ccc2eb820f0182149c3638e050f660114700922f075616141cd8d74804f0104013810b2781009e00f801b003a1ffc3f78753273a005440087950e5e1ca4401879b0b2201042578307011e009c146828b008600dc407880b065a1d3402386c5106e02441b940478a2641845e9403785160a3431f884b169e0ba41508527008e04ac460815d006e0b0a021c59103620a9c380885b037201bc02985131661009e00f801b003a1ffc3f78753273a005431f859111ae144c8e88d7c802b006c00e87ff1e6e200c3cd87710e3616cc00f85910cfa01040d88043004e191c014883d107210c446b85d70a260e4c03090bf131a128422a90610372018c038846b081610342fc8239046a260400a8c5d0eb60dd2030c10b12e6381487c8fa8804f023c11580650a6a28b200ec01b27e62a84219848f094242cc55b401b800a01040d8801b004e041c328801d017e00ca013c06100ee08ac045809711ce1f2438a8026812f144c28f906100b1011602082890c8616dc00f85910cfa06c4257879b008a239a030c04100ee42fc00e822b003e0274000801f0b2201040d884af0b6e018411882891e4a0cac05f825d0a42380c3fa87f31cf200dc0e7871b0f361e5432c93330d8e175a030c08f00fa0ba42dd8061012e1dbc04d87350fce4f9c964831c81372d3c09484490caa10ec3618086812f1e5496490b7037101de0a6801b803e02742c88041060e04c400d809b0402020200dc01b0201009e8a28098803f0104100801f004e028402081b1014601dc00e800127ee025a03bc593003e03a41d980cc804f47cc020401f8052007c01384810b6616ac11980770aea05947a5850880ef009c2d5801f090216cc859848f0c921b8a013c02704020102013c0770476009c0474077800a010400f80ad271220043ca872f10061dc431f8577041a13541748ad127ce4c9c0f8851323e6052c94a8077028502b624784a1216615c203cc01123c64f9c26a40778d861a62029c86d0c7606c42d2806f0a261b141f58053275e01e48ee83b480df169431d845309e202d49d781e30406060a013c0050082007c03b84330c7e16cc8f98089015a15dc119816500de009a056c0411006217c00f85b30c92354485b83f28113111c324857080ef123c25090b327a615c49c28446803f42fc11581fb0866200c38d801f085601468a28492803f08ac0fd8041003a000418384a108662004401879b0e3618fc257800500a212343cc87970e9a1de403b9145003d01de3ca808f087a0cc496486210159007e2c98289153e239c00f80d7266d014600284a108661ffc7f288010f2a18fc0d887bb02be4e5c23b85f30abe09cc028808f01fa10f2028c43310021e54401879b0e361c4431f85b3036212bc12f828911ce007c70393330a521b1a020c07700a2) (ReplayFast.packedGroup 5 0x177c20485bf075e093412b879c804b0c1c00480290102000a010c0fb0969007e0008017802e002c00f8021035a07a402a40218002002c00b810b0689007e000816703ea0e7c1d180a6803707a4019401180b6007485f801b00210076000864f0c5a06d483d844d1f661aac15d401ba17e000400e86570032001424d800b0036007c2fa84d523c6279410a8807024a1b2c09685ee803f001412582b3003e1d14400910d0061007e000801f0ffe3cdc8f181130f0e0fcc89e851305a1007e000872f0e520a8400286470032126c12582b3028a1b2c2d7818f003e0b740f880eb02b21a841f4401f8002006400281450b5e063c24d86cb221a191c39487870542195c33f82e705ca007c1fc862703a22c7489e8f33058a0e3c07f852f2416044200fc3250bbd007600d90bf00020064002849b0566005440087ff0e5e1e5479b91e30902135431f807905d20a8416e851303e204cc10c401b803a087c000800b0036100406880d90291007610f85ab000a023c11d90bf0811006e04782a10032001424d86cb0ffe3cdc85f8f1d0812057c7e54015800a45246dd85a2800b000400280c90c6e4ac41b5844f242606bc0b8930e800b00a4002400f8282075c0a740058002028c002800f022e03bc30f80f30c86165c00a8127224a43740bd82cf176e10fc0e58f8106aa04cc27480e310be145c9a1401581de0004079863b024e005c07490dd0c86187c17180150e8a03d40be815f107500563ca9004801f0724002c005001e0b8c83d400f800a003c00080f3013e0a8428980d921fe038a007c2d1000b03cc04f82a1022e028c2cb84d301de0ba43218005025e08c400781f105ba1cc40668841217e0282007c001013e03cc07782e90542211c07180d10c86028c8808513227a217c3f18926800b000407980ef0c86027c17482a1014601ec39587270a26145c39680e3026607c416e40018036008401b80e9001e02840b2801b004200dc07480150c5a00040028223089a106c04f810f0145003e00d8021002a003c11180a2801f006c01090bf01d203cc0668f1d02be20ec3a3871b26cd000600f8001002a1c3403a801f001e000400a801b0042045c00e8b8306060c040398861025e0f8200fc01b0042045c00e85a5002a2e0c074862b003e1c4c0f085490bba028c097925b013e07343e3401f8036008400e8015003e0bfc0128151025e3a02012c01b0042076c08b401f867e042c00ec01b0042045c010801b002a01ac000801d02a2017200ec62b03c247fc1b484ff048202cc05b826b009e115c017812306c5006e0108025000a006c00e801f0032009c850805e804f00a40108025000a)) (q (ReplayFast.packedGroup 4 0x1d0c289843f029e050486e813c802b144c29f400f8002005c000800b00120054183800f025d00560098015001b030c00640158012004c002812f011a092c02540138012006424d801909320014009808706520cac08480dd0131004e000800700160d14115810a800f000400580050032001c009848f027e126424d810908fe05d4004847d06522fac04340138002004c12581ad0352002c02e80150012033c0a4801d015606340ba81730b4e15143fd401d8002002c02e80130012094400a81a9019e052478e80ab01f609e41138e52802b000406885af0afa002c0088005000e01740098599049606b40d48015018a09dc00e8def0346200c0e38a770f6e4df42dc81af0ce500760038229021100560d680cb0026348407d801518f605d424140158002002c02e82550011004e00381ad0022032c0148013018a042c6874013810e35cc4b34011889a007400c8021000218b400581a9035a06dc0c28095020500160008005019e00fc00880fb1f65001600f80110162001400c80150aea111c31f914910021ffc394872f1e6e00942b8801300ae1c8a012c001000a1704005857500ba111c310822b00120cec2f1842b04a2355c1508b4f050a0a1c07c82c2802b004407d801f01620094000800b000a19fc02e8009002a319c4018029001a) (q (ReplayFast.packedGroup 3 0x124001c005000e004c0078003001208ec30e914910021ffc3ca8cd7011e0004005803302820b8c00a814e8013000400180070022002c002803300120b8c193832902020bf417d80cf026a05c404780a70156144c0688d691355000e007800d0022005c53b800500320024001802912e6166481c81d31505000e0148002802f000400980070022001403f800902020cac025400d802600340038033000200140038013001e033c30e800b05c6005c2df892312522004289872f0f2a029c0a780a90e8602bc063814101a210fc00d81c709ae0024011802b0099005e00080050026003c30e800b0012452440087950a7e) (ReplayFast.packedGroup 1 0x2000c01e8003000206c4002800702b604ea003c0030002002c002822d023e062c0d884d1006a000405c80d4800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29859 : (runProg 6 (evenMask 217) (s29859,get4 s29859 0) p29859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  intro h15 h23 h31 h64 h78 h87 h91 h94 h96 h102 h103 h106 h107 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s29859 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),Z5401,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z2071 102),(R Z6434 u110 110),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2928 57),Z7423,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4348 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R u23 Z1155 23) u31 31),Z5562,(R (R u23 Z1155 23) u31 31),(R (R u23 Z1155 23) u31 31)⟩,⟨(R Z2345 u110 110),Z6750,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4678,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1438 96),Z5840,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2645,(R Z6993 u94 94),Z2645,Z2645⟩,Z3486⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z5145 u103 103),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1818,(R Z6134 u31 31),Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z7199,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z5417,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u107 Z2220 107),Z6506,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z2950 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4396,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),Z5579,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u15 Z2417 15),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7726 u64 64) u128 128),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u78 Z478 78),Z4705,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1498 u94 94),Z5860,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2678,(R (R Z7035 u64 64) u128 128),Z2678,Z2678⟩,Z3547⟩,⟨⟨Z758,Z5179,Z758,Z758⟩,⟨(R u68 Z1859 68),(R Z6218 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2783 117),(R (R Z7248 u31 31) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4182,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5484 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2259,Z6630,Z2259,Z2259⟩,⟨(R u57 Z3001 57),(R (R Z7521 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z4542 u103 103),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1311,(R Z5735 u103 103),Z1311,Z1311⟩,⟨Z2472,Z6914,Z2472,Z2472⟩,⟨Z3327,(R Z7780 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z561 4),(R Z5073 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5974,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2703,(R (R Z7094 u64 64) u128 128),Z2703,Z2703⟩,Z3589⟩,⟨⟨(R u65 Z845 65),(R Z5320 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1954 102),Z6298,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R (R Z7291 u64 64) u128 128),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4291,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R Z5503 u91 91),Z1101,Z1101⟩,⟨(R u106 Z2282 106),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3075 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4648,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1367 u31 31),Z5820,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2560,Z6947,Z2560,Z2560⟩,⟨Z3380,(R (R Z7831 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z612 15),(R Z5099 u91 91),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u102 Z1744 102),Z6058,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2725 53),(R Z7168 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3641⟩,⟨⟨Z903,(R Z5366 u103 103),Z903,Z903⟩,⟨Z1995,Z6358,Z1995,Z1995⟩,⟨Z2904,(R Z7354 u94 94),Z2904,Z2904⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3954,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),Z5405,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2081 u103 103),Z6450,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2932 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4355 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u23 Z1186 23),Z5567,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R Z6792 u64 64) u128 128),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4684,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1455,Z5844,Z1455,Z1455⟩,⟨Z2660,(R Z7004 u31 31),Z2660,Z2660⟩,Z3493⟩,⟨⟨(R u15 Z709 15),Z5166,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1828 4),Z6162,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R Z7205 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4165,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R Z5425 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u107 Z2224 107),(R (R Z6532 u64 64) u128 128),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2973 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4404,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1270 121),Z5583,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2433 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z7732 u64 64) u128 128),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z493,Z4712,Z493,Z493⟩,⟨Z1509,Z5864,Z1509,Z1509⟩,⟨Z2684,Z7047,Z2684,Z2684⟩,Z3566⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5183,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1864 68),(R (R Z6232 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7262 u31 31),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4256 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u87 87),(R Z5488 u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6646,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R u57 Z3014 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4548 u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1322,(R Z5742 u103 103),Z1322,Z1322⟩,⟨(R Z2479 u64 64),Z6921,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3339,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z574 68),Z5081,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2707,(R Z7118 u94 94),Z2707,Z2707⟩,Z3595⟩,⟨⟨Z859,(R Z5325 u91 91),Z859,Z859⟩,⟨(R u102 Z1966 102),(R Z6310 u94 94),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2843 117),(R Z7298 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4298,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1123 u94 94),(R Z5507 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2299,(R (R Z6706 u64 64) u128 128),Z2299,Z2299⟩,⟨Z3087,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z366 68),Z4656,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1398,Z5824,Z1398,Z1398⟩,⟨Z2585,(R (R Z6958 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3417,(R (R (R Z7839 u64 64) u110 110) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z632 78),Z5107,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u106 Z1752 106),Z6090,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2732 53),Z7173,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3647⟩,⟨⟨Z913,(R Z5372 u103 103),Z913,Z913⟩,⟨Z2003,Z6378,Z2003,Z2003⟩,⟨(R Z2909 u128 128),(R (R (R Z7369 u31 31) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4128,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z5409,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2177 106),Z6486,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2938 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4362 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1219 96),Z5571,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2403,(R (R Z6805 u64 64) u128 128),Z2403,Z2403⟩,⟨(R Z3179 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4692,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1472,Z5849,Z1472,Z1472⟩,⟨Z2665,(R (R Z7015 u64 64) u128 128),Z2665,Z2665⟩,Z3531⟩,⟨⟨(R u15 Z716 15),Z5171,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1836 4),Z6178,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),Z7221,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3739⟩⟩,⟨⟨⟨Z35,Z4169,Z35,Z35⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z5430 u91 91),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u107 Z2234 107),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z2977 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z257,Z4414,Z257,Z257⟩,⟨(R Z1282 u91 91),(R Z5725 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2455,Z6895,Z2455,Z2455⟩,⟨Z3257,(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4716,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5869,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2693,Z7070,Z2693,Z2693⟩,Z3577⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5187,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u53 Z1888 53),(R Z6254 u94 94),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),Z7276,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4272 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R Z5493 u91 91),Z1087,Z1087⟩,⟨(R u107 Z2273 107),(R Z6658 u110 110),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u121 Z3036 121),(R (R (R Z7563 u64 64) u110 110) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4628,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1336 u94 94),(R Z5747 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6933,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3353,(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z583 68),Z5086,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),Z6022,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2714,(R (R Z7133 u94 94) u110 110),Z2714,Z2714⟩,Z3602⟩,⟨⟨Z882,Z5333,Z882,Z882⟩,⟨(R u102 Z1973 102),Z6330,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2880 u64 64),(R (R Z7306 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4304,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1128 u94 94),(R Z5536 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2313,Z6713,Z2313,Z2313⟩,⟨(R Z3099 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4663,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1410,Z5832,Z1410,Z1410⟩,⟨Z2608,(R (R Z6970 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3424,(R (R Z7847 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z651 u79 79),Z5111,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1777,Z6102,Z1777,Z1777⟩,⟨(R u117 Z2738 117),Z7186,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3684⟩,⟨⟨Z917,Z5393,Z917,Z917⟩,⟨Z2039,(R (R Z6400 u64 64) u128 128),Z2039,Z2039⟩,⟨(R u57 Z2916 57),Z7395,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z5413,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R Z6492 u64 64) u128 128),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u121 (R Z2945 u105 105) 121),(R Z7456 u31 31),(R u121 (R Z2945 u105 105) 121),(R u121 (R Z2945 u105 105) 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4380 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1226 96),Z5575,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u15 Z2410 15),(R (R Z6828 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3183,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z467 78),Z4700,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1487,Z5853,Z1487,Z1487⟩,⟨Z2670,(R (R Z7030 u64 64) u128 128),Z2670,Z2670⟩,Z3539⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z5175,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u68 Z1851 68),(R Z6194 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R Z7238 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3747⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4177,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R (R Z5461 u91 91) u103 103),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u107 (R Z2238 u105 105) 107),(R (R (R Z6597 u31 31) u64 64) u128 128),(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,⟨(R u121 Z2981 121),Z7509,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4528 u103 103),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1301,(R Z5730 u103 103),Z1301,Z1301⟩,⟨Z2463,Z6906,Z2463,Z2463⟩,⟨(R Z3261 u128 128),(R (R (R Z7762 u64 64) u94 94) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4724,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1638 96),Z5954,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2698,Z7080,Z2698,Z2698⟩,Z3582⟩,⟨⟨(R u1 Z817 1),Z5191,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6286,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2817 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4284,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1093,(R Z5497 u91 91),Z1093,Z1093⟩,⟨(R u107 Z2278 107),Z6682,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3061,Z7576,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z345 4),Z4640,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1340 u94 94),(R Z5752 u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6942 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R (R Z7817 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z590 68),(R Z5094 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1736 u42 42),Z6034,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2718,(R (R Z7157 u64 64) u128 128),Z2718,Z2718⟩,Z3632⟩,⟨⟨Z895,Z5337,Z895,Z895⟩,⟨Z1981,(R (R Z6346 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2892,(R Z7343 u94 94),Z2892,Z2892⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4316 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R u23 Z1150 23) u31 31),(R Z5540 u103 103),(R (R u23 Z1150 23) u31 31),(R (R u23 Z1150 23) u31 31)⟩,⟨Z2321,(R Z6722 u31 31),Z2321,Z2321⟩,⟨(R Z3104 u128 128),(R Z7633 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z387,Z4670,Z387,Z387⟩,⟨(R Z1420 u32 32),Z5836,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2623,(R Z6988 u110 110),Z2623,Z2623⟩,⟨Z3469,(R (R Z7852 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z689 78),(R Z5140 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u107 Z1793 107),Z6118,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u117 Z2742 117),(R Z7193 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3692⟩,⟨⟨(R u23 Z935 23),Z5397,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R Z2056 u38 38),(R Z6416 u31 31),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z2921 57),Z7408,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u87 87) u91 91),Z5402,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u102 Z2072 102),Z6442,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2929 57),(R Z7424 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4352 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,Z5563,Z1182,Z1182⟩,⟨(R (R Z2346 u105 105) u110 110),Z6751,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4680,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1439 96),Z5841,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2646,(R Z6994 u94 94),Z2646,Z2646⟩,Z3488⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z5146 u103 103),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u4 Z1822 4),Z6142,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z7200,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4162,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R (R Z5420 u91 91) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u107 Z2221 107),(R Z6518 u110 110),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z2951 57),Z7468,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4398,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),Z5580,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u15 Z2421 15),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3211,(R Z7728 u110 110),Z3211,Z3211⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4709,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1499,Z5861,Z1499,Z1499⟩,⟨Z2680,(R (R Z7036 u64 64) u128 128),Z2680,Z2680⟩,Z3550⟩,⟨⟨(R u15 Z765 15),Z5180,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1860 68),Z6222,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z7249 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3760⟩⟩,⟨⟨⟨Z88,Z4186,Z88,Z88⟩,⟨(R u117 Z1059 117),(R Z5485 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2264 u42 42) u43 43),Z6634,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨(R u57 Z3003 57),(R (R Z7522 u31 31) u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4543 u103 103),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1312,(R Z5736 u103 103),Z1312,Z1312⟩,⟨(R Z2475 u64 64),Z6915,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3331,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z563 4),Z5074,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5978,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2704,Z7105,Z2704,Z2704⟩,Z3591⟩,⟨⟨(R u65 Z849 65),(R Z5321 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1957 102),Z6301,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R (R Z7292 u64 64) u128 128),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4292,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R Z5504 u91 91),Z1103,Z1103⟩,⟨Z2285,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2285,Z2285⟩,⟨Z3076,(R (R Z7588 u31 31) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z353 4),Z4650,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1394,Z5821,Z1394,Z1394⟩,⟨Z2576,(R Z6949 u94 94),Z2576,Z2576⟩,⟨Z3412,(R (R Z7832 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z614 15),(R Z5100 u91 91),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u106 Z1746 106),Z6074,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2726 53),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3642⟩,⟨⟨Z905,(R Z5369 u103 103),Z905,Z905⟩,⟨Z1998,(R Z6362 u94 94),Z1998,Z1998⟩,⟨(R Z2906 u128 128),(R Z7355 u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4125,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5406,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2100 57),(R Z6458 u31 31),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),(R Z7434 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z175,(R Z4356 u91 91),Z175,Z175⟩,⟨(R u23 Z1189 23),Z5568,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R (R Z2372 u14 14) u38 38),Z6795,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7681 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4686,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u31 31),Z5845,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2661,(R (R Z7005 u31 31) u110 110),Z2661,Z2661⟩,Z3495⟩,⟨⟨(R u15 Z710 15),Z5168,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1831 4),(R (R Z6166 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z7212,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R Z5427 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u107 Z2225 107),(R Z6542 u94 94),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2974 121),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4406,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u121 Z1271 121),Z5584,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2439 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7735 u31 31) u94 94),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z499 15),Z4713,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1518,Z5865,Z1518,Z1518⟩,⟨Z2689,Z7051,Z2689,Z2689⟩,Z3568⟩,⟨⟨(R u78 Z797 78),Z5184,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1865,Z6234,Z1865,Z1865⟩,⟨(R u117 Z2788 117),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4258,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z5490 u91 91),Z1076,Z1076⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z6650 u64 64) u128 128),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R u121 Z3026 121),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4552 u103 103),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1328,(R Z5743 u103 103),Z1328,Z1328⟩,⟨Z2485,(R Z6923 u31 31),Z2485,Z2485⟩,⟨Z3341,(R (R Z7787 u31 31) u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z577 68),Z5082,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u1 Z1668 1),Z6006,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2709,(R Z7124 u110 110),Z2709,Z2709⟩,Z3596⟩,⟨⟨Z864,(R Z5326 u91 91),Z864,Z864⟩,⟨(R u102 Z1969 102),Z6318,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z7303 u110 110),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4301,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1124 u94 94),(R Z5508 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2300,(R (R Z6708 u64 64) u128 128),Z2300,Z2300⟩,⟨Z3092,Z7616,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z367 68),Z4660,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1403,Z5826,Z1403,Z1403⟩,⟨Z2599,(R Z6962 u31 31),Z2599,Z2599⟩,⟨Z3418,(R (R Z7841 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z633 78),Z5108,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6094,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u53 Z2735 53),Z7177,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3651⟩,⟨⟨Z914,Z5390,Z914,Z914⟩,⟨Z2030,(R Z6386 u110 110),Z2030,Z2030⟩,⟨(R Z2910 u128 128),(R (R Z7387 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4130 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),Z5410,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2178 106),(R (R Z6489 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2939 121),(R (R Z7444 u31 31) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4363 u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1221,Z5572,Z1221,Z1221⟩,⟨Z2404,(R (R Z6817 u64 64) u128 128),Z2404,Z2404⟩,⟨(R Z3180 u64 64),(R Z7689 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4694,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1473 u31 31),Z5850,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2666,(R (R Z7021 u64 64) u128 128),Z2666,Z2666⟩,Z3534⟩,⟨⟨(R u15 Z718 15),Z5172,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1837 4),Z6182,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),Z7224,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4172,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5457 u91 91) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u107 Z2235 107),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7491 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z4416,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1288,(R Z5726 u103 103),Z1288,Z1288⟩,⟨Z2456,(R Z6897 u110 110),Z2456,Z2456⟩,⟨(R Z3258 u128 128),(R (R (R Z7747 u64 64) u94 94) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z546,Z4721,Z546,Z546⟩,⟨(R u96 Z1583 96),Z5870,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2694,Z7071,Z2694,Z2694⟩,Z3578⟩,⟨⟨(R u96 Z804 96),Z5188,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1891 53),Z6266,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4281,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z5494 u91 91),Z1088,Z1088⟩,⟨(R u107 Z2274 107),Z6666,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R (R Z7565 u64 64) u128 128),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4629,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1337 u94 94),(R Z5748 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6934,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,(R (R (R Z7795 u31 31) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z586 68),Z5087,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1706 u105 105),(R (R Z6026 u64 64) u128 128),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2715,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2715,Z2715⟩,Z3603⟩,⟨⟨Z885,Z5334,Z885,Z885⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6334 u110 110),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R Z2881 u64 64),(R (R Z7319 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4306,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1130 23),(R Z5537 u103 103),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2316,Z6717,Z2316,Z2316⟩,⟨(R Z3100 u128 128),(R (R (R Z7629 u64 64) u110 110) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4664,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1415 u32 32),Z5833,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2609,(R Z6972 u94 94),Z2609,Z2609⟩,⟨Z3425,(R (R Z7848 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z679 78),Z5112,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1787 u43 43),Z6106,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2739 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3686⟩,⟨⟨(R u23 Z922 23),Z5394,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R Z2052 u38 38),Z6402,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2917 57),(R (R Z7396 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4146 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z5414,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),(R Z6493 u94 94),(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨Z2946,(R (R Z7457 u31 31) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z212 65),Z4392,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1228 96),Z5576,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u15 Z2411 15),(R Z6829 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7717 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u78 Z472 78),Z4701,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1495 u94 94),Z5855,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2671,(R Z7031 u110 110),Z2671,Z2671⟩,Z3540⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z5176,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u68 Z1853 68),Z6206,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2780 117),Z7243,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4178,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5462 u91 91) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u107 (R Z2239 u105 105) 107),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7511 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4532 u103 103),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1302,(R Z5731 u103 103),Z1302,Z1302⟩,⟨Z2465,(R Z6908 u31 31),Z2465,Z2465⟩,⟨Z3263,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u4 Z555 4),Z4727,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1640 96),Z5958,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2699,(R (R Z7081 u64 64) u128 128),Z2699,Z2699⟩,Z3583⟩,⟨⟨Z833,Z5192,Z833,Z833⟩,⟨(R u117 Z1914 117),(R (R Z6290 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),(R Z7287 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4286,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1094,(R Z5498 u91 91),Z1094,Z1094⟩,⟨(R u106 Z2279 106),(R (R Z6688 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3072,(R (R Z7577 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z346 4),Z4642,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1349,Z5817,Z1349,Z1349⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6943,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R (R Z7822 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z592 68),(R Z5095 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6042,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u53 Z2721 53),Z7161,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3633⟩,⟨⟨Z897,Z5338,Z897,Z897⟩,⟨Z1982,(R (R Z6348 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2895,Z7351,Z2895,Z2895⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4328 u91 91) u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R u23 Z1151 23) u31 31),(R Z5541 u103 103),(R (R u23 Z1151 23) u31 31),(R (R u23 Z1151 23) u31 31)⟩,⟨Z2336,(R (R Z6730 u64 64) u128 128),Z2336,Z2336⟩,⟨Z3105,Z7641,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z389 1),Z4672,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1431 96),Z5837,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2633,Z6990,Z2633,Z2633⟩,Z3470⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5141 u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u107 Z1799 107),Z6122,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2743 117),Z7195,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3696⟩,⟨⟨Z941,Z5398,Z941,Z941⟩,⟨(R u102 Z2067 102),Z6422,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2922 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z969 u87 87) u91 91),Z5403,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2073,(R (R Z6446 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u121 Z2930 121),(R Z7425 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4353 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u23 Z1183 23),Z5564,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R Z2347 u105 105),(R (R Z6763 u64 64) u128 128),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7666 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4682,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1444 u91 91),Z5842,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2649,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2649,Z2649⟩,Z3489⟩,⟨⟨(R u15 Z706 15),(R Z5147 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1825 4),Z6146,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4163,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R Z5423 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u107 Z2222 107),Z6526,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z2953 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z225,Z4400,Z225,Z225⟩,⟨(R u57 Z1248 57),Z5581,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2428 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R Z3232 u64 64),(R (R (R Z7729 u64 64) u110 110) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),Z4710,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1505,Z5862,Z1505,Z1505⟩,⟨Z2681,(R Z7043 u94 94),Z2681,Z2681⟩,Z3551⟩,⟨⟨(R u15 Z767 15),Z5181,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1862 68),Z6226,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7250 u94 94),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4188,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5486 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z6638 u110 110),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u57 Z3010 57),(R (R Z7527 u94 94) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),(R Z4544 u103 103),(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1313,(R Z5737 u103 103),Z1313,Z1313⟩,⟨(R Z2477 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3335,(R Z7782 u31 31),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z564 4),(R Z5077 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5982,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2705,(R (R Z7106 u64 64) u128 128),Z2705,Z2705⟩,Z3593⟩,⟨⟨(R u65 Z851 65),(R Z5323 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1962 102),Z6302,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2833 117),Z7294,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4293,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,(R Z5505 u91 91),Z1114,Z1114⟩,⟨Z2287,Z6702,Z2287,Z2287⟩,⟨(R Z3077 u64 64),(R (R (R Z7596 u64 64) u94 94) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4652,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1396,Z5822,Z1396,Z1396⟩,⟨Z2581,(R Z6955 u110 110),Z2581,Z2581⟩,⟨Z3413,(R (R Z7836 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z615 15),(R Z5101 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6078,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u53 Z2728 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3644⟩,⟨⟨Z908,(R Z5370 u103 103),Z908,Z908⟩,⟨Z2001,(R Z6366 u31 31),Z2001,Z2001⟩,⟨(R Z2907 u128 128),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4126,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z5407,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2102 57),Z6470,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2935 121),Z7439,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4358 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u23 Z1192 23),Z5569,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R (R (R Z2374 u14 14) u38 38) u42 42),Z6798,(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R (R Z2374 u14 14) u38 38) u42 42)⟩,⟨Z3158,(R (R (R Z7684 u64 64) u110 110) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z430 65),Z4688,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u31 31),Z5847,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2662,(R Z7006 u31 31),Z2662,Z2662⟩,Z3498⟩,⟨⟨(R u15 Z712 15),Z5169,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1833 4),(R (R Z6168 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R (R Z7214 u64 64) u128 128),Z2753,Z2753⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4167,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z5428 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u107 Z2232 107),(R Z6546 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7486,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z4408,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u121 Z1279 121),Z5585,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6891 u94 94),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3237 u31 31),(R (R Z7736 u31 31) u94 94),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u15 Z505 15),Z4714,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5866,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2690,(R (R Z7052 u64 64) u128 128),Z2690,Z2690⟩,Z3572⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5185,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1871,Z6238,Z1871,Z1871⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7271 u64 64) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4260,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1078,(R Z5491 u91 91),Z1078,Z1078⟩,⟨(R u107 (R u106 Z2271 106) 107),(R (R Z6652 u64 64) u128 128),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R u121 Z3027 121),(R (R Z7556 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4624,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1329,(R Z5744 u103 103),Z1329,Z1329⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6928 u110 110),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3351,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z580 68),Z5084,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1677 1),(R Z6014 u110 110),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2710,Z7126,Z2710,Z2710⟩,Z3599⟩,⟨⟨Z869,(R Z5329 u103 103),Z869,Z869⟩,⟨(R (R u102 Z1971 102) u110 110),Z6322,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2859,Z7304,Z2859,Z2859⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4302,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1126 u94 94),(R Z5534 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2302,(R (R Z6710 u64 64) u128 128),Z2302,Z2302⟩,⟨Z3093,(R (R Z7617 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z371 68),Z4661,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1404,Z5828,Z1404,Z1404⟩,⟨Z2602,(R Z6967 u110 110),Z2602,Z2602⟩,⟨Z3420,(R (R Z7842 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z634 78),Z5109,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1765,(R (R Z6098 u64 64) u128 128),Z1765,Z1765⟩,⟨(R u53 Z2736 53),(R Z7179 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3682⟩,⟨⟨Z915,Z5391,Z915,Z915⟩,⟨Z2035,Z6394,Z2035,Z2035⟩,⟨(R Z2911 u128 128),(R (R Z7391 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4132 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z5411,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2182 106),(R (R Z6490 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2941 121),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4364 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1222 96),Z5573,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u15 Z2405 15),Z6818,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3181 u64 64),(R (R Z7693 u94 94) u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4696,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1484,Z5851,Z1484,Z1484⟩,⟨Z2667,(R (R Z7026 u64 64) u128 128),Z2667,Z2667⟩,Z3536⟩,⟨⟨(R u15 Z720 15),Z5173,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1838 4),Z6186,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4174,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R (R Z5458 u91 91) u103 103),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u107 (R Z2236 u105 105) 107),(R Z6574 u31 31),(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,⟨(R u121 Z2979 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z4420,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1299,(R Z5728 u103 103),Z1299,Z1299⟩,⟨Z2458,(R (R Z6900 u64 64) u128 128),Z2458,Z2458⟩,⟨(R Z3259 u128 128),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4722,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5871,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2695,(R Z7073 u31 31),Z2695,Z2695⟩,Z3579⟩,⟨⟨Z811,Z5189,Z811,Z811⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6270,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2809 53),Z7281,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4282,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1090,(R Z5495 u91 91),Z1090,Z1090⟩,⟨(R u107 Z2275 107),(R (R Z6670 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),(R (R Z7566 u64 64) u128 128),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4632,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,(R Z5749 u103 103),Z1338,Z1338⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6935,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z587 68),(R Z5088 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1712,(R (R Z6028 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2716,(R (R (R Z7144 u31 31) u64 64) u128 128),Z2716,Z2716⟩,Z3613⟩,⟨⟨Z887,Z5335,Z887,Z887⟩,⟨(R (R u102 Z1975 102) u110 110),Z6342,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2882,(R (R Z7331 u64 64) u128 128),Z2882,Z2882⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4310,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1132 23),(R Z5538 u103 103),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2318,Z6719,Z2318,Z2318⟩,⟨(R Z3101 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),Z4666,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1417 u32 32),Z5834,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2611,(R (R Z6981 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3462,(R (R (R Z7850 u64 64) u110 110) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u78 Z680 78),Z5113,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1789 u43 43),Z6110,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2740 117),Z7190,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3690⟩,⟨⟨(R u23 Z924 23),Z5395,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R Z2053 u38 38),Z6406,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2918 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4148 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z5415,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6494 u94 94),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z2947 57),(R Z7458 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4393,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1231 u87 87),Z5577,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2415,(R (R Z6838 u64 64) u128 128),Z2415,Z2415⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7721,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4702,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1496 u94 94),Z5857,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2674,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2674,Z2674⟩,Z3542⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z5177,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u68 Z1854 68),Z6210,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2781 117),Z7246,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4179,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5481 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z6626 u64 64) u128 128),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z2999,(R Z7512 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z4533 u103 103),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1305,(R Z5732 u103 103),Z1305,Z1305⟩,⟨Z2467,Z6910,Z2467,Z2467⟩,⟨Z3317,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z557 4),Z4730,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1649 96),Z5962,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2700,Z7087,Z2700,Z2700⟩,Z3585⟩,⟨⟨(R u65 Z840 65),(R Z5313 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1917 117),(R (R Z6292 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4288,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1098,(R Z5499 u91 91),Z1098,Z1098⟩,⟨(R u106 Z2280 106),(R Z6690 u110 110),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3073 u64 64),(R Z7578 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4644,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1363 u31 31),Z5818,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6944,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z7827 u110 110),Z3376,Z3376⟩⟩,⟨⟨Z595,(R Z5096 u91 91),Z595,Z595⟩,⟨(R u106 Z1740 106),Z6050,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2722 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3635⟩,⟨⟨Z899,Z5339,Z899,Z899⟩,⟨Z1984,Z6350,Z1984,Z1984⟩,⟨Z2898,(R (R Z7352 u64 64) u128 128),Z2898,Z2898⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4340 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R u23 Z1153 23) u31 31),Z5559,(R (R u23 Z1153 23) u31 31),(R (R u23 Z1153 23) u31 31)⟩,⟨(R (R Z2342 u105 105) u110 110),Z6734,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7642 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4673,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1432 96),Z5838,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2634,(R (R Z6991 u64 64) u128 128),Z2634,Z2634⟩,Z3471⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z5142 u103 103),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u107 Z1805 107),Z6126,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2744 117),Z7197,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3725⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z5399,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u102 Z2068 102),Z6426,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2926 57),Z7421,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,Z5404,Z970,Z970⟩,⟨Z2076,(R (R Z6448 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u121 Z2931 121),(R Z7430 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4354 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u23 Z1185 23),Z5566,(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z2351,(R (R Z6778 u64 64) u128 128),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4683,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z5843,Z1447,Z1447⟩,⟨Z2659,(R Z7003 u31 31),Z2659,Z2659⟩,Z3491⟩,⟨⟨(R u15 Z707 15),Z5165,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1827 4),(R Z6154 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z7204,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4164,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z5424 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u107 Z2223 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z2955 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z228,Z4402,Z228,Z228⟩,⟨(R u121 Z1268 121),Z5582,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2430,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2430,Z2430⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7731 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4711,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1507,Z5863,Z1507,Z1507⟩,⟨Z2683,(R Z7044 u31 31),Z2683,Z2683⟩,Z3563⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5182,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1863 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4254 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5487 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2268 u42 42),Z6642,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3012 57),(R Z7528 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4546 u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1316,(R Z5741 u103 103),Z1316,Z1316⟩,⟨(R Z2478 u64 64),Z6917,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3337,(R (R Z7783 u31 31) u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z566 4),Z5080,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5986,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2706,(R (R Z7117 u64 64) u128 128),Z2706,Z2706⟩,Z3594⟩,⟨⟨(R u65 Z854 65),(R Z5324 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1963 102),Z6306,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2834 117),Z7296,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4296,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1115,(R Z5506 u91 91),Z1115,Z1115⟩,⟨Z2295,(R (R Z6705 u64 64) u128 128),Z2295,Z2295⟩,⟨Z3086,(R (R Z7601 u31 31) u110 110),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z365 68),Z4653,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1397,Z5823,Z1397,Z1397⟩,⟨Z2582,Z6956,Z2582,Z2582⟩,⟨Z3415,(R Z7837 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z631 78),(R Z5104 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u102 Z1750 102),(R Z6086 u110 110),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2729 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3645⟩,⟨⟨Z911,(R Z5371 u103 103),Z911,Z911⟩,⟨Z2002,Z6374,Z2002,Z2002⟩,⟨Z2908,(R Z7367 u31 31),Z2908,Z2908⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4127,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z5408,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2176 106),Z6474,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2936 121),Z7442,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4360 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1208 u32 32),Z5570,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2401,Z6803,Z2401,Z2401⟩,⟨Z3178,(R (R Z7686 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z440,Z4690,Z440,Z440⟩,⟨(R Z1471 u31 31),Z5848,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2663,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2663,Z2663⟩,Z3505⟩,⟨⟨(R u15 Z714 15),Z5170,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1834 4),Z6174,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z7217 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4168,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5429 u91 91),Z1023,Z1023⟩,⟨(R u107 Z2233 107),(R (R Z6554 u94 94) u110 110),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2976 121),(R (R Z7487 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4412,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u121 Z1280 121),Z5586,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,(R Z6892 u31 31),Z2454,Z2454⟩,⟨Z3256,(R (R Z7739 u31 31) u94 94),Z3256,Z3256⟩⟩,⟨⟨(R Z517 u43 43),Z4715,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5868,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2691,(R Z7058 u94 94),Z2691,Z2691⟩,Z3575⟩,⟨⟨(R u78 Z799 78),Z5186,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1885 53),Z6246,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,(R Z7274 u110 110),Z2806,Z2806⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4270 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,(R Z5492 u91 91),Z1081,Z1081⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6654,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R u121 (R u107 Z3028 107) 121),(R (R Z7560 u64 64) u128 128),(R u121 (R u107 Z3028 107) 121),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨Z334,Z4626,Z334,Z334⟩,⟨(R Z1335 u94 94),(R Z5745 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6931 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3352,(R (R Z7791 u31 31) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z581 68),Z5085,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z6018,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2713,(R (R Z7127 u64 64) u128 128),Z2713,Z2713⟩,Z3601⟩,⟨⟨Z875,Z5332,Z875,Z875⟩,⟨(R (R u102 Z1972 102) u110 110),Z6326,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2878,Z7305,Z2878,Z2878⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4303,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1127 u94 94),(R Z5535 u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2304,(R (R Z6712 u64 64) u128 128),Z2304,Z2304⟩,⟨Z3098,Z7621,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z372 68),Z4662,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1409,Z5830,Z1409,Z1409⟩,⟨Z2607,Z6968,Z2607,Z2607⟩,⟨Z3422,(R (R (R Z7845 u64 64) u110 110) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z635 78),Z5110,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1771,(R (R Z6100 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u117 Z2737 117),(R Z7184 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3683⟩,⟨⟨Z916,Z5392,Z916,Z916⟩,⟨Z2038,(R (R Z6398 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u57 Z2914 57),(R Z7392 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4134,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z5412,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R Z6491 u64 64) u128 128),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R u121 Z2943 121),(R Z7455 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4368 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1223 96),Z5574,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2409,Z6826,Z2409,Z2409⟩,⟨(R Z3182 u64 64),(R (R (R Z7696 u64 64) u94 94) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4697,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1485,Z5852,Z1485,Z1485⟩,⟨Z2668,(R Z7027 u110 110),Z2668,Z2668⟩,Z3538⟩,⟨⟨(R u15 Z723 15),Z5174,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1848 68),Z6190,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2760 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4176,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z5460 u91 91) u103 103),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u107 (R Z2237 u105 105) 107),(R Z6578 u31 31),(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7501,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4524 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1300,(R Z5729 u103 103),Z1300,Z1300⟩,⟨Z2461,Z6902,Z2461,Z2461⟩,⟨(R Z3260 u128 128),(R (R (R Z7758 u64 64) u94 94) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4723,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1637 96),Z5872,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2697,Z7076,Z2697,Z2697⟩,Z3581⟩,⟨⟨(R u1 Z814 1),Z5190,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6278 u110 110),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z7282 u64 64) u128 128),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4283,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1091,(R Z5496 u91 91),Z1091,Z1091⟩,⟨(R u107 Z2276 107),(R Z6674 u110 110),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,Z7567,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z341 4),Z4638,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1339 u94 94),(R Z5750 u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6937 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,(R (R Z7816 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5091 u91 91) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6030,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2717,(R (R Z7151 u64 64) u128 128),Z2717,Z2717⟩,Z3620⟩,⟨⟨Z888,Z5336,Z888,Z888⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z6345 u64 64) u128 128),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R Z2883 u64 64),(R (R Z7342 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4314 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1135 23),(R Z5539 u103 103),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2319,(R Z6721 u94 94),Z2319,Z2319⟩,⟨(R Z3103 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4668,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1419 u32 32),Z5835,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2613,(R Z6982 u94 94),Z2613,Z2613⟩,⟨Z3465,(R (R (R Z7851 u64 64) u110 110) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z683 78),Z5114,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1790 u43 43),Z6114,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2741 117),Z7191,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3691⟩,⟨⟨(R u23 Z928 23),Z5396,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z2055,(R Z6414 u31 31),Z2055,Z2055⟩,⟨(R u57 Z2920 57),Z7400,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z5416,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z6498 u31 31),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u57 Z2948 57),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4395,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,Z5578,Z1235,Z1235⟩,⟨(R u15 Z2416 15),(R Z6845 u94 94),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z7722 u64 64) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u106 Z476 106),Z4704,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1497 u94 94),Z5858,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2677,Z7034,Z2677,Z2677⟩,Z3543⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z5178,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u68 Z1857 68),Z6214,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7247 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4180,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5482 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2242,(R (R Z6628 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 Z3000 57),(R Z7518 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z281,(R Z4536 u103 103),Z281,Z281⟩,⟨Z1310,(R Z5734 u103 103),Z1310,Z1310⟩,⟨Z2469,(R Z6913 u110 110),Z2469,Z2469⟩,⟨Z3321,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z560 4),Z4732,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5970,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2701,(R Z7091 u110 110),Z2701,Z2701⟩,Z3586⟩,⟨⟨(R u65 Z843 65),(R Z5319 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1951 102),Z6294,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u53 Z2820 53),Z7290,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4290,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1099,(R Z5501 u91 91),Z1099,Z1099⟩,⟨(R u106 Z2281 106),(R Z6694 u110 110),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3074 u64 64),Z7586,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4646,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1364 u31 31),Z5819,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,(R (R (R Z7829 u64 64) u110 110) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z5098 u91 91),Z599,Z599⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6053,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u53 Z2724 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3637⟩,⟨⟨Z901,(R Z5365 u103 103),Z901,Z901⟩,⟨Z1990,Z6354,Z1990,Z1990⟩,⟨Z2901,(R (R Z7353 u31 31) u94 94),Z2901,Z2901⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4344 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R u23 Z1154 23) u31 31),Z5561,(R (R u23 Z1154 23) u31 31),(R (R u23 Z1154 23) u31 31)⟩,⟨(R (R Z2344 u105 105) u110 110),(R (R Z6747 u64 64) u128 128),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7649 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4676,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1433 96),Z5839,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2635,(R (R Z6992 u31 31) u94 94),Z2635,Z2635⟩,Z3472⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z5143 u103 103),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R Z1814 u103 103),(R Z6130 u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2745 117),(R Z7198 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3726⟩,⟨⟨(R Z966 u87 87),Z5400,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u102 Z2070 102),Z6430,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2927 57),(R (R Z7422 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29859 ok29859)
