import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s24191 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807667740) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 837768491972378676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302181903) (lf 1022408385615937568) (lf 5302181903) (lf 5302181903)) (node (lf 3383707) (lf 6493992592248802672672) (lf 3383707) (lf 3383707))) (node (node (lf 1646745) (lf 86866653462558) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 117655261069366) (lf 34637770711055) (lf 34637770711055)) (node (lf 1108004270019068054) (lf 1044959922079203408) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3506491) (lf 8560118003799113007142) (lf 3506491) (lf 3506491))) (node (node (lf 10134659219) (lf 86869472575518) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1035940072535146572) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 8559955861018387841038) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3416479) (lf 8560226106682844512324) (lf 3416479) (lf 3416479))) (node (node (lf 102265185779850) (lf 98964099989550) (lf 102265185779850) (lf 102265185779850)) (node (lf 98531217821732469624815622) (lf 1035947768579670106) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577312605488510992464) (lf 7969714097152671875092) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 7516831751))) (node (node (node (lf 1138823) (lf 112157702848540) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 8043735278220454035508) (lf 3825606697) (lf 3825606697)) (node (lf 6107603027) (lf 1022424878559035428) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 828750296393383968) (lf 3293455) (lf 3293455))) (node (node (lf 42333143965709) (lf 918821190502891550) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959873587) (lf 8322482230) (lf 3959873587) (lf 3959873587)) (node (lf 119311374647448) (lf 7231790286609372577804) (lf 119311374647448) (lf 119311374647448)) (node (lf 3457357) (lf 891809487940714544) (lf 3457357) (lf 3457357))) (node (node (lf 83418980840616371656237060) (lf 810742498443296812) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570810909) (lf 119854284357710) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807456308923179341512744) (lf 7305631307199385174030) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 9060712476)) (node (node (lf 2214846487) (lf 102262634922030) (lf 2214846487) (lf 2214846487)) (node (lf 7047028805) (lf 1022399588180606988) (lf 7047028805) (lf 7047028805)) (node (lf 1859763) (lf 7969822183543728963604) (lf 1859763) (lf 1859763)) (lf 8926462052))) (node (node (node (lf 1613957) (lf 116556286296092) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 98964368818228) (lf 3959808043) (lf 3959808043)) (node (lf 12544308434414017740820) (lf 936845486160740400) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244321) (lf 7674728328156437577760) (lf 3244321) (lf 3244321))) (node (node (lf 81605370723237347941498886) (lf 837756400431480862) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337364) (lf 954865383637680186) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 712783) (lf 990879888347234316) (lf 712783) (lf 712783)) (node (lf 3424613) (lf 972878680487854136) (lf 3424613) (lf 3424613))) (node (node (lf 118208171532435) (lf 837764097012875308) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564833) (lf 963886876006727764) (lf 1564833) (lf 1564833)) (node (lf 1941731) (lf 8560081961807954444302) (lf 1941731) (lf 1941731)) (lf 126450682675205)) (node (node (lf 855771900802154638) (lf 116555749425198) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 6107553867) (lf 1022408384407977998) (lf 6107553867) (lf 6107553867)) (node (lf 2023543) (lf 990906277163565076) (lf 2023543) (lf 2023543)) (lf 86869740339228))) (node (node (node (lf 335897) (lf 126451354222620) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 112158508154934) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 127558583386172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244337) (lf 855774093315112996) (lf 3244337) (lf 3244337))) (node (node (lf 5436088337) (lf 954849990743326750) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 102262903865402) (lf 31339772698647) (lf 31339772698647)) (node (lf 1859747) (lf 936825693676208140) (lf 1859747) (lf 1859747)) (node (lf 3482023) (lf 1044939574134423612) (lf 3482023) (lf 3482023))) (node (node (lf 10805780631) (lf 94566053871660) (lf 10805780631) (lf 10805780631)) (node (lf 55531042086981) (lf 8486484176279750525014) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693645) (lf 7969930266636251168782) (lf 7315693645) (lf 7315693645)) (lf 8926462006)) (node (node (lf 8338730055520019054755) (lf 126451354222638) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306960662733) (lf 124804502355988) (lf 130306960662733) (lf 130306960662733)) (node (lf 13872496542763149099064) (lf 990883187553255446) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 126450682675228)))) (node (node (node (node (lf 286727) (lf 8321941532) (lf 286727) (lf 286727)) (node (lf 1035920284480454790) (lf 837768495059386420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434573) (lf 1022421579755667488) (lf 62127843434573) (lf 62127843434573)) (node (lf 3260681) (lf 6789149504627947126816) (lf 3260681) (lf 3260681))) (node (node (lf 1006739467) (lf 1035914782559289374) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 119854284357686) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 127558584336488) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 120957419618342) (lf 3547567) (lf 3547567))) (node (node (lf 1237139) (lf 94561624244268) (lf 1237139) (lf 1237139)) (node (lf 11585104750433446281258) (lf 981901273039798350) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731273498697) (lf 6789077437138304417806) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539325) (lf 8560262142076933308496) (lf 3539325) (lf 3539325))) (node (node (lf 119859250872458) (lf 117653515976750) (lf 119859250872458) (lf 119859250872458)) (node (lf 127008023044291) (lf 119855089909850) (lf 127008023044291) (lf 127008023044291)) (node (lf 974931) (lf 7674584206371291693076) (lf 974931) (lf 974931)) (lf 8926494798))) (node (node (node (lf 1597579) (lf 117653516173340) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 954862085371232308) (lf 11879653543) (lf 11879653543)) (node (lf 14295916739) (lf 1022435873675477028) (lf 14295916739) (lf 14295916739)) (node (lf 3277077) (lf 8560118000500578123808) (lf 3277077) (lf 3277077))) (node (node (lf 81000834017446539126980612) (lf 86868129923102) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 918836586618650682) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 8559955859918876213260) (lf 1794139) (lf 1794139)) (node (lf 3424599) (lf 1044931877553012784) (lf 3424599) (lf 3424599))) (node (node (lf 954846693886673028) (lf 918828887084285996) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148511) (lf 7517012046) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108541313192) (lf 8560009904213916385294) (lf 128108541313192) (lf 128108541313192)) (lf 810742494416699399)) (node (node (lf 34636696838159) (lf 963882476215304238) (lf 34636696838159) (lf 34636696838159)) (node (lf 13490512069) (lf 1022413881831981068) (lf 13490512069) (lf 13490512069)) (node (lf 8389599349) (lf 936830091722719252) (lf 8389599349) (lf 8389599349)) (lf 126451891093509))) (node (node (node (lf 319495) (lf 1035945568885194780) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 98964100481076) (lf 12550758563) (lf 12550758563)) (node (lf 121510599237829) (lf 124809335144496) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260709) (lf 990906277968871456) (lf 3260709) (lf 3260709))) (node (node (lf 79174434898054) (lf 918821192918990878) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 963872583160873018) (lf 101716973625493) (lf 101716973625493)) (node (lf 729169) (lf 7674584201973245181964) (lf 729169) (lf 729169)) (node (lf 3424615) (lf 990896383974686776) (lf 3424615) (lf 3424615))) (node (node (lf 963857191810515078) (lf 94564711514156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1450145) (lf 981901274516242516) (lf 1450145) (lf 1450145)) (node (lf 1958091) (lf 855761998687207438) (lf 1958091) (lf 1958091)) (lf 8926461998)) (node (node (lf 2214830105) (lf 1035945568885194798) (lf 2214830105) (lf 2214830105)) (node (lf 14698504387) (lf 1022421578547707918) (lf 14698504387) (lf 14698504387)) (node (lf 7986798679) (lf 6789122477532624715798) (lf 7986798679) (lf 7986798679)) (lf 918828887084204060))) (node (node (node (lf 1187975) (lf 8322416668) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 6711525430) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106587207) (lf 1022425980218163268) (lf 48934106587207) (lf 48934106587207)) (node (lf 3473717) (lf 1044925280483246116) (lf 3473717) (lf 3473717))) (node (node (lf 11879456911) (lf 963857189998084126) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730988573316399126) (lf 112158239735884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 107598678076771388835266596) (lf 7674728317161321299980) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424627) (lf 120960238354492) (lf 3424627) (lf 3424627))) (node (node (lf 12416393365) (lf 1035922480617537580) (lf 12416393365) (lf 12416393365)) (node (lf 112713432342723) (lf 1035945568885309526) (lf 112713432342723) (lf 112713432342723)) (node (lf 7315497005) (lf 6789077440436839301140) (lf 7315497005) (lf 7315497005)) (lf 102263507779642)) (node (node (lf 88253503491431971867082756) (lf 8322416686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 120956211978260) (lf 130305886822541) (lf 130305886822541)) (node (lf 1711436586065756268) (lf 7674674279463350894614) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 98959670804508)))) (node (node (node (node (lf 548875) (lf 102262098051100) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 918833288083767348) (lf 1384489) (lf 1384489)) (node (lf 14027423944) (lf 1022431475360464928) (lf 14027423944) (lf 14027423944)) (node (lf 3195149) (lf 6789194540624220913696) (lf 3195149) (lf 3195149))) (node (node (lf 1155211) (lf 810734797969588254) (lf 1155211) (lf 1155211)) (node (lf 91882494582086001678942224) (lf 7517012022) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120901717) (lf 7010402336126691033100) (lf 8120901717) (lf 8120901717)) (node (lf 3260741) (lf 990906278371524646) (lf 3260741) (lf 3260741))) (node (node (lf 1728659) (lf 94566053429292) (lf 1728659) (lf 1728659)) (node (lf 33539064504365) (lf 116556554731598) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243881) (lf 7969669057857863204878) (lf 62129454243881) (lf 62129454243881)) (lf 98959536390151)) (node (node (lf 33537319477261) (lf 8053506094) (lf 33537319477261) (lf 33537319477261)) (node (lf 1035945575462789254) (lf 8322482276) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2023669) (lf 747678906030800916) (lf 2023669) (lf 2023669)) (lf 1035945571099918422))) (node (node (node (lf 7158066364012550996100) (lf 7516831772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 963869284625989684) (lf 12416524453) (lf 12416524453)) (node (lf 14430134419) (lf 1022424878693253158) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 936836688792485920) (lf 3227927) (lf 3227927))) (node (node (lf 918813498284261508) (lf 86869740535838) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 102261292908602) (lf 1482805) (lf 1482805)) (node (lf 120960977617098) (lf 6051252709085342334988) (lf 120960977617098) (lf 120960977617098)) (node (lf 3440987) (lf 8560172052492199690288) (lf 3440987) (lf 3440987))) (node (node (lf 1237015) (lf 981879282806997036) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 126451891093582) (lf 12819325087) (lf 12819325087)) (node (lf 892971) (lf 7674593210272011567118) (lf 892971) (lf 892971)) (lf 94566926450732)) (node (node (lf 10805829783) (lf 119852807864366) (lf 10805829783) (lf 10805829783)) (node (lf 14027399365) (lf 1022431474018287628) (lf 14027399365) (lf 14027399365)) (node (lf 8389566565) (lf 7305766418486741418004) (lf 8389566565) (lf 8389566565)) (lf 86864505847836))) (node (node (node (lf 1368199) (lf 119853479051292) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 102259816349750) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 1022435875017654328) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260711) (lf 6789194542823244169252) (lf 3260711) (lf 3260711))) (node (node (lf 1140973581) (lf 1035914782559551518) (lf 1140973581) (lf 1140973581)) (node (lf 1098979476296319140) (lf 102262098395194) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 193519952724000) (lf 7674593209172499939340) (lf 193519952724000) (lf 193519952724000)) (node (lf 3359083) (lf 990906279579484216) (lf 3359083) (lf 3359083))) (node (node (lf 3825410071) (lf 8043735273822407524396) (lf 3825410071) (lf 3825410071)) (node (lf 13356277955) (lf 116555749556308) (lf 13356277955) (lf 13356277955)) (node (lf 1663147) (lf 1044913185855340558) (lf 1663147) (lf 1663147)) (lf 98964972617780)) (node (node (lf 10805829777) (lf 1035947767908483118) (lf 10805829777) (lf 10805829777)) (node (lf 12249124497688531386436) (lf 1022431474152505358) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023639) (lf 7674566193072293806102) (lf 2023639) (lf 2023639)) (lf 1035922479140667420))) (node (node (node (lf 1187973) (lf 774706004037566494) (lf 1187973) (lf 1187973)) (node (lf 1062946280693858444) (lf 8322138166) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839052823) (lf 1044959921273897028) (lf 5839052823) (lf 5839052823)) (node (lf 3178809) (lf 8560262117887677497380) (lf 3178809) (lf 3178809))) (node (node (lf 14026940557) (lf 981871588507598878) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136281) (lf 8486466156383682871372) (lf 66524279136281) (lf 66524279136281)) (node (lf 108203214782563847118798886) (lf 1044956069225103372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408249) (lf 7969930293024530235454) (lf 3408249) (lf 3408249))) (node (node (lf 14564139161) (lf 837768490630152238) (lf 14564139161) (lf 14564139161)) (node (lf 7822338331541218279556) (lf 1035945569556414550) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584211023) (lf 6051252713483388846100) (lf 7584211023) (lf 7584211023)) (lf 112159112429644)) (node (node (lf 6641602578041397330052) (lf 98961281433652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707800064226900869260) (lf 1022408384944848918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 14020088513050675347516) (lf 972859988790181910) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 1035926877187244060)))) (node (node (node (node (lf 1138821) (lf 963882476215304220) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 1035926877187457076) (lf 7046766631) (lf 7046766631)) (node (lf 14027391120) (lf 1022408385884373028) (lf 14027391120) (lf 14027391120)) (node (lf 3162383) (lf 7674638256163890004000) (lf 3162383) (lf 3162383))) (node (node (lf 1400971) (lf 810734801861902366) (lf 1400971) (lf 1400971)) (node (lf 97318323159184) (lf 126451891093558) (lf 97318323159184) (lf 97318323159184)) (node (lf 103972048106303450790821912) (lf 6124985642184786214924) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211591) (lf 7674674293757002055728) (lf 3211591) (lf 3211591))) (node (node (lf 46732801187861) (lf 7527082324569524437036) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860077) (lf 117655797940302) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227497) (lf 6493974567954688507918) (lf 62129454227497) (lf 62129454227497)) (lf 126452897726492)) (node (node (lf 1279055281468375052) (lf 954865381221548078) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 5973286983) (lf 8322482288) (lf 5973286983) (lf 5973286983)) (node (lf 2023651) (lf 792714902304587796) (lf 2023651) (lf 2023651)) (lf 126450683117573))) (node (node (node (lf 565253) (lf 981901273039798300) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 981883682867068980) (lf 15637881001) (lf 15637881001)) (node (lf 48933972369477) (lf 124809335062566) (lf 48933972369477) (lf 48933972369477)) (node (lf 3375389) (lf 7674701306558673305632) (lf 3375389) (lf 3375389))) (node (node (lf 43432789811215) (lf 8043618172535514284062) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864341) (lf 102262903521338) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832795852) (lf 7010483400919983849484) (lf 14832795852) (lf 14832795852)) (node (lf 3490145) (lf 8560226095687728234544) (lf 3490145) (lf 3490145))) (node (node (lf 84023517546404981246148614) (lf 837764093925867564) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819308721) (lf 8322482254) (lf 12819308721) (lf 12819308721)) (node (lf 811051) (lf 792711603769704462) (lf 811051) (lf 811051)) (lf 8925921326)) (node (node (lf 105014166282383) (lf 8322138158) (lf 105014166282383) (lf 105014166282383)) (node (lf 15638077641) (lf 1022398488803180558) (lf 15638077641) (lf 15638077641)) (node (lf 7852564533) (lf 8560145015501272629268) (lf 7852564533) (lf 7852564533)) (lf 86868129726492))) (node (node (node (lf 204807) (lf 119855089664028) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651596) (lf 954875276826345526) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134705007206549) (lf 114355853721660) (lf 134705007206549) (lf 134705007206549)) (node (lf 3359023) (lf 8560081973902582349860) (lf 3359023) (lf 3359023))) (node (node (lf 2214731789) (lf 8043735266125826129950) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 1035930176930496570) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 811075) (lf 7969786150348663422988) (lf 811075) (lf 811075)) (node (lf 3375473) (lf 882809985133166652) (lf 3375473) (lf 3375473))) (node (node (lf 3825475609) (lf 963864886579478572) (lf 3825475609) (lf 3825475609)) (node (lf 8338874188302428700867) (lf 1035944470850093140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389533805) (lf 990896381156114446) (lf 8389533805) (lf 8389533805)) (lf 102263507337270)) (node (node (lf 11476967587) (lf 126450683117614) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1022399588717477908) (lf 112713566560397) (lf 112713566560397)) (node (lf 13872496543863466164312) (lf 8560027923010472411158) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 102258474074140))) (node (node (node (lf 1253521) (lf 774706005648179230) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 116555749425206) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 1044959921408114758) (lf 119311441649815) (lf 119311441649815)) (node (lf 3359035) (lf 8560081975002093977638) (lf 3359035) (lf 3359035))) (node (node (lf 1204243) (lf 86869740912670) (lf 1204243) (lf 1204243)) (node (lf 11511308765289616048152) (lf 1035940071327170636) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135805324288167) (lf 6493920524759159963662) (lf 135805324288167) (lf 135805324288167)) (node (lf 3187075) (lf 1044956072580546622) (lf 3187075) (lf 3187075))) (node (node (lf 14698143883) (lf 981883680853491758) (lf 14698143883) (lf 14698143883)) (node (lf 1630279) (lf 117656066588758) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 720657308266528788) (lf 7449731119) (lf 7449731119)) (lf 126450682937349)) (node (node (lf 810742502202318980) (lf 1035926877187260468) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436465227) (lf 120956346195990) (lf 5436465227) (lf 5436465227)) (node (lf 16510730430) (lf 990896381692985366) (lf 16510730430) (lf 16510730430)) (lf 102258474139676))))) (node (node (node (node (node (lf 286725) (lf 126450682740764) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 7822257255745224917044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364581849158054887438) (lf 1022413883174158368) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 3178761) (lf 6789140497428692369440) (lf 3178761) (lf 3178761))) (node (node (lf 1646761) (lf 963857187447619614) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 117655797940278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076770979996205891734) (lf 120960775381080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522875) (lf 855775192826740774) (lf 3522875) (lf 3522875))) (node (node (lf 1220755) (lf 86869741010974) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550665770) (lf 112158240014412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1908841) (lf 5903633721598635327502) (lf 1908841) (lf 1908841)) (node (lf 3441021) (lf 8560262135479863541828) (lf 3441021) (lf 3441021))) (node (node (lf 119857371824266) (lf 98964368425006) (lf 119857371824266) (lf 119857371824266)) (node (lf 98531217821735768226848774) (lf 1035947769384976474) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13577312605488510992432) (lf 990879888884105236) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9060614222))) (node (node (node (lf 1204359) (lf 112158239719452) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 8486457135990288580660) (lf 7046832169) (lf 7046832169)) (node (lf 6107619411) (lf 936838889090973732) (lf 6107619411) (lf 6107619411)) (node (lf 3178773) (lf 7674674284960909033504) (lf 3178773) (lf 3178773))) (node (node (lf 42334217805837) (lf 86866653528094) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840787) (lf 918836583800078394) (lf 3959840787) (lf 3959840787)) (node (lf 977398781112287384) (lf 7674512144379207122956) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3457359) (lf 936845484885508144) (lf 3457359) (lf 3457359))) (node (node (lf 117110136283283) (lf 810742498980167724) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570745373) (lf 119854821228622) (lf 68723570745373) (lf 68723570745373)) (node (lf 108807751456828358694338600) (lf 7674566188674247294990) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 810734803271188510)) (node (node (lf 34636831121423) (lf 102262903357486) (lf 34636831121423) (lf 34636831121423)) (node (lf 5973352521) (lf 1022405085738827788) (lf 5973352521) (lf 5973352521)) (node (lf 1728691) (lf 990893083023835156) (lf 1728691) (lf 1728691)) (lf 8926494820))) (node (node (node (lf 1105927) (lf 116556554731548) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1035926877858742324) (lf 11611234467) (lf 11611234467)) (node (lf 121510599237843) (lf 1022431476434206768) (lf 121510599237843) (lf 121510599237843)) (node (lf 3277089) (lf 8560172043696106668064) (lf 3277089) (lf 3277089))) (node (node (lf 81605370723245044590043142) (lf 918821190637289502) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 101716973740197) (lf 954865383906115642) (lf 101716973740197) (lf 101716973740197)) (node (lf 712735) (lf 8560009903114404757516) (lf 712735) (lf 712735)) (node (lf 3457381) (lf 120958627577912) (lf 3457381) (lf 3457381))) (node (node (lf 711652314142883974) (lf 7896125292435443646508) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416589985) (lf 963886876543598676) (lf 12416589985) (lf 12416589985)) (node (lf 1941707) (lf 828740400788733966) (lf 1941707) (lf 1941707)) (lf 126452763508782)) (node (node (lf 1318945) (lf 116556286296110) (lf 1318945) (lf 1318945)) (node (lf 13758980291) (lf 1022413881966198798) (lf 13758980291) (lf 13758980291)) (node (lf 8121147495) (lf 8560226080294565445652) (lf 8121147495) (lf 8121147495)) (lf 810742494416699420))) (node (node (node (lf 598041) (lf 126451891093532) (lf 598041) (lf 598041)) (node (lf 130304007577765) (lf 116553870327862) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002017000365523092) (lf 1022424880303865918) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309873) (lf 936838887815741476) (lf 3309873) (lf 3309873))) (node (node (lf 5436219409) (lf 8486466131094915432478) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 954875276826361932) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731139018789) (lf 972854491232043020) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539313) (lf 936856480001851452) (lf 3539313) (lf 3539313))) (node (node (lf 12416393367) (lf 94566322307116) (lf 12416393367) (lf 12416393367)) (node (lf 97926090784102505085681668) (lf 981902374027870294) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693613) (lf 990906276760911886) (lf 7315693613) (lf 7315693613)) (lf 8926494774)) (node (node (lf 1351717) (lf 126451891093550) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 1022424877485293588) (lf 121510062301325) (lf 121510062301325)) (node (lf 1024123) (lf 792716001816215574) (lf 1024123) (lf 1024123)) (lf 7516569628)))) (node (node (node (node (lf 548871) (lf 918836583665713180) (lf 548871) (lf 548871)) (node (lf 1035920284480454790) (lf 918833285265195060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7583965263) (lf 1022424878290599968) (lf 7583965263) (lf 7583965263)) (node (lf 3293449) (lf 747685503100567584) (lf 3293449) (lf 3293449))) (node (node (lf 2885787659) (lf 86868935163934) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688749) (lf 119854821228598) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973401685) (lf 5460875833932270125068) (lf 5973401685) (lf 5973401685)) (node (lf 3178821) (lf 7674701309857208188966) (lf 3178821) (lf 3178821))) (node (node (lf 12013723795) (lf 954857684640055340) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 1035944469373550670) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731273498665) (lf 675618013457858574) (lf 57731273498665) (lf 57731273498665)) (node (lf 3383707) (lf 1044956073788506192) (lf 3383707) (lf 3383707))) (node (node (lf 981886983952547978) (lf 6711328814) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 963880284776317062) (lf 126451891093604) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 974899) (lf 990882087907393556) (lf 974899) (lf 974899)) (lf 9060712526))) (node (node (node (lf 1335443) (lf 119852807864348) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 8486466143189543338036) (lf 12416524455) (lf 12416524455)) (node (lf 14295916691) (lf 124809335046180) (lf 14295916691) (lf 14295916691)) (node (lf 3293461) (lf 855771894291857440) (lf 3293461) (lf 3293461))) (node (node (lf 95117487743115) (lf 1035914782559354910) (lf 95117487743115) (lf 95117487743115)) (node (lf 12550824099) (lf 918836586887086138) (lf 12550824099) (lf 12550824099)) (node (lf 1558312547387064394) (lf 5903633720499123699724) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211609) (lf 990896383437815856) (lf 3211609) (lf 3211609))) (node (node (lf 7822230218758660702340) (lf 94563234922540) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576082975) (lf 8053882958) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108541313192) (lf 7674584203072756809742) (lf 128108541313192) (lf 128108541313192)) (lf 94566925910060)) (node (node (lf 2080563215) (lf 112157702848558) (lf 2080563215) (lf 2080563215)) (node (lf 14027399367) (lf 124803965485068) (lf 14027399367) (lf 14027399367)) (node (lf 8121131109) (lf 972858889278554132) (lf 8121131109) (lf 8121131109)) (lf 126452763689062))) (node (node (node (lf 581639) (lf 117655261069340) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 98964368916532) (lf 12550758539) (lf 12550758539)) (node (lf 134705007239381) (lf 1044959919931719728) (lf 134705007239381) (lf 134705007239381)) (node (lf 3309861) (lf 8560226086891635212320) (lf 3309861) (lf 3309861))) (node (node (lf 86871083442310) (lf 918821193455861790) (lf 86871083442310) (lf 86871083442310)) (node (lf 134702591025317) (lf 981886980865081402) (lf 134702591025317) (lf 134702591025317)) (node (lf 729121) (lf 7969732107153134878732) (lf 729121) (lf 729121)) (node (lf 3457383) (lf 8560145035292481929272) (lf 3457383) (lf 3457383))) (node (node (lf 1253401) (lf 94565516820524) (lf 1253401) (lf 1253401)) (node (lf 104465954111648) (lf 981901275053113428) (lf 104465954111648) (lf 104465954111648)) (node (lf 1958059) (lf 936826793187835918) (lf 1958059) (lf 1958059)) (lf 8053440519)) (node (node (lf 2214830097) (lf 117655261069358) (lf 2214830097) (lf 2214830097)) (node (lf 14698504331) (lf 1022424877082640398) (lf 14698504331) (lf 14698504331)) (node (lf 7986798647) (lf 720658407778156566) (lf 7986798647) (lf 7986798647)) (lf 94563234840604))) (node (node (node (lf 1253511) (lf 8322482204) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 126450682937398) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973401671) (lf 1022431477776384068) (lf 5973401671) (lf 5973401671)) (node (lf 3424567) (lf 7674701308757696561188) (lf 3424567) (lf 3424567))) (node (node (lf 14026940559) (lf 8486484145493424947230) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 112158508171340) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 8560172032700990390284) (lf 1892455) (lf 1892455)) (node (lf 3506547) (lf 1044949469739221052) (lf 3506547) (lf 3506547))) (node (node (lf 14563877013) (lf 94566322405420) (lf 14563877013) (lf 14563877013)) (node (lf 117111478853827) (lf 117655261184086) (lf 117111478853827) (lf 117111478853827)) (node (lf 15906480301) (lf 675621311992741908) (lf 15906480301) (lf 15906480301)) (lf 102263507845178)) (node (node (lf 88255274414891845003001860) (lf 8322482222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629901) (lf 124809334915092) (lf 130306960629901) (lf 130306960629901)) (node (lf 14020088513050675347516) (lf 990893083158052886) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 837768490630152220)))) (node (node (node (node (lf 286739) (lf 102262634922012) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 954862082686828596) (lf 2751782949) (lf 2751782949)) (node (lf 114912656949392) (lf 1022435873407041568) (lf 114912656949392) (lf 114912656949392)) (node (lf 3244301) (lf 792721499374354464) (lf 3244301) (lf 3244301))) (node (node (lf 11476770955) (lf 6862999530218191224862) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914795094032) (lf 8053882934) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426865737) (lf 7305550241306580729868) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293509) (lf 8560226090190170095654) (lf 3293509) (lf 3293509))) (node (node (lf 1220629) (lf 94566321864748) (lf 1220629) (lf 1220629)) (node (lf 33539064504349) (lf 117654455763022) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500755017) (lf 990874390923231246) (lf 66527500755017) (lf 66527500755017)) (lf 9060139036)) (node (node (lf 33537050976269) (lf 8321941550) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 126451891175526) (lf 1646665) (lf 1646665)) (node (lf 2007267) (lf 7010510426915794632724) (lf 2007267) (lf 2007267)) (lf 117656804786262))) (node (node (node (lf 106501) (lf 8053702684) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 981883681524891700) (lf 15637749925) (lf 15637749925)) (node (lf 14698569923) (lf 1022425978204897318) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 972865486348320800) (lf 3277079) (lf 3277079))) (node (node (lf 918828891447050372) (lf 7527109338470707314718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538930286629) (lf 1035930175722340410) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733455565) (lf 6125039685380314759180) (lf 121510733455565) (lf 121510733455565)) (node (lf 3539291) (lf 7674737344151785357360) (lf 3539291) (lf 3539291))) (node (node (lf 47832447049751) (lf 1035922479140749356) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564859) (lf 126452159529038) (lf 1564859) (lf 1564859)) (node (lf 909387) (lf 7969741115451901263886) (lf 909387) (lf 909387)) (lf 94566926483500)) (node (node (lf 10805829775) (lf 126450682937390) (lf 10805829775) (lf 10805829775)) (node (lf 14564270277) (lf 1022435872064864268) (lf 14564270277) (lf 14564270277)) (node (lf 8389566549) (lf 7674701299961603538964) (lf 8389566549) (lf 8389566549)) (lf 837756396002066460))) (node (node (node (lf 1630343) (lf 1035947767908483100) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 102262098051126) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704738771093) (lf 124809335210040) (lf 134704738771093) (lf 134704738771093)) (node (lf 3309863) (lf 792723698397610020) (lf 3309863) (lf 3309863))) (node (node (lf 2214731791) (lf 86868935426078) (lf 2214731791) (lf 2214731791)) (node (lf 1098979476296319124) (lf 102262635266106) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1859683) (lf 792710504258076684) (lf 1859683) (lf 1859683)) (node (lf 3391851) (lf 8560226100085774745656) (lf 3391851) (lf 3391851))) (node (node (lf 2214797333) (lf 8486466138791496826924) (lf 2214797333) (lf 2214797333)) (node (lf 14161584323) (lf 116556286427220) (lf 14161584323) (lf 14161584323)) (node (lf 1071986468854513834) (lf 7231979438893234110478) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 1035926879268028468)) (node (node (lf 88521290481808) (lf 119854284357678) (lf 88521290481808) (lf 88521290481808)) (node (lf 12249124497688531386380) (lf 1022435872199081998) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577781975) (lf 7969714098252183502870) (lf 16577781975) (lf 16577781975)) (lf 94565516541980))) (node (node (node (lf 1253509) (lf 8486276979910565527582) (lf 1253509) (lf 1253509)) (node (lf 26941189349415) (lf 981901273039798326) (lf 26941189349415) (lf 26941189349415)) (node (lf 103367511405016791359471638) (lf 1022431477910601798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227961) (lf 6789194543922755797030) (lf 3227961) (lf 3227961))) (node (node (lf 14027071633) (lf 1035914782559731742) (lf 14027071633) (lf 14027071633)) (node (lf 11511025036863824265240) (lf 963882477960216652) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 108203214782563297027211302) (lf 5534689832924518449166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424633) (lf 990906279982137406) (lf 3424633) (lf 3424633))) (node (node (lf 12550660243) (lf 98961281417262) (lf 12550660243) (lf 12550660243)) (node (lf 918844288368394372) (lf 1035945570093285462) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584210991) (lf 6125039689778361270292) (lf 7584210991) (lf 7584210991)) (lf 112159112495180)) (node (node (lf 774711505958748292) (lf 954862082686631988) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854109071898132620) (lf 1022424877619511318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023663) (lf 120956345876502) (lf 2023663) (lf 2023663)) (lf 98963563118620)))) (node (node (node (node (lf 1204357) (lf 981896874993221660) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 98963563331636) (lf 3288670245) (lf 3288670245)) (node (lf 114912656949392) (lf 1022413883442593828) (lf 114912656949392) (lf 114912656949392)) (node (lf 3211535) (lf 7969786161343779700768) (lf 3211535) (lf 3211535))) (node (node (lf 1663115) (lf 810734802398773278) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 126452159529014) (lf 1466419) (lf 1466419)) (node (lf 119311441764553) (lf 6493920523659648335884) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260743) (lf 8560118009296671146032) (lf 3260743) (lf 3260743))) (node (node (lf 83417800140907063963435012) (lf 810742496161595436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 117656066375758) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500738633) (lf 6789122473134578204686) (lf 66527500738633) (lf 66527500738633)) (lf 8926396444)) (node (node (lf 1302559) (lf 981886979388424238) (lf 1302559) (lf 1302559)) (node (lf 7047028807) (lf 124807724097604) (lf 7047028807) (lf 7047028807)) (node (lf 2023635) (lf 7010555462912068419604) (lf 2023635) (lf 2023635)) (lf 126452763508836))) (node (node (node (lf 1155205) (lf 116554944118812) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034123428) (lf 1035926877187637300) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933972254741) (lf 1044959919260631078) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490077) (lf 7969849211738563002400) (lf 3490077) (lf 3490077))) (node (node (lf 43433863667727) (lf 837756398820868126) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661720085) (lf 8043735281518988918842) (lf 33538661720085) (lf 33538661720085)) (node (lf 745559) (lf 7231844329804901122060) (lf 745559) (lf 745559)) (node (lf 3514795) (lf 1044956071641022512) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279848181766) (lf 7896044227642150830124) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819308705) (lf 8043744303011894837332) (lf 12819308705) (lf 12819308705)) (node (lf 614443) (lf 7010555459613533536270) (lf 614443) (lf 614443)) (lf 102263507337262)) (node (node (lf 10671546511) (lf 981901273039798318) (lf 10671546511) (lf 10671546511)) (node (lf 15638143177) (lf 1022399588314824718) (lf 15638143177) (lf 15638143177)) (node (lf 7852433461) (lf 7674728321559367811092) (lf 7852433461) (lf 7852433461)) (lf 1035914782559158300))) (node (node (node (lf 204817) (lf 126450683117596) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 963882476215304246) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 118753900298300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3440943) (lf 7674674287159932289060) (lf 3440943) (lf 3440943))) (node (node (lf 3288473613) (lf 954849989132714014) (lf 3288473613) (lf 3288473613)) (node (lf 31339772796967) (lf 1035930177198932026) (lf 31339772796967) (lf 31339772796967)) (node (lf 811043) (lf 828739301277106188) (lf 811043) (lf 811043)) (node (lf 3408241) (lf 936853181466918972) (lf 3408241) (lf 3408241))) (node (node (lf 5972959257) (lf 981879284820557868) (lf 5972959257) (lf 5972959257)) (node (lf 1613893) (lf 116556286525524) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 8560145012202737745934) (lf 7584194637) (lf 7584194637)) (lf 8926117942)) (node (node (lf 12013838499) (lf 7517012014) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849485) (lf 1022405086275698708) (lf 121509793849485) (lf 121509793849485)) (node (lf 13872496543863466164280) (lf 747680005542428694) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 5234868252))) (node (node (node (lf 1384593) (lf 810734797835321374) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 116556286296118) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804250415255) (lf 972891875365814352) (lf 135804250415255) (lf 135804250415255)) (node (lf 3391803) (lf 828753594928267302) (lf 3391803) (lf 3391803))) (node (node (lf 1543675923) (lf 1035914783230836766) (lf 1543675923) (lf 1543675923)) (node (lf 12416622761) (lf 112157703045196) (lf 12416622761) (lf 12416622761)) (node (lf 128108608413863) (lf 666610814203101198) (lf 128108608413863) (lf 128108608413863)) (node (lf 3219847) (lf 7674737355146901635140) (lf 3219847) (lf 3219847))) (node (node (lf 14698373279) (lf 98962757812270) (lf 14698373279) (lf 14698373279)) (node (lf 56630687948871) (lf 117656066654294) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958119) (lf 7010483405318030360596) (lf 1958119) (lf 1958119)) (lf 126450682937351)) (node (node (lf 1368103) (lf 98963563135028) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 124809334931478) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 8560145016600784257046) (lf 3227907) (lf 3227907)) (lf 112155286749212))))) (node (node (node (node (node (lf 90119) (lf 7516635164) (lf 90119) (lf 90119)) (node (lf 88859811120685952419553286) (lf 837768494254080052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712209) (lf 1022418281220735008) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 738678303845810208) (lf 3211529) (lf 3211529))) (node (node (lf 7379454317793767374980) (lf 981871586225537054) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 117656066375734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108004270018969750) (lf 124809335472216) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162431) (lf 936839987327369254) (lf 3162431) (lf 3162431))) (node (node (lf 12013707411) (lf 86869741076510) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751533025091634) (lf 112158508449868) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 62129454243941) (lf 6124994650483552600078) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473789) (lf 8560226107782356140102) (lf 3473789) (lf 3473789))) (node (node (lf 119859250970770) (lf 102258474139694) (lf 119859250970770) (lf 119859250970770)) (node (lf 118210990497987) (lf 119854821408858) (lf 118210990497987) (lf 118210990497987)) (node (lf 13577312605488510795824) (lf 8560009907512451268628) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 8926462030))) (node (node (node (lf 1204363) (lf 112158508154908) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 954862084565925940) (lf 7046897705) (lf 7046897705)) (node (lf 14430150867) (lf 936838890701586468) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 7969822190140798730272) (lf 3195157) (lf 3195157))) (node (node (lf 80999653353768227677749252) (lf 963857187447685150) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550840499) (lf 7896125300132025040954) (lf 12550840499) (lf 12550840499)) (node (lf 119311374549144) (lf 7969660049559096819724) (lf 119311374549144) (lf 119311374549144)) (node (lf 3424597) (lf 972874282441343024) (lf 3424597) (lf 3424597))) (node (node (lf 117110136316053) (lf 810742499248603180) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 119855089664078) (lf 1564735) (lf 1564735)) (node (lf 15638249672) (lf 7969714093854136991758) (lf 15638249672) (lf 15638249672)) (lf 86870344990750)) (node (node (lf 2214846479) (lf 112155421147182) (lf 2214846479) (lf 2214846479)) (node (lf 7047094345) (lf 1022407284762116108) (lf 7047094345) (lf 7047094345)) (node (lf 1108019663920054450) (lf 8560117993903508357140) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 126451354222597))) (node (node (node (lf 122887) (lf 981902372551442460) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 1035926878395613236) (lf 12550774955) (lf 12550774955)) (node (lf 119311307530437) (lf 936845487771353136) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178789) (lf 7674737335355692335136) (lf 3178789) (lf 3178789))) (node (node (lf 81605370723245044522893318) (lf 7822338308443889827870) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 101716973740181) (lf 963872582355566650) (lf 101716973740181) (lf 101716973740181)) (node (lf 647199) (lf 738667308729532428) (lf 647199) (lf 647199)) (node (lf 3359079) (lf 1044936275599523896) (lf 3359079) (lf 3359079))) (node (node (lf 963853893275631750) (lf 918828890037256236) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515697) (lf 963886876812034132) (lf 1515697) (lf 1515697)) (node (lf 1941675) (lf 7674674275065304383502) (lf 1941675) (lf 1941675)) (lf 8926396462)) (node (node (lf 2214846493) (lf 116556554731566) (lf 2214846493) (lf 2214846493)) (node (lf 14698520779) (lf 1022418280012775438) (lf 14698520779) (lf 14698520779)) (node (lf 8121147479) (lf 1044956069761974292) (lf 8121147479) (lf 8121147479)) (lf 94561624227868))) (node (node (node (lf 598057) (lf 126452159528988) (lf 598057) (lf 598057)) (node (lf 130303739076749) (lf 117653516173366) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 936853182742134846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3391797) (lf 972867685371576356) (lf 3391797) (lf 3391797))) (node (node (lf 9731956877) (lf 963857189192777758) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 963882476215320652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 107598678076773038304280644) (lf 120955674787852) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359091) (lf 936857579513495612) (lf 3359091) (lf 3359091))) (node (node (lf 14563877015) (lf 1035922479812231212) (lf 14563877015) (lf 14563877015)) (node (lf 97926681079912863791333380) (lf 981902374564741206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501005) (lf 8560226076996030562318) (lf 8389501005) (lf 8389501005)) (lf 954865384510095418)) (node (node (lf 55528894308389) (lf 126452159529006) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323533) (lf 1022425976996937748) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007707) (lf 7674638250666331865110) (lf 1007707) (lf 1007707)) (lf 8053440540)))) (node (node (node (node (lf 155659) (lf 102259816349724) (lf 155659) (lf 155659)) (node (lf 126455112851590) (lf 918833286741590068) (lf 126455112851590) (lf 126455112851590)) (node (lf 7583965261) (lf 1022425977802244128) (lf 7583965261) (lf 7583965261)) (node (lf 3326217) (lf 7674593220167616217120) (lf 3326217) (lf 3326217))) (node (node (lf 5033271307) (lf 86869472034846) (lf 5033271307) (lf 5033271307)) (node (lf 62125695688745) (lf 119855089664054) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882133) (lf 5903597691702104670220) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195205) (lf 990896382766727206) (lf 3195205) (lf 3195205))) (node (node (lf 14161207443) (lf 963864884029014060) (lf 14161207443) (lf 14161207443)) (node (lf 12819325107) (lf 116555749425230) (lf 12819325107) (lf 12819325107)) (node (lf 66528037642343) (lf 7010438366023221690382) (lf 66528037642343) (lf 66528037642343)) (lf 94566925828124)) (node (node (lf 18143888187405) (lf 126450682740782) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035937878814244998) (lf 126452159529060) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 679987) (lf 8560027921910960783380) (lf 679987) (lf 679987)) (lf 117656804687958))) (node (node (node (lf 1597587) (lf 6711525404) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 963869283820683316) (lf 15637749927) (lf 15637749927)) (node (lf 14698602707) (lf 1044959919126413348) (lf 14698602707) (lf 14698602707)) (node (lf 3162391) (lf 882793492458733600) (lf 3162391) (lf 3162391))) (node (node (lf 112711552868493) (lf 86868935229470) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824083) (lf 954865381221711930) (lf 12550824083) (lf 12550824083)) (node (lf 14832853203) (lf 675616913946230796) (lf 14832853203) (lf 14832853203)) (node (lf 3342681) (lf 8560145030894435418160) (lf 3342681) (lf 3342681))) (node (node (lf 954862087049461892) (lf 954857684640120876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307647519) (lf 8322318414) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638003880) (lf 747675607495917582) (lf 15638003880) (lf 15638003880)) (lf 94566926286892)) (node (node (lf 4228112407) (lf 116553870327854) (lf 4228112407) (lf 4228112407)) (node (lf 14564270279) (lf 1022424876948422668) (lf 14564270279) (lf 14564270279)) (node (lf 8121131093) (lf 120956211658772) (lf 8121131093) (lf 8121131093)) (lf 8926494832))) (node (node (node (lf 1171591) (lf 117655797940252) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 98964368982068) (lf 1417261) (lf 1417261)) (node (lf 121510599237781) (lf 124806918275128) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162407) (lf 990910676015448096) (lf 3162407) (lf 3162407))) (node (node (lf 86871016292486) (lf 918821193724297246) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025301) (lf 981886981670387770) (lf 134702591025301) (lf 134702591025301)) (node (lf 663585) (lf 747674507984289804) (lf 663585) (lf 663585)) (node (lf 3539303) (lf 8560172056890246201400) (lf 3539303) (lf 3539303))) (node (node (lf 1677910037) (lf 94566053691436) (lf 1677910037) (lf 1677910037)) (node (lf 1597507) (lf 981901275321548884) (lf 1597507) (lf 1597507)) (node (lf 1859787) (lf 972855590743670798) (lf 1859787) (lf 1859787)) (lf 8926494766)) (node (node (lf 10625473221738958618640) (lf 117655797940270) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1679437) (lf 1022425976594284558) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 7010483406417541988374) (lf 7986667575) (lf 7986667575)) (lf 954857684640038940))) (node (node (node (lf 1384583) (lf 6641602572536254922782) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907596) (lf 7516831798) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973401623) (lf 1022435875822960708) (lf 5973401623) (lf 5973401623)) (node (lf 3473719) (lf 8560145024297365651492) (lf 3473719) (lf 3473719))) (node (node (lf 10805715085) (lf 981871587702292510) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 8486457149184428113996) (lf 66524279136309) (lf 66524279136309)) (node (lf 57731273252903) (lf 990906276626694156) (lf 57731273252903) (lf 57731273252903)) (node (lf 3252619) (lf 120960775290940) (lf 3252619) (lf 3252619))) (node (node (lf 12416458905) (lf 94566322470956) (lf 12416458905) (lf 12416458905)) (node (lf 117111747289283) (lf 117655798054998) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 7674521155976508391444) (lf 1957999) (lf 1957999)) (lf 102262634921991)) (node (node (lf 99517413499043) (lf 837768490630168628) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854109071898132676) (lf 1044959918052671508) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1711436586065756220) (lf 855766396733718550) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 98961281417244)))) (node (node (node (node (lf 548899) (lf 102262903357468) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 963869282075787316) (lf 3288670247) (lf 3288670247)) (node (lf 114912656949392) (lf 124809335013408) (lf 114912656949392) (lf 114912656949392)) (node (lf 3260685) (lf 7010555469509138186272) (lf 3260685) (lf 3260685))) (node (node (lf 1171595) (lf 7822230222052832739358) (lf 1171595) (lf 1171595)) (node (lf 11879686313) (lf 8322318390) (lf 11879686313) (lf 11879686313)) (node (lf 8120901705) (lf 7674485122781442850828) (lf 8120901705) (lf 8120901705)) (node (lf 3342661) (lf 8560262118987189125158) (lf 3342661) (lf 3342661))) (node (node (lf 29139004497941) (lf 810742494550982700) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860085) (lf 1035945568885194830) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642341) (lf 8559964868217642598414) (lf 66528037642341) (lf 66528037642341)) (lf 117656804573212)) (node (node (lf 1279055281669775380) (lf 918836583665713198) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 4899528773) (lf 126452159610982) (lf 4899528773) (lf 4899528773)) (node (lf 2007251) (lf 7674593213570546450452) (lf 2007251) (lf 2007251)) (lf 117656804851798))) (node (node (node (lf 172037) (lf 8322138140) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 8486484157588052852788) (lf 12416589993) (lf 12416589993)) (node (lf 8043744303020015894674) (lf 936839988602601510) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293463) (lf 120957016965152) (lf 3293463) (lf 3293463))) (node (node (lf 918828891648401540) (lf 837756397344473118) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538930286613) (lf 102262098214970) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832845012) (lf 6493974566855176880140) (lf 14832845012) (lf 14832845012)) (node (lf 3318163) (lf 7969930285327948841008) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 94565516623916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564831) (lf 8053981262) (lf 1564831) (lf 1564831)) (node (lf 909355) (lf 990883187016384526) (lf 909355) (lf 909355)) (lf 98964972404782)) (node (node (lf 12819112095) (lf 7516831790) (lf 12819112095) (lf 12819112095)) (node (lf 15638012101) (lf 124809334849548) (lf 15638012101) (lf 15638012101)) (node (lf 8389566517) (lf 7969849205141493235732) (lf 8389566517) (lf 8389566517)) (lf 86866653331484))) (node (node (node (lf 57349) (lf 119854284357660) (lf 57349) (lf 57349)) (node (lf 33538124849165) (lf 102262903357494) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007206597) (lf 1044959920468590648) (lf 134705007206597) (lf 134705007206597)) (node (lf 3457325) (lf 7674638258362913259556) (lf 3457325) (lf 3457325))) (node (node (lf 3288473615) (lf 86869472296990) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 102262903701562) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 827491) (lf 7231916387398939181068) (lf 827491) (lf 827491)) (node (lf 3457387) (lf 8560262128882793775160) (lf 3457387) (lf 3457387))) (node (node (lf 3825410069) (lf 963864885774172204) (lf 3825410069) (lf 3825410069)) (node (lf 13624729795) (lf 116556554862676) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 7674701296663068655630) (lf 1941613) (lf 1941613)) (lf 98964972896308)) (node (node (lf 2617548835) (lf 119854821228590) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531337228) (lf 124809334865934) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66528305946681) (lf 990879889018322966) (lf 66528305946681) (lf 66528305946681)) (lf 94566053412892))) (node (node (node (lf 1384581) (lf 774706004842872862) (lf 1384581) (lf 1384581)) (node (lf 26941189349391) (lf 116554944118838) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441748119) (lf 1022435875957178438) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277113) (lf 792724797909237798) (lf 3277113) (lf 3277113))) (node (node (lf 14027202705) (lf 86868935606302) (lf 14027202705) (lf 14027202705)) (node (lf 94300641405253634983526424) (lf 963882478497087564) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 131407277777095) (lf 5903624714399380570126) (lf 131407277777095) (lf 131407277777095)) (node (lf 3449251) (lf 8560226103384309628990) (lf 3449251) (lf 3449251))) (node (node (lf 14698143891) (lf 954862082686615598) (lf 14698143891) (lf 14698143891)) (node (lf 954873085387358340) (lf 1035945570361720918) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927759) (lf 6493974571253223391252) (lf 7449927759) (lf 7449927759)) (lf 117656804573262)) (node (node (lf 810740302977712260) (lf 963869282075590708) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707854107422429315212) (lf 1022425977131155478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023615) (lf 1044917583901851670) (lf 2023615) (lf 2023615)) (lf 98964099989532)))) (node (node (node (node (lf 1335429) (lf 112156897542172) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 98964100202548) (lf 3825541157) (lf 3825541157)) (node (lf 1728595) (lf 1022418281489170468) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 990888685782564896) (lf 3244303) (lf 3244303))) (node (node (lf 1155085) (lf 810734802667208734) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 8053981238) (lf 3691421747) (lf 3691421747)) (node (lf 119311441764505) (lf 666609714691473420) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293511) (lf 855780690384879664) (lf 3293511) (lf 3293511))) (node (node (lf 83418980732527781374738436) (lf 7896017206044386557996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661785629) (lf 119853479051342) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642313) (lf 720654009731645454) (lf 66528037642313) (lf 66528037642313)) (lf 9060614172)) (node (node (lf 18144022421519) (lf 1035930175722176558) (lf 18144022421519) (lf 18144022421519)) (node (lf 5436416069) (lf 1022395190134030348) (lf 5436416069) (lf 5436416069)) (node (lf 2023603) (lf 7674638249566820237332) (lf 2023603) (lf 2023603)) (lf 126452897726564))) (node (node (node (lf 1220741) (lf 1035944469373550620) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 98963563511860) (lf 3154485291) (lf 3154485291)) (node (lf 12544308436063486623812) (lf 124806381404208) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522845) (lf 990896382364074016) (lf 3522845) (lf 3522845))) (node (node (lf 81604190059559036492267526) (lf 837756399626174494) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 954865382295502906) (lf 64324987297813) (lf 64324987297813)) (node (lf 745551) (lf 7674566187574735667212) (lf 745551) (lf 745551)) (node (lf 3375461) (lf 855785088431390776) (lf 3375461) (lf 3375461))) (node (node (lf 118207768879251) (lf 837764096207568940) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564857) (lf 963886875201421396) (lf 1564857) (lf 1564857)) (node (lf 109412288176133264657432618) (lf 7674638246268285353998) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 8926117934)) (node (node (lf 12819095703) (lf 116554944118830) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 1022405085873045518) (lf 1663051) (lf 1663051)) (node (lf 16443416757) (lf 7674737328758622568468) (lf 16443416757) (lf 16443416757)) (lf 86868935032860))) (node (node (node (lf 335889) (lf 7517011996) (lf 335889) (lf 335889)) (node (lf 97318390292621) (lf 112156897542198) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117540287063797563540) (lf 124809065988156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3457327) (lf 990893084097576996) (lf 3457327) (lf 3457327))) (node (node (lf 5435957261) (lf 954849989938020382) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 102262635364410) (lf 34638441930791) (lf 34638441930791)) (node (lf 1892579) (lf 7674674273965792755724) (lf 1892579) (lf 1892579)) (node (lf 3441009) (lf 972881979022753852) (lf 3441009) (lf 3441009))) (node (node (lf 5973155865) (lf 1035922479141126188) (lf 5973155865) (lf 5973155865)) (node (lf 46734412161093) (lf 116556554960980) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584194605) (lf 7305793436785970806798) (lf 7584194605) (lf 7584194605)) (lf 8926298166)) (node (node (lf 11476983971) (lf 8053882926) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301381) (lf 1022407285298987028) (lf 121510062301381) (lf 121510062301381)) (node (lf 13872496543863466033208) (lf 7305658333195195957270) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 117653515911196))) (node (node (node (lf 1646737) (lf 86865042849822) (lf 1646737) (lf 1646737)) (node (lf 25841409253391) (lf 116556554731574) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108004270019068102) (lf 1022435876628267088) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3440955) (lf 7674674288259443916838) (lf 3440955) (lf 3440955))) (node (node (lf 3422724115) (lf 1035914783767707678) (lf 3422724115) (lf 3422724115)) (node (lf 12416622745) (lf 112158239916108) (lf 12416622745) (lf 12416622745)) (node (lf 9076870068535266394310) (lf 7010429358823966933006) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375485) (lf 8560181070686570725444) (lf 3375485) (lf 3375485))) (node (node (lf 14698373267) (lf 1035926877187244078) (lf 14698373267) (lf 14698373267)) (node (lf 98530627489893313900199942) (lf 1035947767908565082) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722499121) (lf 7231844334202947633172) (lf 62129722499121) (lf 62129722499121)) (lf 126452897726542)) (node (node (lf 56628540153895) (lf 98964100005940) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535523106831) (lf 1044959918186889238) (lf 44535523106831) (lf 44535523106831)) (node (lf 3416479) (lf 8560226081394077073430) (lf 3416479) (lf 3416479)) (lf 5234933788))))) (node (node (node (node (node (lf 155655) (lf 8053506076) (lf 155655) (lf 155655)) (node (lf 92370185240710) (lf 837768494790950964) (lf 92370185240710) (lf 92370185240710)) (node (lf 5436465229) (lf 124805307662368) (lf 5436465229) (lf 5436465229)) (node (lf 3227913) (lf 8560027928508030550048) (lf 3227913) (lf 3227913))) (node (node (lf 1138699) (lf 86868129857566) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 1035947767908483126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1108003719927611542) (lf 1044959922616074328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3350935) (lf 972868784883204134) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 810742494416715820) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751533025091626) (lf 963886874261880910) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 66527500755045) (lf 6493929531958414721038) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506557) (lf 990910679236673616) (lf 3506557) (lf 3506557))) (node (node (lf 119859250970762) (lf 5234933806) (lf 119859250970762) (lf 119859250970762)) (node (lf 127008023060679) (lf 119855089844314) (lf 127008023060679) (lf 127008023060679)) (node (lf 958515) (lf 6493992585651732906004) (lf 958515) (lf 958515)) (lf 9060679758))) (node (node (node (lf 1335435) (lf 116553870327836) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 954862085102796852) (lf 11342766245) (lf 11342766245)) (node (lf 14698586323) (lf 972867686110003236) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 990893083829141536) (lf 3227925) (lf 3227925))) (node (node (lf 81000833945388945089052676) (lf 981871586225602590) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170915) (lf 918836586081779770) (lf 12148170915) (lf 12148170915)) (node (lf 119311240331416) (lf 990873291277369356) (lf 119311240331416) (lf 119311240331416)) (node (lf 3490133) (lf 120958090706992) (lf 3490133) (lf 3490133))) (node (node (lf 810731505810817156) (lf 837764092583657516) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576148527) (lf 126450683117646) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638249640) (lf 990879888481452046) (lf 15638249640) (lf 15638249640)) (lf 86870345089054)) (node (node (lf 4228128799) (lf 954875276826345518) (lf 4228128799) (lf 4228128799)) (node (lf 7047159881) (lf 1022408384273760268) (lf 7047159881) (lf 7047159881)) (node (lf 2007157) (lf 855765297222090772) (lf 2007157) (lf 2007157)) (lf 126452763590758))) (node (node (node (lf 188423) (lf 117654455762972) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 1035926878664048692) (lf 11611234443) (lf 11611234443)) (node (lf 119311307530389) (lf 1022435874480783408) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195173) (lf 7969930276531855818784) (lf 3195173) (lf 3195173))) (node (node (lf 711647915559436422) (lf 7896125284738862252062) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 99517816152213) (lf 963872582892437562) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619407) (lf 7231862344203410636812) (lf 6107619407) (lf 6107619407)) (node (lf 3408231) (lf 7674701319752812838968) (lf 3408231) (lf 3408231))) (node (node (lf 963857191877664902) (lf 918828890305691692) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1515681) (lf 8486484175180238897236) (lf 1515681) (lf 1515681)) (node (lf 1958115) (lf 8560117990604973473806) (lf 1958115) (lf 1958115)) (lf 8053440517)) (node (node (lf 2214846481) (lf 981902372551442478) (lf 2214846481) (lf 2214846481)) (node (lf 13758980235) (lf 124804099702798) (lf 13758980235) (lf 13758980235)) (node (lf 8121147447) (lf 6493974572352735019030) (lf 8121147447) (lf 8121147447)) (lf 837764092583575580))) (node (node (node (lf 79791760605869320014184452) (lf 8053981212) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 792728653582860428) (lf 119852807864374) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 1044959920871243838) (lf 1761367) (lf 1761367)) (node (lf 3424565) (lf 120957285400612) (lf 3424565) (lf 3424565))) (node (node (lf 10805715087) (lf 963857189729648670) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407757334) (lf 112156897558604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 107598678076773038304280612) (lf 1044912086343712780) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391859) (lf 972891874627551292) (lf 3391859) (lf 3391859))) (node (node (lf 10805780629) (lf 1035922480349102124) (lf 10805780629) (lf 10805780629)) (node (lf 97926681115941660810297348) (lf 981902374833176662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389500973) (lf 5903633724897170210836) (lf 8389500973) (lf 8389500973)) (lf 102263507681338)) (node (node (lf 55528894341157) (lf 8053981230) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 936830092997951508) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007675) (lf 828744798835245078) (lf 1007675) (lf 1007675)) (lf 8321875996)))) (node (node (node (node (lf 286731) (lf 981886979388424220) (lf 286731) (lf 286731)) (node (lf 126455045701766) (lf 918833287546896436) (lf 126455045701766) (lf 126455045701766)) (node (lf 7583965201) (lf 936836690067718176) (lf 7583965201) (lf 7583965201)) (node (lf 3178765) (lf 8560036935707285307424) (lf 3178765) (lf 3178765))) (node (node (lf 9597722763) (lf 86869740470302) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 126450683117622) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120901719) (lf 6124958620587021942796) (lf 8120901719) (lf 8120901719)) (node (lf 3227973) (lf 7969930279830390702118) (lf 3227973) (lf 3227973))) (node (node (lf 1466515) (lf 94565516558380) (lf 1466515) (lf 1466515)) (node (lf 104466155454634) (lf 116556286296142) (lf 104466155454634) (lf 104466155454634)) (node (lf 62129454243913) (lf 7674521152677973508110) (lf 62129454243913) (lf 62129454243913)) (lf 9060073500)) (node (node (lf 33537319477269) (lf 7516635182) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466154191170060422) (lf 8322416740) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 111830139851395718072385586) (lf 6494001592850987663380) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1035945568885194759))) (node (node (node (lf 1597603) (lf 126450682937372) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 963869284357554228) (lf 11879653541) (lf 11879653541)) (node (lf 14430134467) (lf 1022413883576811558) (lf 14430134467) (lf 14430134467)) (node (lf 3211543) (lf 891800691847692320) (lf 3211543) (lf 3211543))) (node (node (lf 774698310208405636) (lf 86869472100382) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 837768498751226002) (lf 963872580610670650) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832853195) (lf 7674521151578461880332) (lf 14832853195) (lf 14832853195)) (node (lf 3359067) (lf 7674728336952530599984) (lf 3359067) (lf 3359067))) (node (node (lf 954862087250813060) (lf 963864884029079596) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1432179319744348190) (lf 126451354222670) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 893027) (lf 7305658328797149446158) (lf 893027) (lf 893027)) (lf 94566926385196)) (node (node (lf 4228112399) (lf 117653516173358) (lf 4228112399) (lf 4228112399)) (node (lf 15638012103) (lf 1022425976460066828) (lf 15638012103) (lf 15638012103)) (node (lf 8121131061) (lf 1044916484390223892) (lf 8121131061) (lf 8121131061)) (lf 8926494840))) (node (node (node (lf 1237127) (lf 117656066375708) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 918836583665713206) (lf 33538393350181) (lf 33538393350181)) (node (lf 134704738771141) (lf 1022424879901212728) (lf 134704738771141) (lf 134704738771141)) (node (lf 3227943) (lf 1044956070567280672) (lf 3227943) (lf 3227943))) (node (node (lf 1187857) (lf 963857187447881758) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 1035930175722520634) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973352481) (lf 7010510422517748121612) (lf 5973352481) (lf 5973352481)) (node (lf 3309929) (lf 7969930289725995352120) (lf 3309929) (lf 3309929))) (node (node (lf 2214797335) (lf 94566322126892) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 1035944469373681748) (lf 4765294659) (lf 4765294659)) (node (lf 1859755) (lf 120955809005582) (lf 1859755) (lf 1859755)) (lf 98964972421172)) (node (node (lf 10805829785) (lf 117656066375726) (lf 10805829785) (lf 10805829785)) (node (lf 44535388872717) (lf 936826794463068174) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023655) (lf 7231844335302459260950) (lf 2023655) (lf 2023655)) (lf 981879282806915100))) (node (node (node (lf 1646727) (lf 774706000950558750) (lf 1646727) (lf 1646727)) (node (lf 1062944631225090188) (lf 8053702710) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 124809335308356) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522871) (lf 8560226089090658467876) (lf 3522871) (lf 3522871))) (node (node (lf 11879456909) (lf 981871588239163422) (lf 11879456909) (lf 11879456909)) (node (lf 66524279136297) (lf 954875279510765644) (lf 66524279136297) (lf 66524279136297)) (node (lf 108203214782563847118798918) (lf 8560226075896518934540) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375481) (lf 127558113624124) (lf 3375481) (lf 3375481))) (node (node (lf 14563942553) (lf 98959670804526) (lf 14563942553) (lf 14563942553)) (node (lf 117111747322053) (lf 117656066490454) (lf 117111747322053) (lf 117111747322053)) (node (lf 7584211047) (lf 8559964871516177481748) (lf 7584211047) (lf 7584211047)) (lf 102263507877946)) (node (node (lf 99517413531813) (lf 918833285130797108) (lf 99517413531813) (lf 99517413531813)) (node (lf 8117504253868195217548) (lf 1022405086409916438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1711436586065690684) (lf 936831191234347030) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 98962757812252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155421147164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 98962758025268) (lf 3825541159) (lf 3825541159)) (node (lf 14027423888) (lf 1044959918857977888) (lf 14027423888) (lf 14027423888)) (node (lf 3293453) (lf 7231916398394055458848) (lf 3293453) (lf 3293453))) (node (node (lf 11476787339) (lf 8486313008707584557086) (lf 11476787339) (lf 11476787339)) (node (lf 11879686289) (lf 126451354222646) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 5903624713299868942348) (lf 8120901657) (lf 8120901657)) (node (lf 3162439) (lf 828759092486406192) (lf 3162439) (lf 3162439))) (node (node (lf 46731190542357) (lf 6862999537914772619308) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064438813) (lf 117655261069390) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129454227529) (lf 6125039686479826386958) (lf 62129454227529) (lf 62129454227529)) (lf 9060515868)) (node (node (lf 1279055281669775372) (lf 102259816349742) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 5436416071) (lf 126452159676518) (lf 5436416071) (lf 5436416071)) (node (lf 2007219) (lf 6789194534027151147028) (lf 2007219) (lf 2007219)) (lf 117656804884566))) (node (node (node (lf 303109) (lf 963886874261880860) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 981883682330198068) (lf 15637815465) (lf 15637815465)) (node (lf 1744981) (lf 1022435873809694758) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 1044923081459990560) (lf 3326231) (lf 3326231))) (node (node (lf 25840603766799) (lf 7896044219945569435678) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638464533) (lf 102262635085882) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832845004) (lf 720652910220017676) (lf 14832845004) (lf 14832845004)) (node (lf 3408225) (lf 990906279042613296) (lf 3408225) (lf 3408225))) (node (node (lf 84023517438318590189256710) (lf 94566321930284) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325087) (lf 8322416718) (lf 12819325087) (lf 12819325087)) (node (lf 811083) (lf 8560036925811680657422) (lf 811083) (lf 811083)) (lf 3624255493)) (node (node (lf 88521357582479) (lf 8053702702) (lf 88521357582479) (lf 88521357582479)) (node (lf 14564335817) (lf 1044959917515800588) (lf 14564335817) (lf 14564335817)) (node (lf 7852564565) (lf 990896381558767636) (lf 7852564565) (lf 7852564565)) (lf 963857187447488540))) (node (node (node (lf 139271) (lf 119854821228572) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651620) (lf 112155421147190) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510330671253) (lf 124807723647036) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522861) (lf 7969786163542802956324) (lf 3522861) (lf 3522861))) (node (node (lf 5435957263) (lf 86869740732446) (lf 5435957263) (lf 5435957263)) (node (lf 1098977826827436180) (lf 1035930176393625658) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 843875) (lf 7674638245168773726220) (lf 843875) (lf 843875)) (node (lf 3285391) (lf 1044956072177893432) (lf 3285391) (lf 3285391))) (node (node (lf 5972893717) (lf 963864886311043116) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 1035944470044786772) (lf 14161600707) (lf 14161600707)) (node (lf 7584194661) (lf 7969849201842958352398) (lf 7584194661) (lf 7584194661)) (lf 98964972961844)) (node (node (lf 11208532131) (lf 119855089664046) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 1044959917650018318) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500640313) (lf 8560009908611962896406) (lf 66527500640313) (lf 66527500640313)) (lf 94566321848348))) (node (node (node (lf 1646725) (lf 774706005379743774) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 1035944469373550646) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804250415303) (lf 124809335324742) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309881) (lf 990888686185218086) (lf 3309881) (lf 3309881))) (node (node (lf 7674638256168252850316) (lf 86869472477214) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11511308765289750265880) (lf 963882478765523020) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135805324288199) (lf 6124985643284297842702) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473785) (lf 8560262132181328658494) (lf 3473785) (lf 3473785))) (node (node (lf 12550660235) (lf 963869282075574318) (lf 12550660235) (lf 12550660235)) (node (lf 954875284410613892) (lf 117655798153302) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449927727) (lf 6789122476433113088020) (lf 7449927727) (lf 7449927727)) (lf 8926298190)) (node (node (lf 810742502000967812) (lf 98962757828660) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898083468) (lf 1022435872735952918) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958079) (lf 7674701301061115166742) (lf 1958079) (lf 1958079)) (lf 98964368424988)))) (node (node (node (node (lf 1597573) (lf 1035940071326973980) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 98964368638004) (lf 7046766629) (lf 7046766629)) (node (lf 5839167571) (lf 124805576097828) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 8560081971703559094304) (lf 3260687) (lf 3260687))) (node (node (lf 24740957921293) (lf 837756396002263070) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959857203) (lf 8322416694) (lf 3959857203) (lf 3959857203)) (node (lf 119311374647496) (lf 7010429357724455305228) (lf 119311374647496) (lf 119311374647496)) (node (lf 3342663) (lf 882802288551755824) (lf 3342663) (lf 3342663))) (node (node (lf 83418980840614172431630340) (lf 8043591158634331406380) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570810925) (lf 1035947767908483150) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642281) (lf 7010483402019495477262) (lf 66528037642281) (lf 66528037642281)) (lf 9060679708)) (node (node (lf 34636831121431) (lf 102262098051118) (lf 34636831121431) (lf 34636831121431)) (node (lf 5973286981) (lf 1022398488668962828) (lf 5973286981) (lf 5973286981)) (node (lf 1859795) (lf 7674674278363839266836) (lf 1859795) (lf 1859795)) (lf 8926396516))) (node (node (node (lf 1351813) (lf 116555749425180) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 98964100382772) (lf 3959791659) (lf 3959791659)) (node (lf 12544308436063486623764) (lf 1022424879364341808) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211553) (lf 8560145022098342395936) (lf 3211553) (lf 3211553))) (node (node (lf 81605370651179753903570950) (lf 837756400163045406) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93091568025198314593337380) (lf 954865383100809274) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 745503) (lf 7969714092754625363980) (lf 745503) (lf 745503)) (node (lf 3391845) (lf 936849882932019256) (lf 3391845) (lf 3391845))) (node (node (lf 118208171548823) (lf 837764096744439852) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564849) (lf 8486466160781729382484) (lf 1564849) (lf 1564849)) (node (lf 1958125) (lf 990888684574605326) (lf 1958125) (lf 1958125)) (lf 8926298158)) (node (node (lf 12819095695) (lf 1035944469373550638) (lf 12819095695) (lf 12819095695)) (node (lf 5302231115) (lf 1022407284896333838) (lf 5302231115) (lf 5302231115)) (node (lf 16443408564) (lf 7969930269934786052116) (lf 16443408564) (lf 16443408564)) (lf 86869471903772))) (node (node (node (lf 598033) (lf 8053882908) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 112157702848566) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 15235514428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211569) (lf 8560118002699601379364) (lf 3211569) (lf 3211569))) (node (node (lf 3288604689) (lf 954849990474891294) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930775) (lf 102262903799866) (lf 34638441930775) (lf 34638441930775)) (node (lf 1859779) (lf 855760899175579660) (lf 1859779) (lf 1859779)) (node (lf 3457393) (lf 120959030247484) (lf 3457393) (lf 3457393))) (node (node (lf 10268893333) (lf 94565517000748) (lf 10268893333) (lf 10268893333)) (node (lf 55531042054213) (lf 116556555026516) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389501029) (lf 7674728318260832927758) (lf 8389501029) (lf 8389501029)) (lf 8926396470)) (node (node (lf 12013854883) (lf 8322318382) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 1022418280415428628) (lf 114912724033677) (lf 114912724033677)) (node (lf 113643491687329514818043960) (lf 7674593214670058078230) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 119852807602204))) (node (node (node (lf 1384601) (lf 837756396002197534) (lf 1384601) (lf 1384601)) (node (lf 34637770743823) (lf 1035945568885194806) (lf 34637770743823) (lf 34637770743823)) (node (lf 972895731106496662) (lf 124809335406672) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3473723) (lf 990893084231794726) (lf 3473723) (lf 3473723))) (node (node (lf 5570207763) (lf 1035914784036143134) (lf 5570207763) (lf 5570207763)) (node (lf 101716906541208) (lf 1035940071998275660) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076870068535266394278) (lf 7674512145478718750734) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391869) (lf 7969930296323065118788) (lf 3391869) (lf 3391869))) (node (node (lf 14698373259) (lf 98963563118638) (lf 14698373259) (lf 14698373259)) (node (lf 98531217785703672605851654) (lf 119854284439642) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454063665) (lf 7674566191972782178324) (lf 62129454063665) (lf 62129454063665)) (lf 8926396494)) (node (node (lf 56628540203047) (lf 98964368441396) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465167) (lf 1022407286104293408) (lf 5436465167) (lf 5436465167)) (node (lf 3514795) (lf 1044956069896192022) (lf 3514795) (lf 3514795)) (lf 117653515976732))))))
set_option maxRecDepth 524288 in
private def p24191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be624785d88deb090418546f386a20e3a376c6d30d8d1bae28385d8891b12342ec46e580823cd2370c03b1e3d0dee2e4837a8dbf179c78646d7808e3df2232c5e708c91b3e2b98f4e8d8b0c9c7a646bf82d23c82183c5e7060d139626a84e4823700d408d44ef89ae13ba0f5c03703d507a601b81e886cb00e41b2436380720d8a1b3c03906cd02a601980a8814b00cc05240a78066029a09cc047027104de02381368277011c09d4135808e04d208fc035023d02f602280bc8183011406040bf808a02fa062c0450189030e02280c284070124101420180920802090c035024108160248204823b00d408e45278bce149a1bfc04b06fd0e06025838086fb012c1be438380960e0a278c4d709e11aee38086be8c171c2c305469b8e161b12348c6d70d21194636b86508c931b5c32446158dae185230fc6d70c3d1a3e36b869a802f1bb400b46898dda1a3a327c6ed0c9d18c637686308c4f1bb4313466f8d1219ba32bc6890cad18f6344863c8d4f1aec353463b8d7618ea29ec6e10a791ad637086de8d4b1bd437946678dea199a34ac6f50d491a1e34386948d5b1a1c356469f8d0e1a7a346c6b50d9d198e35a86628ca71ad4329464b8d6a192a342c6fb0d19193637c86848c1b1be4326458f8dd6163a305c6e50b1d019e30680668c0b182c03346038c0a019a2fdc60300cd005e2fd80169ec315bc26b8f608607179c181430b8bce0c2a182c5e706090c262f383088bdf178c2f744ab8bca12aa273c4d509cd13a626a84e89f33014c7cc4f8d89be3e327bdc04f1ef53dbe0268f6e9ea701447a94fa5844e081a7a2c0531e89052602781489e73089c79c4f2b807a3caa794c22d1e513cbe01e8f2e9f4708e478e420b80a2082a107c051041d0e3e029838e871b014c1c6438b80a60e2a1c8c05307210836028820c83e700fc0f940b3807602ca058c03b0161078627081e086b3137c1ac412d807a04b2094c03d0251049e01e81268193013406440cd809a0332280c4dd0a0105160278144828f013c0a340cb809a032a063c04d018d02d601d80b4825700f40954143809e050a097c03d025d13fe26e84fe89fb137427e41f1807e07c20fcc03f03f107d601f81f483ef00fc0fb437380820dca1b8c04106e10dde020837686eb01041ba4f0f8bc63c3a7cbc5e31f2d082602882089f430e3c26f83570b493e7e2a7824b049216947cec42f086200c27cdce751d2e0b846f14f9986aa0e327cbc5e50bce2b327cac56303ce095a7c9c4e10a9e07d41354f9189aa135c5c64f8f884a11827c6c3ad07660d627c5c0210046060a33cc5e30cf11bfe26b85770b963e2a35bc4d10d6e1bfa7c5c1ff09e1196e32d82829e2b16c42af85eb8bc617aa32ac6e10ca917b62f185ec9e1b09047864ed99db23b82351c6e10d453b662718ed88cf33c5433c4f89855e1692361c5e704820c9c1814669857e1b0c37086689f0f197433f46598e1619627c2c21318753e0e37086c28c0f1bb430380668d831b0437a87029f0311e40e0462d8df218b2373c7010dce163a7bccf790c613dfe35586258df61892310c6630d6a18827bec0fb026d3dee0b281428cd71bd433546e98dea1ba42c746658e02199230cc6f90c313de637686409eef1b2c33f46118df618420c3c171010906160c380250309119611f8319060d117622e859508c93dd615682ab078d1aa637a86a88d071a2434146cb8dc21b2a7b9c5e705420ca41814f71882e1bf235bc7010d6d3dbe07480c686f70dec2774db79b6e063c71e4f6d876a0212321c6430c13182403346738dda19ca33bc6b50ced1b5627d85288a7b1b5429e4a278b66289a2fec5fd0dfd3dae20485848d5f1c2c35746b980fa02040e945ff8bfe1ae20a4c1090291128617582890695127e24f8081094110ae214842b00613da619b85f89e8f3d1c32c44858db2161223fc4850b3611fa368c2370a5113ce26b84f28413137427082088c031804368853c8be317c47b3c53d0dfa1c2c3684f65813605f41e48030878f0f1c1e180309ec700b40c14f618a0a13c27afc4df09c200c27aec7050d431b843504f5b8aba10241df80a307a53d662c18f578dfe1c0436d4f558ad63cc27a9c1df041d3d4614585848cb7196c364c6f50d913d3e11e828b05051b4e369853c9e9b0904150830a9e9715642f4c5e30bd13d2621684869e8f1c2c37e465d8dc21972103c051040d182636b86089e8b0d441c642d9807e089c0eb81f4859f0b3c2cb82d89e87014411482069e83189437d863e820b041c08285a49e7f0a941874f3d8b3a168c23e4f3b9e7638441128e1e9e7708841118e289e5313ec1d78f289e73075c0f94f37859e08cc2944f3585a616f41ba4f339e66390c1ce8e4a9e670e941d08e409e6309142a94f2980a23ca2797c103024d3cb611082f29e57040c0b481269e53082c017838e9e4f0eac20c4f2580a60ebc0424f2389ba173c2d24f2182060b240934f1f815e02c42b582689e3b0ee429540af807602ba323c6fb0c8d3c661138f189e370cec1a18e9c9e3301440eb820a9e2f0144114820c80030044002800100ce0df430186978df21a5a78ac6010dfa17c2789c17502f200c220bc70b0cf11046208807d082d3c4615282d69e1f16d42b3831f0bd519ee380867a9e1b0a7c18146d38e021b4a293c2a10611149629280830a4d) (q (ReplayFast.packedGroup 6 0x28f4521c5071485445e0af9116a24b13848925143804a02c28a0c4e3181544fe0a78136967b137459f8507167944f62cc859f09ba137c1c68482a2772184283885ca27331fc2678c848a7714ec255513789c244d611981f4a267137c22483749f2701c403d80f101ea3e4a148c279052144c61ee83b106e544be1708beea24300f4890486790be219c2828862a0cf0edc833512d876203c41ef841aa2572ed40c68beaa13303c484c51299f6a0a3a893c0f10825449611881f4a247054c10c90a8a243040c0488f5ea23f113481e511d8e0a1bf435a84170a62160288dc0f508311b561d786d4a233181433b8f2ca0ef059483b51178202049a36ac22d0da94456115820aa22704040af8144a22303bc057510f850239d2886c2ab04920c3a885c167024d3f262808fc909f92696206840b134944262b5826ea20f05ac79750cf8b56433a882c0ef01ea0fc2881c5d31f3d43ae26e85d32055439e23083e708bd40ae212902a86f7135c1bd47df8fc6439c3ef90eb09761f72880c5c5091e43fe2f490fd9f7e176287dc6a521e713bc2ec8379091211f2875c7e521e61f84286856f0fb643343f38559081643aa879c5d121e543e60158206a1ef43742c050f58b9e43ce19986629f8715c426b850d1f8543c634d86fca1df1c1435a8580a1db01e40a150eb8b0243a67ab85e8a1cf1f6c0bd84c50f614396216847ca1c714542ec50cba196139a870c6130149437e2ec8fc109dd437635286dca1b70a7430550d9847e0c0a866d0cd0fcd435e134826f052e02c286ac36d06b1434e2ac85eea1a30a9478882d102d204a235dc6bb0db5433e28a84e4a19b16a43f250cb8d761bc2371c6570dc54326138826d03da091c01850c7863617ba862c5b5062a17aa861c5590b6a17a2366c5b30bd119be37f81ff0d9a19bc174413d8056009409e9048a1830a04100410d828a042e086810b0b4942fe21d90bd81f6047a1fbc53f0a920fc21f7c3f70a860fba1f5c3eb07b6154a85dc11b21730bcc85bc6770c5542d60cd9060a1670b8c2768202a16318b409a90af8336031a856c03301ba17ea855c4f708ee0e3a854c0d90066011c07d86030c4a4292853c5450aa20fca7b6c16d01ce3db2852c18d023907960f28366a1471a7c31b50a188760d3c1b146638af617e2148c6050cc60a4284fc52b213b01fc252509b81ea106a84cc3e30835425e0788418a12b04d400982009efb0f147be50938b22166c22f50918a7e15241f949c782de12924d8c9c7097613044d849c7938e12f44d7508f810601ec20c508d82123dea7acc5591eb1422e1cd860687cb0f5c1f28552a113055c07d846f0271421e02d805d0bae0bd2222c445089e1692842c2a905fd420e15382fea103043c2d2507f805a0e2a83ec0fb023941ee0ed81f48c2f0b1c093406380c6017c03281e90c9618ac30b907982360034052507180c6017c007801320e141de23c8144a0eb13dc2945073820604a2838c0a5205e0472837c091016141b604c8182a0d7046c8198136a0d3113409450678832419603c84a4a0c7113c1ba5061811e039406340938126417e07880b0a0bb08bc0fa4f599eb217a282dc23103e541660ea820320af13ac2944f6d80823db282ac42d09013b9e77384cd1c65414e30586eea0a303540698e18a09f038406b8d18a09b31d461b84ed190d412e7df85eca0933e7424050478b3a168c24046f387521bca822c1d503d1410e13081f2a0832fb415d8c2ca07f0c8c2b385eea07b05ac097503b8916046481cc41f087d40de0b08146a06b039c06550338c4a18ba160c667058140c608c82c08ac316a42f644e98ac213a2817c6150c5140b655a8407154d40ae2de85a4a0530eec296502783ce16e42735025862a1b7a811c5b30bd940862e186e8a03f0cac37a45318a620c2280ec5310bd5406e0f382bea033157c2b3895e89d30d842744a0f941e101c50d4f9f854a3e7c79f50178b6a3d3280ac5d30b49404e0478030a023159c2f4500f8b96171c5c94fc78b6a3f1a12bc5670646095a806c15f0285402e28184fea0130c842da85ec96b716a42d98b5aa00f182c37e46438c860732802c6070c39400e041807f094d40062d48f4c9fff15441364ffd82ca051a7fdc32d0652267a7fccff914960c4c56f4ff986420c6c5024ff7845608327fac07b00fe074a490c92106420c744b5492194960c8c4904ff380fa0dca7f8c36d08b53fbe03c841a9fdb0a941694feb8ba217e27f4c33f0bf13f9e0b081429fcb189430148ad915a13145364fe380f2129a7f0c3331fb13f7e122830e9fbb0a942d24fdb8abe16c42f44097812e03327ecc2451e7d3f5e124824b08553f5604980ae9fa718ec0cb4fd1804e0aba7e7c35107153f362bd85cf075a0eec27e4fcb8af6173c28084fd045a14b27e4c22d040d3f1e19085ea9f8b16cc7a6468786c61a1c0334fc386f617647e0c69b0ddd3efe2fe86f08be30efc2f84fbd8212058c0a14fbb82e2129a7dcc5ab0a0e176a7dbc2390a553ed633186049f6702540664fb1820a049a7d7c6050cc60a4a7d6c5670bd53eae09c8fa98c5a17ea7b7c0951edd3e9e08481809efb12cc7a7c42709613d362b285e89e6b090418d85eb1e433dc41834f1f81d6032a2f8c5e304820c6c2f84f0d852e0a54042470b8212050a380c5ad0922176237dc42d0961) (ReplayFast.packedGroup 6 0x6c0158c3d23be3e748d582fea0eb0ebc0a68047006a018400d802b1e4a05c474b90570c6a18cc33b8609210a07d415882f2a0af05bc70981711e5303e409881a1234a04d42338f291f3502de05b8ea49e6f133c75144fb80f20bfa05bcc3d03fa3a843458e9f075e36640a68047026200d403080f9005607d415882a9217e188c314862d0c1a182406790571e6e13ac27d8e751f3604d4102819b016e479a82bc02b03ea0ebc0168c3d0a5213dc8d5843107151a2e1d780250046006c015802d234610ac0fa82a90b7a41d42d241fd9b320534023803500c203e40128023003600ac016905703fa3a940f28e9f076a468c1b98437085607d415885bd023e117c873862907ba334c30484f981ba3a8a0f2c14d006a00ac1a781e5017311bc023806101f2009431186290d2e18b4304837d231a033c05c82cb833647520fed05703fa36640a68047006a01840158c3d077613e474f834f210a17ec34b81f50d160aa41658f3709d60e04851c467093d42160988023003600ac067808502e2081c7cd505787320e5475284f91d3d07f66cc814d006a07f475284f91d3e11c41a783bb008e018407c8023003604e480a863309d61824067808502de384c07091e2a02b04e4372d0a307010b2e15483bb004a008c00d802b23b20b2c2948f9d20291a2e15483bb0b7a0b4c87591de89f30eec015802d234607d415484f90dc907f60a680f9005600b4844862f0c4a07f474f91a3086e07d4158811e83fb42243178625029a079685f82b103e9041e0a6804700c200941dc83b51d463a7c856868b19a501860308e970422085c87c8e7480cb05bc8c94061a3e2008c00d802b004a041c2158211187a01946cc80611d420ebc8f68e750426394c0fa90752355019609191f480c300ac0848de30422018415886991d4a019474f81f505fe394c040905703c9019610883b50d323a9417f807902da384c2678ea31d4e0f7420d4061820e10dc0848de300ca018410880f9023e188c31690851d3e13e475281fd098a463227cc3b502e213e48ef50eba1d614a2842c1070212378c10891e51d4a05c48ef83bb09f31a64294908521d5041e0838d9923e24784158914f1d4204246f1802d23463a7c8f28ea502e20b361dd84a6820f47c48f082a9042200ac61e8107059a46e42d28e7509f2082a8f2c46f00c242fc21d86230c521a5c34891e4a3ef06cc83051f1805647c28f7c3e71d4d4786108802b23de16fc8a78ea104221a648f08ea4a3eb05a417f51f3833647448ea51e18212378c108802b005a30f40fa8e53042639d410584eb09f204146cc81e523c11a660b882fe83cb0d3c032846f07021a64312868503c947c610891ef9d5208648f451ed89f6082a8a7d1d3229e132c75251eb899e3a8c1d5838aa3d3081c73a51e7819634e28f2c06504220d3c1be838106c613ac20391e38a520ee475141e580ca018485f843b03c947868d18e9ea3bf05c48eec3bb0949476e1f380b0a3b305c41dd84a2a3af03b405851d5818e34e28e9c3471c2507f6108862d0d2e03e4015846f02720e0c27581fd041639d28e8c19d239f04246f151cd886e10ec1b88e9ea397175c8e4c3471d2d471e1cb837ca38b0f3c75384491d3d460e33b8634a2f305348c19178828f06c40a351c3875a0e2a8e0c19b033a418469c51bf821205128dec101028946ee1db84a4a373085c1098e970592394a8dbc0910dc146d60819068a117012c84551b38036008c04251b183b60aba8d7c019004202128d6c105025146ae16582c30b4941e63089078a16f055415a8f2d216e04828d4c3e708920dc28d3c04b069e1a1a8d2c1a1227d468e1da8374a3430a0405e519f87fa02fa8b9c03522e5467601a8157074645ca8cdc1bf0195466604483cf0151465e07280aea32b10942435193807603b40425191876e106a8c7c395069e0df41b186850d311a2e1c9807d0d1642841e680b0a31b11bc09b5177842e45da302c6050cee0bca8c5c6530405462603e807b06ea00bc0fa5187843a0b7c179506982d641a28c2c21303aa07aa8c1d03302393f3e1d48fcea30300e41cf8608a2ff153c2708be1016201ec07781f504d145ee2378bfc989b132c6434c1d812a3d7a5f0c54f22f52f7e5f08c1d189a0aec5ef4bd181a62f428bec39321323e128bdc26f22de09b28bcc0fb026945de16e82f296031414580516789ba28ec51f850d14793e168b38c71073a320260ccc191f0a30b28bac2bb208945ce30486290239451e2a785a109c2164c13682692242451a8b8c6090bae19d417c516f89c241728b6c16b089a129a8b5c0e301aa2f428a3c2d303e9057e0af81010251292626e85d7228d29165248a4497c345ac5f082b317b945ae15a82b7183d45a61f180b09833087c10c8c18a2cf0e941d08c6aa2c34584301516581b203845d851638c0e180c30990798c4a41e28b0c62502412d0e22b83e706ed2cf659e8b42a2bf0f8c208515d806a00e45f15153a2a62eac0c68be0a2a7063c8a9515b804201a40585159859244928abc049008a2f028aac08f0191454e0c88b9e852315fc1484c2f985e312c10a8c3a985f088c10c8c2ea2a331f460984c9182131f626684cb18f9453e0b883ad094d2f96319813697b32f942378bd8a29b059c097514b820604b28a4c50d0a2a216a8a3ca45147e29262828a48a28b))) (q (ReplayFast.packedGroup 6 0x31e0789168817300948e88d3901d6031a05bc04b00c20054754839b0126366401a80010c86384a04fd1cf0096018400a8ea90736024c6cc80350002384c07085fb0c5a03e423891a4800302dc75081091bc6011c00a8ea9013e3a8c1d2816f0126366401a806108e20fec00083b31d3e0d3c1be86970d3e17ec856863701ae334c36b90b51a7100061fd8471008e0184011801b2326021466980cf01ce42b40008d390c3206ac8cf40b78212378c02380151d52027c75183a502de024c030802300360eb48c9808519a6033c07390ad1a72186404481ab07fe02fa04fc3b720e9024e6cc81551d2e054c8e940159b32008c04f801502a6055c70980651d49005604f8093016e394c6cc80f90046006c00a8ea50776019470980b9010a129407284671a72474408b86d7239d045e3178625023a10dc25340b98776018407c802b02ca05c474b82b70236188c30682071cea3e6c82c4015813e0f940498d9900c203e400d802d0172047431186290c1a1a4408b8271079a47bc74f839f230242841b18ea1002a0ebc79286d50a5239d427582030826384c0698477a2aa34e2209c16102da3e6a138cd9901260f9404f802d0172450c08bc06101f2033c078919d1d4502e621b843b1d3e3a9c1da83e706e1027e6cc809307ca334c04f80b9022e3a940ab82710a590b2e1c58ea084e3018407c8393077213e48b9411787ca018407c8023003600b41dd90631d3e04246f1814d023a188c3168117010a1294067846722e60e747519075234a384a08bc14d00c205bc82b8e131d420e5485440b99b3230f405c814d02ae05546f18ea51d2e104c08540b999a6027c0498d9901f2008c00d802d023a02e406780d901ba03447098ea31a720ee483a80851d4a05841658ea1022e09c2165cde30c4618b407c8025215e4632138c023003600b409e838a8173334c04f809301f236641f280b71ca601840128023003600ac0168c3d22e60e4c05c83cd04e20e7c1cc8e9f1d420dc42158117210109c66cc80b71ca6024c669809f01720f341f280f900c245cc1c9811d0c4618b40168ea504e23a7c1b884491d4d09c61c980f9005a30f41ca839d1d423a8c85590750216384c6f18f29234a119c8ef40b987ca03e403091730726047431586770c5218540128023003600b461e80a70022022469c81090222043c6f185a501723a948558ea1072e3a8c075808502e23a5c15b91871d3a06fc06340b981f201848b98393023a00d401680b91d42045e27b838c813f0f9404980b71ca6366401a806101f2008c0168437013e3a940ab843b1d3e3a9c1da8371079a0f7475180dd0746182430186290c22046c05382b701123a5c69c8f6d099e384a04fc437012602dc7298d991d4e0eec04f8de302ca129a04fc14d077600d407c811f1c26036404f811b056e3eec74b409f808e0eec03080f9005a188c314862d0c12027c82b8ea1072a0e5c74f8ea3020f0f741b8409f823e384c25184672349024e05b8d99013e10dc04981091bc6041c08b8ea5023f05bc2534117820e10dc016843b06ea3a7a032c3bb00c9024e08b8437006a018407c8025005a384c0c68cd31d4e042423b8de3008e041c8e0811f1d4a46a474f80931d460e743048633214644fa049c0f107c6024c370411f887647341f38e9e813f02dc7298d99006a018407c8025059604246f1814d013e384c0c68cd31d4e044408791c1023e3a941388ea108ee12541d1839f1d463a7c1ee905e892b0534023803500c203e401686090c6644fc23391ea88ef033c070906f07c63a8a138c0470732463431981cb0c11047e70991c1029a011c01a806101f2009401691a91d3e047c750839504e202c403c80cf0c1218cc2528467227d09c61ca83cd07c6469c0708ea2823f30f40a680f9005a42ac2d2844b094e415c0b8862f1d2e189415b811e813f366416581091bc6053405b8e53006a018461e8111021e13d46698ea7013e46cc06780f31d4609c475284a7094a112c8e284490b4a3a7c23b839d234e3a82138c0f31d46033c0a68047006a018407c83a30c1218a408f82b72391027e6cc80b7059604246f184f519a63a9c0a680471ca600d403080f9005605bc0b68ea51d2e0b3c15b811f0c52192404f81e9208a005473a80b923da3a8205cc3990171027e030809f014618248c083a31d3e3a8c1ee84951421099e133854504e113d60a68e5300c203e401280230056464c07680af02da093474b82b7023e18a4324904523d10b2e8e7810787763a940ab83b51d3e0ebc750834f07723a8c1c9807d01f2009423781070d2e18b48e3918d07fa0b2a05bc0b7239d104e23d91de87cb00ac02580491d4247b473a435d8876129c75241fd88f20e2a05bcd9901f2009461e81fd1d420ebc3458e9f016e0e7c1ce8ea51d4641d4709861b06ba032469c435d829a0e7c752801b01f20e7475183af20ea384c30d8f2520ae18bc61e835d19a60ebc015802d071a13d420981f304be0f921aec08906b9186e0d0839d1d46017c0a680eb01e234e4669808906ba186c31780bf098246921aec18d00be184431280a706ba429283ac16f01e646ca05bcc3d03fa3a843458e9f075e36640a68047006a0184011802b005a02dc855907500f2033c2fd86070c5a184c8428f291c26464c07980e719a63a8c69c9199049a07ca842c0250046) (q (ReplayFast.packedGroup 6 0x6ac68d4d098342069468450a1a112064c84fcd67035633d2844cc8d035632aa7b5c5711ed5421e0ff9058a10b2e64840cb8f0a0e2e521f4c515172d0f661ec83e90aa541fe35a85849953063c0c88ca8a0fb435c048826e87db14fc2a483eca0eb15cc2c14f6380523d8a095c16b02550e260298389006141c607880ae8d371a6c36c409b813602441f95065884212aa831c04f009a070282fc0f52121417679e8f7b090d41662e1856f0a1a13c47e085daa0af179421086e6a0a30a9482881031e22416c1695051854a43440f9807f046204a416943af875e14b2336c241054207fc17282830cba19b2827c55f0b62139a822c3cb0061410e21983c9096140961e28f54a03300bc1ab84f683c307b40f04f738bd63dc47b9500d86360c643e6465b83fe196c7c94fc9847214b27e1c5070dfd3eee2dc85151efd3ee62b5910920ba09b27d2c0270056060a7cac0910165195e18f823d05163c3c7ca86570e113e868628f7120493e4e28286fe9eff0bb42e385da9edb15048a34f4582aa42ea2e4c5c91f853ce60298fa09e6f15048bf413d80e604f2794c14f21513c96080900c9e370eec84f466f8b9619ba27bc57b09ed0f960aa83e49d4f084c8ba4ea182a6429274fc5c31f7112660b284989ceb05bc8dd4be18a823e4a3ecc557219d1b5e2a08be086f715d41bd46d5845e410a362c0d720a11afe071904e8d5b156480c46ab829a1b5a348c5e70d891a2e01e86be8d131f7c3ec4677811e465a331c16720e518de07291548c6b0ecc899462b8b9e198a30dc3a91e8913e601f8f3889ef173c7e4437585520dd227aca9f15be0c9c4f44187846a061a275c22f03e1128e11b852c893311ec0a240b581e202d224ac3b50a5111de015814481830044060436380721a24303800b06c5104e07780ae87fb41c403143e5856e04821eec53f0a9609a21c1c09b0132154a083c0f1020d0dd6153803083af075c7d2437182fa00c21aec3bf07a10b2e7ab8584850b0eac1c6427180fa419212fc5730509089e2bd89b2822f045c1f641fd89be0dd20f2c5910b3a0b4a0e3c0ed015f024405741178ad602bc1f740eb81f645e205cc14d20f9005601681fc8003473c00a80010106119c03f80b9094a3a92062c111210102e600a84670002020c016846f059501860448116802b03e405c8e9702a2000403d80151c2601fc0e9819b026e18cc30f86350cee194c0e38d390106018401681031b3206d474e82df05e60adc72982271cea4304140800f018a081420080ea838f0054709800102db01fc03d811d8366074a08bc0d1014d02e600a8e131e3600041158e750462394c0ea82391d52020c030802d05c602e431a8653040642cc075c4eb071a3a8205cc0f9027205340818d98813f097c2a94015808e000403d8061004a00b40a78111021e040c6cc8035013e3a8c07080150c1218cc8f986d6813f040c6cc814f01f2009405c8117227e18bc312811d086e03ac04f8e9e81d710dc000807f01060d7204fc001010600b41c183708127075410040018206000200dc3ad010900561c983a5072e3aa47508c3d073a0e8c74f8ea520c642ac2d240018212005475480011d4a0e9c0498d9900c203e46f180470036027c74f843b22e611b408e86230c5a0e9c0f286d70bae071c8e98e96813f006c6f180011d4a024c6cc80f901d6027c709816d023a133c3118ea30c5a02e436b416d82da0ec479b416d9d4e00b48e683dd1e6d03ae016846708de3a841d4838a813f009404f8cd301da09c204fc0eb1d420ea400d8de3008e005475480011d4a0e9c0498d99006a018407c802d07ca3a5c0b691b3019e039c30191731a72184404f43e59d420ea41d380f9005a175c0f2843706e90e0e1ee8ea683cb04747bf849881d7006c6f18047002a3aa40008ea5074e024c6cc806101f2009401680eb03ca4224317862d0c4a047475391db19a642b475183b107ba47320f2c02b040e07921b3ce9d05be3a5a0f2cde31cea3e6c1718f1a81d70e9c01a806101f200b403e80cf01da039c845917319a634e4309809fa39a02241e680a68037378c02380151d52000475283a70126366401a80610056006c750846f01d6384c0f28e9f013e033c07380f30bf634e4751869707fa0e0c27691e883cb0004752846f002a3aa41d380931b3210ec1a781e51ca6138c1b386850d56472c24c409f805a027c75183b11d4e0f741b9410787be02c204fc0151d52000475280931b32009404f810719a609c68ed8ea6820f005475480011d4a011c1d3809300c203e401590ad0c5a04e41038412813f011c1d38061004a3a9c8ed8cd3215a18b404f86d681d703ac752401b80023a9400d83ab09923a8a04fc19b03a5006e6f18047002a3aa40008ea5074e024c6cc803500c20094011801b005641fc23380eb1c2641242e9820b013e18d431986370cee182435680cf010a05b42098e97210e175c08c8498813f024c6cc809f0dad03ae01281171e6d027e0cd81a10356384c81a8d388003027c7518001099a384a04fc025013e02de07580c8813f000404f8ea1012600547548e131a72034c8e88045005a00946cc8117075a018475380b707423a7c2248106816f00d4321409f8002384c04f80cf01b2034c23b8cd2813f0004709809f1d4602e40128d99022e02da05cc19b0171045e0c68cd31d4e) (ReplayFast.packedGroup 6 0x1b3438186fd0d4a105c380850d0d221f82358c53510c21f8c914885c8d030c9c44545358d02489c3158325203a12442e382a10bce14d4348867f0cfa3e0c35890dd91f2131459645359372277c20590e30a2a155c29a501d9206131459b46818956174421685c721ba43dc340856f0a1a1c0437b86cb09de0de48f94681892240744f288ff0d22071434085ff09a2102c59950f785420c044f484f5172a240c12081ff0d2215dc33f867d0cba19ac14381ab05d143762e383351fd615b487b90dca3fb3f0452350f78b8e43dc7e089b9081614dc2ab89dea1ef171c15085e713ca1a4433f867d1f061ac45c650dd860227a427a8b95166e09040ff86910cfe19743658287080213ca82bc515245d407680e87c1098a20d280ed22710d21f9c7e088648a4f105c293435d86c20d727f1c50724552e0e03e8fe286bb101c1ae45358d4a14d24ebc6b5245d27462ab87bb8a2a438c86e922e8a6f15bc28690f689570c040c287bb095616b491390570a6e0c9c4eb89d123fa476229bc5ad0b8e0a8480e82411f8214dc5c1501d8b5a275c4e8831b0a1a40743788700a0af2e1c4e98bf9863647645f4cf710d851eee25588550956171c1508859216a214229bc31b0ab219e2255c4210b5a171c15084ab0f7614dc82b921e8f77171c2d684210956124423384370542179c25a9233243a488c91284d719061eec7e684a7029605ac0b28be920d62fe2919c5c70b5a108425590570f8148c61508329060948be2b8840b0b0148b62b785808a6f10842f391d90e061bf429b86e8a4573efc38052299fb643c47e15227866a18aa7e0c5c70a1a47c47e087008a6b1b7433e85350b01489680386e90e0617a42ac88f4a44716b42e384210bce0a8480383350c56488c26b84bd164d488e21090070dd21c0c25e85e90ab22ca2910c8ff0a1a240a90fc4bd11ad415e2e382a1066a18ac24885ad1f22415c3788701097a42048718b2ca1ef43dc380521d8b8e0bb418a904ba0961772255c32909551b0e15086c2a0a7135482990e2a0d703ec8354f6b8ab63daa875c571081643aa90dc48f167548661a883729ea3102c7a852178816161290ac40d0ab61612909c55b128d2c162058b04824b16f422d845f06de0492908c0910061465e2b291969eff16bc7bf50e38b56438a573c40b081a2b9a505c40d141504960928084a41f0d6c23145d38ba6186a906c61b08c1482e189898289f742cc1c6426380f613ea12dc25b04c6154a250c56f0941481603c92049e430c6c79091d88d631a942d684d50d6147ce8f99178a40f044c167518d8b5a481a867c2410cf11ac68c686e88a7717f47ed44ab8542179435884ab0a7519e633c8302a16b15642f185ad0bd2401c38287031f061a948c650918a2a433a836c57b0b9e42d215fc667057d419629f909107ea0ec420c4f698a9617e2357c54f0a963da42e880c520d914de29b86af20c9482603c8298a1a30a9416b810321a142be1a290aea00f13548038fdaa40f0bb414e832120610b061608702a10f0bb48435205827e073c8e0520380560602900c50d0b8e1b2435284f105ba176a246c4d7091947f638287030d961a948fe51ff8ab214342f490f10dfd47f68ba82dd09e1407633d85fd203a0c0a246c50d091947ee28691f98d223ddc37f51f58482180229dc53b061546362d68515231942ae1df90aaa3e7423424345358a6a0c2a8f8c1ff09e11ac619482a10d6147be28684eea3db0e0c0c4448d8b5a107c24646df86561b7a8f5c09123ad47a61c18180a3cf3fac2a486faa32706946a446018af20efc30043c18782464a8f2c54b04d94116821904509613d161128f44a29f135c8a751e3a29636b28f0c29f23bf09041845119844244628ecc31b0bd947561e286faa3a707d413344a18a1a45d42508582a3a30cac7d051cf8d5a17a28e6c1db0b49472e2e885a48d4f174437d854d07961a9a8e4c03f007a0b5a8e3c59d0bf147160ff84f2a38307048dcc095019146a61d984a6a34f165424351a5890211fc217838ca347135c1e0914e9ed317447b4507f881615c483f4fa99f5204da89fc383227d436e2e390da89fb15ec27e448d8b8a414c246519f8ba211f2716ccb71c620f3c716502189ae40828cec3750b4946662718364a32f0efc29e45f18aca15e42f851938af214f28c6c5d908721f62499c62b1265461e02880530a0146062a8826aa2ff080432886328d9f07fc36744f18ade14342e184f0a2f317448724441806a00e422051758a1a170c2ed4f89805a00bc7c4516988120d72353c0c50301163e353858e8aeb135c2ba853ca2ab10b42d2514f8aea1802246c5ad0919451e2b890d6a28702440c4448d8b8a1232371c6e30b0944fe0628188a267020403f852ca1d7155c28a8580a1af10242c050cf8fb21aee35d8580895719f425585370dd10ebe27f83af0a0143160988486a017197435a82830b0607ec80541e1854e0782359c57b0b9e13fa358c5e70d621acc37486830a720c2a860cd290356375a0f0c24303c142fe2a1855104dd42ee01f803b04cd42d60fd84fea16700a401681809a77069469d4259805a062a051c0a30ad20962857c2cf215b08bc0f94ce59b5a33940c68e34a15715a429e4dd39ba606ac69250a99a3a06ac6e550a5832638d2693cd2703563752851c1a1034a342a684cd091b92)))) (q (q (ReplayFast.packedGroup 6 0x27441bd84ef09b212245a2837922f22d325b7c6c90dba48bc58846f98b8a1be2577c57116dd2b8e0c78d0094c3170c2bb84ee8bc3179c8fa43878b860e1a2c4c5c321e510fe248855f0d9a1c143818f830d2a1a9482787010bc2078c2c482eb240e10fa297c55f0a5e1392462c1b3206922862de8ae31142489c46248a195c6163453090f506ba124453a87030d4a22842e381fb21c62a9a450d22711412b8e2de8aef098a2b8a577c4c521ea0d7455181fb14ad298687a835d0b7a2bbc55581fb14c1398628a857305163d625ccc50721bd2dbe28a90d6969f072c0ca4b03a0022b8a55ec317126d29d62af86cc91bf122c81c430786560c1a41dc0ef20dd162e11e86d2878309041e044739db23982174c4f305d20de486243d18a0a23f21b0c55706c20f447e2425f8516097a1aec83b06ba1634239855f0b222cd446f858b1eee2ada2c5c58d0abe237c2d384c316323fac315856d0b15237e2d3832506662adc4db8f35106520ee1ae883b11a90d76239835d1076131448084bd11de16342af8fdb0e0a1ad4917850511fa15ec20585710b0a1bf420b8593111a0a2c43b9025117e1efc18d86c3115d232e43b8fe1117d14ce7b4830e86bb0d74239c83b07ab2ce4262890486bb20ec2de835d11be16f42628b0e87a33d748b4435d94ea16342af883b0d9a1c147c186a10d6a0d7446584c515d10d762c68361081a11cc1ae83d507a2078c04e85330b0a0a241288267129929d62c6855f13be1c143508b030b1a0d7459a49df9fb616324dec33d059d20ee2c6883b17320cd42ab8b390c5627ac5cb8505245e1b743648f931541236e25e8b34907716342c883350c5617e42a5856d1e7e3f6c37e841710762b744f38691153920ee2c68fdb0dfa105c38286b50abe169c41d88db0b173f6c37e84170e0a1ad4365855f136e20cc5988f3504820c6c28283090b06162c13b8f6091b748bc28289e30d222a6241dc6c1156e1414917458d8b1a2a4c2c689dd0b1a3e645698241064e277c2d38f2110bd16362c88f910b1a16f45a8883b11b60cd42c685bd14ea26f44ef85a70c5647fc5a7483b8b7a16344de8abd048229d45a889df0ab2169c7b9831b10752ac62ac86cc8b1b16345b78f41117613145584f418b1a2dbc0fd8f411e8b13145344b6fa44e2dba2c6d0f516dd0ebe0eb81ef075d0a8e24887030dfa1a543528417061616342c582a3087e1c047a285dc96df3f8c5b78fa69fc73e9c0fd849113be169c5c88a8e9f4f12444ef85a71f4e2e447cc86c09f4f2b447ccc5911f230ccc7bbcf691e7d3d0645d81fb1151320e0fd8ad09723170c2ac850d21fd2dbe0fd8a9089e3156427890f10bd12d561db911a93bf43745c885bd16aa2dbc3158b8d171e277c7e08a9496df0cdc5b74c5b81c6309e0a8860496df2a540fd8ad495b72d745af851516a92b6640781fb10012b5e286850517212b3e04a8fa695670eb41c74a3d812a06024ced02f0171211e14e85bb0dcd1bb621881888d832b5c360855915b51b0656d8ab308162b6436085a90bd21c1435a85810a2a2b3a360cad70ae62672358c02700560622318c6310c9e4252354c08901791a160b38f2e8cf71bb437f43838706060a334c4c91d7d0d9618e83648bff03bc1f742bf9e1e0c7c0f382bf0e0516de286922e8a73413c297c6c11fb5148635a867e89fb3d0409044e986322fa42f544db81f645ca26cc5e5234513461d09198891b0634852413d80d604f2239c5b709d111062b19026887b0eec7db43658ac6409c0f38668860b470407481c085e31b0c7bb91f085df173c27e41fb85e20bbc20f81fb0b5a171c150836523b20c6c38186fd0d4a105c3808691060a0c9431589cb216a14345b44365909642d442341dd83ba083a178c2ef083e07ec5b782ef083e07ec5bc84910b8e438c378867b0d22273a177c1fb0b5a10dc2e382a10bce123480382f1093e124490e844109ae14bc26c84db190617a425c8703079a1a54352843d0e0217741d0850305de0d94349864b03d6309c239831b18b511ce7cc87f0888316b42f386e90e0647642f485590fe50bc62d685c70bce0a84246900703f610dc158849f092228f429c84d70a5e136426d8c830bd212e438186fd0e0e0f3434a86a90d4a105c2ff8441087a1c042ee83a10a060bc417783650d261a14325868d03d6148461386b108e63e64301885b0396103c26846b18d62211a51ec5ad0bce401c374870323b217a42ac885c891b123426a81fb1f222dba246c5c70bce0a842d686e703f612443788701147a130c7f1848d244e23e27f1c4910b5a179c829848d244e240a51ecb790bce124451e4f919f2213543158335098623e27ccc57b0b9e075c27f448d8b5a42042469053171928f62d6905316dd2186286850714791ac618d830888e7012c02384728a6b0ca418544ab9f321bea1c3cfe31fb507ee29a85ad0b8e0a840fd831b23b21bf420b86c324620e1c913888b216a221a1c3c1fb0a6a0c6c2d691d90dfa105c36187030d4a171c1508387216a1c0428689d8870f171c4f087010a0e276a0fdc4ab0ba214d421684370b8e0a8435884dd0af618ac19e832510c2156436687030cd61a94380850309fe13f40fd81d7070e0ba40988481094e01fc0b58207059e077c2df85a490c31f8c42e85351fb61bf420b86908d6314d42e386b10ab2) (q (ReplayFast.packedGroup 6 0x141c638464f87263dcc1cd860d9d4231a2289c5a10b260b4c8b7420197c6055410b8c2103aa0adc100860d0ce20bca17bc4dd0a490816047911080070814170821705e6000c61082b318ad081617086710c5a18347f18013034204d2001c2e1042e012427082f305ee0ac48b781f7226e30fc1268c7101be0a3c330864f1fc6081400185130c0d40367ae8c57049a064405250079e7231a27f1c21705c208027e3c4dd09c246841078c309f8b034c06f8bc29eaf141c28280c08b07160c7ab89d69877315416e8c3a9f3f3e7c6024fa7807a138426f8095020600c25fec1bd1e492fc65f88bfd09da2fd27cfd12f18013dde7bb8c0c9f330e6c1cc8c869f0f137c8984f77980213b460b4f7387420e9c6364f6989ba138488a4f6789ba137c1c64bdd985210ec5ee4f6189c630a26dacdb5182d08de11b85289ebb13848564f419806093c603449589ba08e424a4ef1877614a276cc229041130ae6248c2b04a22ed21efc3df06e53a8626e84df08f20e3a733c4511b6536d68a08bfe845b08b41044db3876607f26d8cc2b09c631ba6abc54d0b3e150426f859307620ecc1f9845f06ed34060068ea0983b042460e4cdf856a0adc7334b93876e10625c2c3b90a512dde15191c91f3d2cd606c8153031a0732581c4910bb90b0616085ea95db15942d4850d21de3d3256ec1850302109c013904495b716a45c84ad18ba210b421f4a9d80de01ac25246eb8b861baa4f3c57b0b9e461a490d0431e25240619089d68b17159c2c54015875a005483b48f599a2337446dc22b040d13ce0eb8266887f013c029848685cf167482e427d84fa0cd421f833304fb236c4f3827d098a2cdc13e84c505ce3f6c59442e784fa2a742628831038a26d47f5854b0a7e05fc7d982e709e63df45688d1f23ae0d246a48f3f04da2482279cb0d09e62b4468f8d570d3f1ae408f44f389221a7a173ca9d04fa13144da8feb0a9606ac0d787030cd613143158b2f09e6030479f8a1b115a07fc17682e69193132471c44f38b9622b213eca9d1fd615b42a58fb30c5623ec469888b09ae2b6c7be8903082223242f18add080223d438286cb232e09f427985c3120123d67ed88f495bb101c3de8f3f11320c846a54adb8f7a222c7d98adb15ba23743de8f3f120622648a58321023233ea56ec8d30c5623ec14084011e7e030448188990b86402487884f295b7234c7d98adb08020ffc46e87bd1e7e030444c914b092204646d88db51b660eac5c1841895b723743de8f3f1132452c08c8cfc95a30cb44564a9d953a131426088e4953b234c2618b1693cf10fc46dc17b0c562b7c060899f0d82294c9148ad08037014c00d437f81ce0ba6131834a8183030456e88db170a05ec1bf40c1966a03044f38b350af2174454e82a1064e1a4433f867d0d9619ac174862b066a0dfe1bf8b34955b06f484642e991b62e142168b93201e07fc1744a758a920cd47f5469f898a2cd21bfc4c5120103062608b7680cf019c303869f0c3a03041bf42838aee0a0a298c5311f8d1b8e0c68cde8147156c2b9828b0dc6028a530c3ab071d277e18d89df060d0f2e151854d0796467252cc4d50abe3d9c78a430784820c1a294c4dd0a51277e34187090bdd275e2ac85ea85070c9c36181ff1f0e0a0a4e8c5591f4126f611981f28f7707cc168458d87920d62184c3090bd514ee04a81c088cb0a8c15291c922050c267b8830880b3133477840178c4e005c02c811a870f12ec2608a6686bb12ec2608b24854711941ae858d0b221eec1c382a303f614ec7c892270d8114ee1ae858d08ca1eec53a87030d4a124415185c721c607ec2c88f91087f22f42628ab4854710fc2c6835d08ca1eec53a87050d6a157c1518f9914a2415c45642a3887e16341ae84650f760e1c29d82a3064a0cac31588aa854716341ae84650f7629d42af853b0562169c151443f8b1a0d7423287bb0b4e0e1c913843f152d1eee1ae8465092216343dd830103f629c44de92270b7a242c4e849bd83f6131445847bb8b221eec7c88a548f770d7423287bb1f3216f23ddc35d0b8e1194248853b0b1a155c28a85730f76438c37b86b50b060a2c4d3cab906663f644a7490b8b86171c54d48a183f622b229dc53b131e11941ae859103f63e444cf47d98fb22a122deca9f03f62b7a29dc46506ba163429d84910aae264c2de89b88fb307ec56445bd8b8e1eea29dc35d0b1a11942d3843f8a2a10fa151c2411e6a0a8a28dc35f0a361392232c53b08ca16f453c453b88ca3e642de8abf15b616342af85a705421f6412083270a7611942de883e8fb311942de89c08a770c6c33c437b8a0e0dea232cadb06ba163428a855f08ca14ec37cc9d70e0914ee4ef8ada88cb2b6c1ae858d0a2a157c2de8465079a26b4581840d0ae643ba232cadb06ba16342de8465134e2284576922914b1119629d8adb06ba163428a85bd0b4e3f6c38287031f061b2c35287d90df2463c232862b135a298458544658b1a0d7428a8adb1fb61c147c1904f03c61bf420b8f990b7a0c94232833f137a403448586c3125926f62b589bd013209a24dec3350302040c4de453b95b60d742c685150abe3e642de853b245e2ab229dc53b0db52dbe26a85e10db22bba56dc5bd162216f47cc8ac306ba163426288e1138a09042bc83350c562d7456d8b590aae48bc2e18b6f0db2) (ReplayFast.packedGroup 6 0x318c07e81130b42164c618827705ba0b4c4b7400380c6000c0c98c5682731374270820e80e70d2403180031816063c62b40638472313c0898221043a30fc2898c208007018c6358239189e05540018bf301f603f408d862900e61924102407381f6011c6358239189e055401a84dd09be188c314862d0c120e4c7c2839718d20e3c233813905c208b4618400380c631ac11c8c4f02aa044c01a85a109ba164c0278201052619d431482f300e62f2c02286030c8e0a4461082d5056e046c07c801303d207ac17c8bad04a230fc3f8800305ea0bdc75042f989c2137c01d92108523018c63582f3006a080411c8c4f02aa01cc5e580450c0618441498629009e044c27084df007e144c61f82910562046c07c800d006202445d680a5049a26f427c8c71186215fc13c87e2852308e40898513187e01146278155006a138416c913703ee30c4638824d052101ce0278073184200fc60e4073852618a40398c3f00c631ac1798201009e08e46278155006a0adc08d800700263074301803b0c8e2eb412881e880e7013c11c8c4f02aa044c2898c21056e046c07c807318390bce07180e11fc630fa149c06318d61924149820581c6081461f8ed918610a4e01a806318d6080411c8c4f02aa18240248c310472313c14982d918420adc38842938226168426e85931e320b52100c39307460e5c3068c6c81ff145452140fd847203fc62740638472313c07f8239022616842c9806305aa1cdc62780fd00061fa207ecc21175a153c2a08c3f04d609443e1406380c6302c39b8bad040208e462780fd02aa00d426e84e1052644dc0fb82d918e2093461890790092180c3f885090fdd080606d8349187d018e11c8c4f02aa044c03180df01b2034c61f8bad1796144c01d804d183a2f7c5f98201034241aa031c239189e03f403180ff856a315a07ec4dd0422089478e8c7080c708e4627815501fa07340d38c63033603fc309866105e60cfc11c81130b42164c16a8c21189e055461f82f900c641c45d64063806a094405290790e52003c031860285f3153c2a0873704d50bce11c811309c2144c61f829303ee0b641268be118620a3c13c80cb17950a4e11c81130b42164c16940ff8472313c0aa86730c4e0be408d8121092203ec636908d17e503f611c8c4f1736134c3208293184203fc15880fc81ff08e462781130a2630fc1108155006a137427084df226e07d4638808321162e1207ec239189e044c2698b9b052630842898c3f04421904339863f0c4a055401a811b02420be4179800701f603fc07e85c70b5a181c5f986e70926193c37885d885271904339863f0c8e18940aa8035043a0adc1f2811b05f20bcc003801301fe03f42e385ad0c0e07a40f5860b0ac61af428d423989ba18bc1498c3f068e302c0a98ab30672190411c8fa318e10ce606f81cd067a069c6314239852630fc11183471816037c0a9865f006a08e4303429385260ce4559c62f031a2eb439bd15f18dd0a4e149862509c21cdc5d6803b01221b546108c5705760d0c6058153023603e407d8f5f009e2fca39bc2930c222acc39b8bcb011202941268f5d1842095462b47378e6e0a4c312804d012a0d0c6058153023603e407d8f5f17e601ce03981bb02852ace06c83388cbf012432f47378562449461082bb18ad197e7b48c308c5f197c61f8f69186200d402482930c8e081410a83471816054c635862f0e6e318c5598279179606fe0df8fb2956731ac5fe862f1f5d1cde10a804904ee2ff47d7465f86721cdc5e58ab3175a022414986471ed230c410280490c5e31ac308803502a640340c68c2100c2084c303861d1ee6068c32f4f73880e02fa559c4e10daa30847b48c310526191c62b8ea7049a104a39bc2930c8e3da461882050c4a01345598c210686302c0a987370076023c7af80f918ae0aec0c7811a8e6f3da461882930c8e08145598c21175a1cdc62b4ab3809a08d414984e1007e44940f986d5056209345d68c57032641e40a68c1d17e51cde12a8ea6840b31ac27080e301ae037461f8bcb175a1b541028c5718420934753462f87262aca149cf6905250ce61a18c0a852730c41498bf3029a1cdc01a80490c5e08e4301820101f6053409c82e318c60ce47b98c3e8473137426f8393156608e4638839b170b0e34634423984722e121ccc3930b32168426e859318da0e6489e90069567137455942938526318c7e38339187d3f1e1498c631f8e3dce06f8f729f8f30c410a829318c630c4024803509ba3f1c30183930c9e3edc6384fc782a63dce19d8c0a95673edc7c2465f8672318a149cc31052609dc1a28c3e852730c432f8345187e08545598c6b01c60a4c5fec4dd0afe14946384ab398620d1461f8215009200d426e8fa318e2193c5fe860301be2aca5fec15315670d1c605473784320bdc638420188ce137426f846d08e231b45598c68837b012410c860280072f8c76c8c310b4213742c982eb0006144c0ff8c2105aa0adc3f84003800605647f14003837a2fcc0018fe2837b013c100803d02023d7c5fe8f731e4a06f439b8fc71796034c7f1c34918153f1e04781b7175a036460547379e4a066c027803d02023d7c04382171f4e318c0248bcb1f8e1cdc8024bfd84020b8416e8bf317fa318a7b9c4dd07261b441c9911b1f090806175851304020b7419f8c629d43))) (q (q (ReplayFast.packedGroup 6 0x2f141708a8e820f0edc00180d3011e04045e6834f00c2031c5eb84e10daa2efc271803b019e013c0b28187010a2f141148bc109da041c34984d1079a449a083c1d500be0174329864b0d1a080c8c282ed0a45021e02d805f010d040626e84df0509031e1dc8236811f023c0634087810e04da063c0cf0191026e8bf8134810f18cc347837c80c3037c0708fc507c6310c04780c71891000e001809b00c2021c09c83e2810f026c09281530006021c31a8e67020207f489581cd0006021c31a809b0082041c5fd804f183a06945ea41078342026a080c09b0006021c31a8e670c7e04048958107099a31fa080c003010e36cc21b81250136189431a8e6704720f3408080b9037a0be45fd41bd8006021c31a8bb4820318443128d01014d018600180870c6a0bd463b809b0006021c31a81fd176a03641d98e67047208dc644812502a600d408083cd073608245ea80610c26184484581bd044a30e47b48c528413000c0438635076607f411b8c89176a04946d98437013601040268ed9183a30e48918bfa83fb026c2668003010e041c31a8c7e8273041c043863509b6026a092c003010e399c31a8bea8203000c04386351cce2fac00180870c6a026c0c78c5e810f026c00180871f0e31f2043c09b092a021c5da819118bd021e17b84d3092a1374270810100f603d41058086820304e40928495010f2ed4617809b092a0f8c104815b09be000c26983b106e60f342cf859303fa117c02084dd0066040489e86f307be0ed43018611014e0184043822b02063d7a115c04d17a90496104849509ba3b64092804f00a6081438c87170e2a2fc407c846f0a1608ac5d741259db2000c26983b103fa137c1b98495008204945da822b9db2026c104815b09be000c26983b106e60f342cf859303fa117c26e803301b2040489e86f307be0ed4301861100c207a45ea410181360364019815b000601040808087014e18446448c39074e06f2092c59f09c2084460c812503e9082626f800309a60ec41b983cd0b3e164c0fe845f092a026c5d985090c1e18641048237188e144c5e980d9045a30dc13c86a903360674115451389a6000c1d8859f0b2607f40f4845e84573c945fb42098b3e164c00184d3076207f422f84df06e60f3424a8bb301360364284861105ea00cc643822b07be413461b820903791426030850884132ecc2a7854109ba08248ac826f18ba30a412a87d08457134c24a8bb305ea321c63a809b09be000c1d88373079a167c2c981fd08be08ac284c1e917a508ae06c803309ba1384030861304160844115820921150bd617a800289b7038463f4101809e0402269d13901351256001809b020e44e21f1c0df01b22ea21efcf9918ea0e9c63c43b5809601246194339871e31da104c15b02b231420b6c211041230620a3c0e117a1047654c8505152503e6643917b18f1026e0018339013603e40a380e7023903e619c809b01f2000c1a383490b26153c2d0854109c2137c0b68457168607f48a6826d01061eea0b6c5a10b260b4c0b68bdf01fe0ed45f6416d89c205b40fa43b598c2312c2a7854104d230b433b824f176e064c3e140ff89ba459c07f84d2813703e419c809b00060ed45ea863517a62ee45eb85a10b260d1c5e382d3178a0ad452440eb85be03aa1dac3df17a903e6001809b067203e41da8237178612545e2850306822f241168bc104ee0b744c983e3131503e619c85990a8e03e47fa81b9837217e207cc003076a14a2072cc0917fe3b6460080f9011e03945ed854f0b42164c5f782e32162301c16b830f0c46191415d8ea702360c5c4f644d389ba29148b344938aae4242235c401175d0f960a684da87bf115c331438f990a11bc5fd43779402287c18c891a8473167c26f859306ee0dcc1d9845e828f01042cf84df010201fc035807902de07f41b981250b3e164c1b7845f02ce46cc093410789be0ec41ef409b8006137404d8339028e0244083861b047216640a382f90b3e1374001861b090e0e3c23583e488db0d042fc446b98ee11c45fd43e58a8e16645fd81ab07ca233a0a3c0030b32151c2a6859f0a82137c2c981471aae07f41b9845f07e605bc07981d307cb06d42fc4147800613747c3861b0472000c31a84dd0c36167c2cc847d028e0e645898b1507ca0f9e2828b1687cb000c31a859f0b32137430d847d16262c6c1f1c5b10a5d0e661cc846b08da2fd21cccc7508e22fda0a3c161028d0ce60018339182a18d48a8438f89be02441f38ff323b50be6027810905f10ce67c38c1485eb0ea47b342d581da074a04dc00302060b5422b8c1501360ec4179c0f30831026e08182d508ae137430d823901350b560fe80810251026e733859f0b32137430d847d020601042a084e109be321463b846b162a1dd47af809b06e6020c1da8c8909da0a4e1058c38852306c40e9423987fe100463942058b32167c027805309050806026901283d705ac8dd410182023d7a05ac6510ce9018e1f180b4800731bc0018be300c6040c8da915f03d231b45d68bcb099600cc02280d11816059c079834703a6442c1a08349189e06c41588c63187e05745f9839905be44620f4c04d1f4d03f626e84df14c101ce1db916c80c731ac0018be3099246d4636400380062eb40318c0b18de457c2668c6a80c71374270820f00e630fc11c8c4f0682) (ReplayFast.packedGroup 6 0x14b43a685730032007403a82030ede081c3b18241064e1acc32d87aa803f350475682811cf1006603880770832007c0ea87450af208b43cf8041007600643b887ad0bc61d141d4853903ce1cbc115856b0ed20fc418a8241077a2962116c1d50182007403a85030f3e0dcc17c41d5803e01c403b841900320ea401d803f008215c40ea87af0e921dcc2da8559081617a438286b50f42161432b8289045a1cc20eac27f04e6140c00e807506e6075213fc5570ab21e8a139c3a90b5e007c02d922f0dba1a947bf876280b71be42f4401f87521e243bf87850b6a15642f487030d4a007c7bf875a80330ea400c87890e7a1dfc2da85650ae61e142068f4d0e0a1ad42c0801f8a2a1dda00cc01f00321d1420485710e9a15941d4801d00ea405c38286b50b02140c1b9401f80321d1420485710e861d345768748803309cc203807100ea007c14c8077079a105400c80c9075200ec13f828b07ce094402d8c9484ff15a411e807100ea007c14c8579077e01dc1e68415075200f401f8c451b3a395462082bd05761b4c85586db0e0a16142f587ac84e7007c39782730e65016e01e803b003a00fc6518cc919ae0adc13c88f4803f09fc1f2832507fe01c403b83cd082a0064064803b003e0104315838d00b60f3c1fd8c9287cb0f9413f87ad0aca0ea47d0876907fe006403880c9066600ec0208d53079e324213fc3e5075201c403b83cd082a0064064803d07ce09fc67f82bb1a9509fe1f283e70f5a15941d485b50bc601c403b83cd082a02ec392840304fe10ec30086fd0bd110ee1d4803d17ce0aec62c44038f5a15940388077079a10541d48fa10ed20cdc38d83211db50f9e3d68565075216d42f1857900e201dc1e684150032032401f8c231a5602ec3928f4d0e0a1bf48cb85e104fe1da419b8e6a87cb01c403b83cd082a0064064803f081209cc1f28c23184a34ac05d872707ce0cd473543e78ab609ec13f8f6b0c021b621f2c3a9007a00ec01f83e504ce36a41a282b31b3d0f961d482bb056e3afc13ac03b007e0d1413342738ab60ea42f185b50bd210242ad8579077e01c403b83cd082a0064064801d00ea1c1437e86a30d6a16142c0850304ea100c5e783790c020bbc139820b1a6109d6204855b003a01d413a82790c02081c61a422d8ad608b21f1c55107e10f7e2ac91d087730c9c7d043b58b9619b21d4c3a90e4613143a843a98eae1d5439a8071003a01d403b84190ea2102c913820b0ea614ac2868e9303fe1d3a1c7c5030a0e1acc3a14373840e1aca1a1c55716dd0a0e120828283ab0be40ea41cd8b72406a02fc05f0399016e02d8d5f07f6357217cc5150a0e1e9a17ac2b51b1908e62b583f0846f0aec15b8cda80bf0acc02f422da3020fc2115c03b007e09148844209864617ba101c03d007e0a8c7884201808e0f920fec2a3239107a60238faa83ab14343cd41cd9b4a0aec76241bd9c060aec71041b98b22166c231418787423ca20b3c1591b41051e2e890548273170c2868700826f157c2b3872c826b16a488041258b562e62083c38d090d03f62488b9080af0ea490c405580aa002c0048007000a015c15d8193002e4382072c279051d033e81e82a32359031e7bc81cc810f111c22985a480bf0adc6d7405d897a203202dc40107fe3bea009c05b0026017473a81010b32167c2434013819e021c02e805b0026000c1ad859f0b4213842c9845b020e03f46428c77071e017c36a80c705a232248a681371679017e06780130c6e017a067c01322be0172043c34700b5017e62480d517a9017602e834900b5017602d801323ee45ac5e180d71885016e030801300b6017c608405b8026018402d80cf09c2035c0718bbd180601740f486d52336039202fd15f1829017601d84e109be0802009c0870026036c0688bc300c2300c06781b30195004e04380d100c2033c09c80131db20d0c5f78bbd18020b8c8cd8c0880273b6409c8135018e049408380fd00c2016c02f805d0006051c1a18c1318023ddc606834f08de0e0480a869d0026462a0a3c13900c20d0c5f74139826a031c092810701fa018476c81390692301426e8c13182e3ddc2eb8a9882733b641a48f9e820f16642cf8107090504de0018bdd087612445f68bd909c62db209ac135010d04960438125026b03740308c1101b60d246214125876e033c20c4107875644f2043c087175e01845d18101020d023e0b381d2810f2e84001834f011e2e7c07d8471024a04d45ce81ab0802021a09ac0cf019504962388003069e0de40308ba30b32151c0cd808708d606e45ce408f9742023c0308ba3026a041e5d880e306922ea2047c08f1762038c5d4806106922e8a047c1e9173a03545d480c7176e2e741bc85990b3e1374200848716260f9c58a406180be03640698061011e45945ce80c71db22edc5d38101175e13b40838125174104d60808471175d04960018101175e0d3c0f48b9f034211c437286aa820f0364047806122ca031c5db80d3173a3b645d38101175e13b4083804d1839041e00184dd007e1e6c2718ba4811f023c31b8146811f018476c80d3011e041c0808bcd000601840638bd709c21b545df84e3178213b41a28bd317ae13745e285d71715041e069808f02022f340018061018e2f5c27086d5177e138c01d80cf09ba0edc0838bbb1db22f04276879d030e)) (q (ReplayFast.packedGroup 6 0x18a401a80df040218246f78caf04a60012372c0df01c6392a306c2510c190d5e7e7838b06ae118a32fc0890cbd068e0ce81a31bf513f60a984fd16691b8e6558cbb0dab0e8410046c9874e45c235ec27704f633da354d099225a0edc23046a382aa42e4090469d9b0a08046eb40b9894a129c23384370d5640cc05c46938a8215341f8468f85460b1c2d2468d8092011468b42158d1a1a3c11182151d011a3e3468e7304323a6a346c217044a088473c46898432089470446799c1e085c71442e7855a0b9a33bcb0b14c62c3c8f889ac8ceb0304339c40d08162ba2336c177006119ae88683311f49029e26b850d014d19862058a56801b09e4006465f933a02922ddcdbd1b7616ec6ca40bf880202fa32dc1fb104d194e41786ff0fb5194625e88328c970a9432588148c9f0db4018464b854a192c4068335098a1eca325c689054a1fe431586c103fe204410988128c6b0a9419286350ff2204434488150c56204c360864783fe084a31ac59d064a168c31a86470c5617e42b6864b0ffa201c40288030b52156428685c3245e1b7436490fa8c970c9c86687e30fb61f943f085590a1a480436e922e8c8f192419386468c931ff426087fe8c8f1f6c26087dc80b7156402d464589761906260882a8c7f1ff43ff84c7100118d640483270fcd18ce0698d4a8b1b06242c680308c6314342c4415b878e3d5205fc0d1017d055e0ab815b02ba35da317c03522c518b645682ed0181189e03f92088417077c10546239a46383413c8e188c3f0a2c141453b8a76062230ec6b5000d186619a81848bbb03142d28fd10311120e24185dc8b6f15cc2b8856f1365028e0518cb91c56064c6bd40a38b6e063c0514611881a101c418460f84aa1836271858e8c17102c3f6460180fa020c14c45e5a05a177e206840b15451776731825119c1176e1288ce2806f00e401b8033198d16fe4b78909062226122ddc39501c916e68d791b3031116de3718da68b630a9c0f9458f8b1e21c426289488b1f258c4b085a9239e1c1435a86ad12be489c4a485b712b90f2621691ca819b0334065802700f6081a00cc3c90031162e30d919e89df169422d835b000511a62e286c90d4a408427784690bb115de2bb91c48b0b040c0c145698b5a2c0a05ecebf1db60b7474240a39af6064464f409b9ae6064464c401785da171c2ee400f847a028a005c30104f900260408fee800f156c206922c800b002c0048007000a063400b90e0801b0854318861d017a0034007809a8ac70a2c83a453787860d6220fc3730b76107c2c7452f81220602296cf7113ad03be077829882570414095430786360c1a249c7a90f4a1de43a085790072102c2498798879708341078083005e0e3200cc0190795006e00c801a8a57006456e45238032248228dc0191e25144e00c9044871300641c4437580320dd21b8c01906e1142e00c90c88a1300647eb44f180324122272c0191f39136e00c8f0c89a700647ba44d180323d921e3c019078d10ae00c842a892b00647af4031803200c2042c0190109120e129824f199111be49c894f06361f2a235c59f241e000a053cf7f014e1bba09fc13f0381117e138919086ff15ec10540e981d20dfa00bc035002d10ee2e88f90857b05bc15e40cf82d6033a21cc2a516ed10762f1858a85cf168c17344158b5239821e0c55715dd0d962f283c0857f16d415f42e58b720d9204cc09905c90a460b08290880716d448042138b5213c200ec14d0039015612a80548127084c04943e785463fb21f2c2a31fb90b5e15182d685a70a8c16943cf854616fa1dec2a320a10ed62e185368753152483243638922486a08dc5bb2061029e2d790da803b03ec08d4011879e0d8c30980a7000a004400e438f84c2104a05fc1ab029a03ec23880bf17c90df618d923086e716ec81d42f9834606a46e840e5842a3ed407242e5803209241b842d1821243b406542bd8d721292043c16b010e033a05fc61f0d1e02fc008837c84ff01f403d852a84eb16a42da8a2684e70edc84d426f873a0e9477e422d82d6111c067422b8b8a123c87142038d4a19ac2e382ed1efe0b94281906c8277460c09d41fd84f609e474641e79a7e34d413b8d58839b0a7417681cc83ab00a4016818880ef0a8c1684041812a00fe7be8188807b0a8c15482d680770a8c868401d80720f3c1ce86868033006400e829b03f9007601d80770b62010400e8739007a1cac730875e807b09d401f401d807a00ec0ea83190039075600e803d007e00ec18d82750e1901d629f854b04dd010601e803f007601dc2d8855f0e921d8412083270cf20c6413a8730803b00f403b803b1e2a1bf420b80410e061a9401f82eb00ea007410385b10d86171c1c785da80831d243618760807b00f401d8fdb00ed00f600c81d50eb21dac2e3873b007e0bac03a801d040e00ec03b85b10abe13542f182a3007a010438287031f061b2c35286e91f86107436086b30a0613942ef8439091211843b2403f803200f401f82ce80ef075403b8766826f16a47ac4077803200f400e803f00ea01dc39f81372176081c3ae82cf05120c9c1758fc90f3e1acc2b983b50f3504de396813700760c6439f875d0d861a0c38485eb0b521e8209bc13700750756101801880e333e46c782811b3500ee3d6874d00760a2414590bb0e6500ee3d1807500ee) (ReplayFast.packedGroup 6 0x12362468cc08f3f0cdc0e0479d9c6e36140c98cc28e1b14542868af8829b1c340a6479b8c22102c40b4799a292219a3c4c3ad0721111622283ee8c130594304478582d63ec23bfc7390ed627f23bcc7491c9d1dde2b583f28ed346fc0e0474d8aae16ac86590e2881f247448f84c712350b8e3bb8ef4856f394c74b82b71b3104d64fe89ff026a27d2100c20105c6017c6ec8e5f05be39b2171c3e90afe0b8c18a831f0e9a24fa100c73b008e017c3b48e6880cf08540fc8201042a1ce437f806684031cac20781f90e0208023bbced305be37f23b9c40b14391dc62058a6e8edf25e44b984c712ed0d9e2058a7085c70d9c6f142659bce3af41718e7a813f099404f45bb8b7633fa1cdcda91dca3bac6f78d4b19c20e6c05f44e39cc63bac2718ee28403017c6c682011bb10d0e4fe89f713de27b44f8834312dd1dae430851514751da602f8d8d1cbe42dc72c474d87d2143418a86c08d4700042bf875280cf1a8c3a68dc31da642dc775404b80963b6c7758e851d7e3b946d48d4b04ee05541cd84ed080200d406a80668d4736747518e99056a1a8a337c3270cdd1d9e7488d631d6e09e44d84765806a054c321442b806210ac1ac476387420e6c77d47618a2a14345b484bb16f9195e2058b39129a26dc50e8657165511de0b284a5010611dc0fa42d980961afc72586231c463914691875b05b2383401a8155073613b4033437b9482287c5268a4706f628c23afc40d141a145450841bd837a35c46bb82b31af11d667a58fdb0b5228fa37fc7590dfe36a415b8e628ebb05948df475b9a46100472247598dfe0ad41598d888eab1d541f4840b062a0c7c49c47578816285c28a8a1c8eab017c17ac2f51cbd1d4e02f8e688ea3069c0d28d548e9f15642ae92128e531564877872887d32b5c1f48b8c8e9b1d34145858f0a2a248a3a6c97b0a2a2602394c5b513ad1bfe72d8d9f05763afa025c04b0092011469745178e361bfa137c035007200cc65040eb83ea41ec39440d381a603aa0cfc51704de3c141ca8f00833b067c0ce8d54829b05346b381511aed1bce39585df134a0a7c1458241081a1bcc4a385af06111cae2058a0a8e4f370c27e8ed3056e39ba372c51512cd029629280a4843b069c0d08dfa81bb03746c140a58442029474d8221043904863958cd481a7037c06940eb81a6038c06d8cbc81b310dc06c8e391c46374439381ad01d5004621b8f330dca04842bf8e41197a374406d801084b300a412c40478a0a145454c40379e6600dc71f8e4b1c6e381c6eb8e29081e0acc02382df184d1d262668f0a8e8b15fc38d41219e76034c0908e108dcb3ccc70f8e431986375c37280108e87000c1338ba9187a312c3078c1a8e8306846f746ff8e460f44725457d8afa1c8a344c6890dfd1cfe0b8873d84620bfa1cbcd29072e375a1e8c3d111ee14344794397835238fa137c39704dd145e28b851d0a1e2e2a0d1c1a31ac9108e2c9846a814f1cec39c840b142e2c4c58e8b2b164e108c05347398e723b1c6fb82e11d151cee54a8a8f15b62a4a39cc7391bd20b746ef473985be0b8c73e473785be0b8c73f43d18a2a0f4236ac2d91afe386472582230da91cd629285df134a1c8c380832b1c7e06946ad471b8e36348a399c035007236ea398c443089618ac0b882ff010612942e887308afb15f42ef89a5051610344a391d112311cc68ca838d0e5f137c7c4472d8c02189c25246e3834a354234ecdc70afe375a10fc047043d0be668782f91bed18ce023869c81c3038431946bf8dc635fa16cc2d90d7d1ba62e8862b0dd11c360a9870c8dd3186c2434689834a1a2216cc0e30dd10886111821b04420b6472f472b99d615fc67440119e7610dc100801102a235dc2268e26802310dc100801108221c9e6bf844d1c911c963938724824332d470b8dc71e66048470c421d85b20872394c4e10b490b6616c82148e4f0e741d28eb0843b08741128e588dc735d42bf8d848dab3ccc1008dd08d3b012c0248ddc843f01240228d0481b3036436a8e29043e380a06cc40f080a3ccc34e80d9029a1b8c10080111b9d1b5610e82251c0d1b268b7822f239a07d20dec1bd056a0adc70240dd880a03446ea8e4f01ba389a344c1a11a0d19e619e81d7059d18a603a85f88c2b080430a80451a1d185601a91608a3f0894364416782ae059a10bc2170c0914660278165237e126c042414d82aa054c0a68dc8830f1a2433c412182a20042052c51f0a3214445c5408982b2048431486150cbe02940448d651abe343c11281868cbf33bc67486d5195d00766bf8cbd003a197c6e847259d720e8475746d5844a1b5206ccd7f1e6635dc6b38c971b0a35f40a880d8846b07bc17d82ce81bb0e94112820081b3089400840d7845e08d416740d381a603640708cd681a732d406e8e1881a3034c06b80d08e47103420588c28e231c4469140d781ba035c64640d1997a034469140d381b203840698c948e3706ac6e8471185f238e200ec0351a36348c6818d2902aa011c00e8225074a3f92386c159029e35a2362c4ed13651afe36286bf1a791c0633a851515cd1bfe68c81ab1b8d160e2ac85a90b051be66bf8d6d033a33fa379c94508122532377cd9f19ba351432f8de88dd3035469146e7995e094c6f74609828a17d408544fd9b8633bc6fe8ef5033e13f2002c1530242))))) (q (q (q (ReplayFast.packedGroup 6 0x1d347548ec51b5e37d402f80e302aa0b7c30243f187de12cc335817302ee0bd2110ce130342378a017c3f1067a0fc42fa85f7005e09c422f8005066a0cfc1998ffd0196111411080671a121be438d8741056a1fdc3f583190f85088613880cb1ffa1864246844b0886112485991c304423c6c28084f703be3c8a110c2ef073602fc106834304420b62222c7230afa1a221f8c6190d3200bc00281b98e5a0d2a033c7b709821ed2017c27108be00140b7834706820d248ee829104e2271c7e683b3072618640b7801b057a019c25b817b118a083401781b907361ce405f85bf0d6e0a2c48a41b98e9e19d439589a50bca16bc1208313053e1bcc1848f9b06cd019e30c8437037217e410680670a923d3c08e8cf11b8a064c777421d843a0e5a1f5c5410a9a0fd21edc25b05a50e2e3d08e3686f7120c20742f5878e193c215425d88d6111212dc5b1059d08e67248ee9032233b20f6c2811ced07661ba82d283070adc15d82b51ca10036170800c82db13746028c0d17de30047bb847105c229fa090c16b20e5027e2fb91c0803b00e40198120800b127c00e844d0896110c224800504e21864048809f09ba151c2cc8f1b22fa05b409ac33d0bf1027e00e8271000a41bc25983db0ad602442258135068e05c419e809f0be607b204fc091089a3cc404f8189007a04243984135803a09c4002906f09660f6c2b580910892110c22581350a9617cc2fb857b047216943c4818903060d64335825b08560f741a49062826b0074138800520de12cc1ed856b01221864225844d08861aa424483eb1e62027c0ec825d03120b3c2fa85cf0696042487c902902de2314053801b0002155c39c86ff008e04d20b6d15d0b32153c2d082d301d61b845ef8349067e3b6407f863702da455c5f68c1718aa319c0a980611876181212dc61904c203ac1a5837500de271a000c00104b60bd43b98a3b15b62902000c79900020fa4190875685eb155c167825b026a1dcc2d585c70bb21bdc37886cb0bfa1d641bd425b80be0bd43514239818a17cc2a941ed818a07640c185f7237e47020eccf31227d001600e844308960014791862b061a18ac7e6833521660e2c7e5418797260fc20a6cd7f006f064c65e4005803a11242268271000a0d1419f8037029a0b4c2ce85f917260fda0a6c005067e007430c86d7006e3df42b58449029a110c2258187217e2d541f8419f87d21dac0f641878ad61b240fa85f3005647b201bc01d1e361864002833f029a0764138844d086e117c01b82b10f12146418280cb0e6a11da01bc01d08be112478d8619000a0cfc0a6834503b209c42268437033e3c5c28c8037030e1e64182872701961cd20c3c0d9099a1bfc3bf40d99952339c0c68dae806f12240c381bd01b200dc1f4875f0ed6185c0f6c31b140d067e36b801d096e0014221844b0d9217cc257825a829b09147ef8f3f0b3a41ec314400583b2007430c84491e36110c225844d086e0f64133822903da17d419985a501d60aa4002856b1efa47b2002c01d1e3610dc2268443089207640f6833d04ce3c6410a8619089617d407582b107b218240a6833504e209bc126845f01a61e24065819f0c66180c312823908a602fc1cd85bb06860012229c7010f361b8c39142398d7e114c28b41ed84ce078c11486ef0c320d2c0b882ff094a0ac40f683b7047212947c683b700de09c430c801b0bf2170424484b70d3a46fc28d80cb08ef0e6c28b83430f3213f21a1c18f0322328a0ecc01d0c3209c478d844d09120d240b78e75068e0d0413382290036078c2fc8f190b3a17047ef82d303ea11dc01381d9019209b42b5869d0e720e6c1a186490d6f0c4c1908a548d3b1c0433a874d15cd1866041909c8c2f0fa42ac86b70bdd114e85e869c889f011c547850d15250d5e4358813062a1fd20fec1fd03cd078679f81f4817f1c946ce8d3d19ae3acc05f8de4814f3e5c053404b8546043200ec01d08a6111c0b591bd08a20d5c13891dd094a01bc0258347068246e40f0411d8ec21c0439c811c83c305ac8de84a501063f3403781eb0912083479781031eda07847ec85130312024413383ef03c6021c2e0844f0c2e1d3433a8f0a8c2f1cec57382e2889f1c043b3404ba3723cbc081804b066a0ccc29543d98a82153c136408782d6041430b808686af00740b591bd069209c4252806f067e0c140658f2f02060cfc02543559c9e33c40c88eee809707047ec852a805f1e6c39c8648803b09c45c9801d07b23f347e584a506ae3f3c1c5807f054600a4017835503ea012c13343d9803a09c45c98f1b07b205c40b7861920de3df4227834a8c331bbc246877701bb1e6406e43d9894a0ecc0dc8f1b003a09c45c983d9012241bc0258f7d0a9217e4227c3330c310f665c9822908da1e9206ec79b1e15007600e8fcd01b900761a482711726108c21b824d1e361e9c1d9844f094a05c40b283d9237200721ecc09104ba41bc7be83d90be617dc06291c10305007624680d10f321d2400e47a783721e94048804b0a923fa23d2c48d07de1e6c3cc87491c95012e08b80b080030854000857f00951e8e7278eef031e3712371c1a515c61b8a3d0ce130afe38c2377c5431ffd08a629f91e481bb128c7e586b3071608a40178206803b12346c180dd1c621bbc15a801c891b1e842468d828f4333940c8818f194d) (q (ReplayFast.packedGroup 6 0x14342a645f18b5e421a2edc5a90b6a28ba2dfc5a91e9516ee50f831d129d0ba614b82e88b6307ec53645ad8a2a1d32178cb5f138a29f45ac82f116b9160e5bd87d9168915f61f490848ad70c4c18b89248ac716a42ec416382c60432204c6fd082e477a1e9cab7132e191c52840a18ab20efc2048f6b1eb60f4c05091288aa70c8418d8a0084070a74101454da3e21a6c16042dba2ea0b6c23445458a1a3dfa284cf3f0a120f9229ec69b0b010ace33f857b056514c62148ff0857f0bb415f44418a2a1102295c3311fb112be2cc84ae8a3f14342c1451989ae17c228bc5a921fa1582280c59d021913fe341870921a513f61dd818d03d513de7be906e801b035400644ef8e0e02747e944e780060d6c34944e387b21a3c1334033806a00cc64e44af8b2616842cf84ee89332c3c2478b0688ef24fc247893a846f327411b8cc488e7370476882b51dd1085e15a82dd042d11c664284cb1829060e048818288d7083c01743098b6a0a7c184425584aa39942ed8ea488bf18d41694311902a1fdc18887d688a7204443483190fa51126040844887b71e6c1ed444980f210621d8c313157103c67fc87f310d20c54408408d81e241ba045c08d011614f212ac3b119b2095472b43b184a6093c665415d82ba147a1acc3b107560d62223c1fb15351116191891688870c6418f87ea886b1f9c90589a2881f3cdc04886d684a3094470243fb9dda132c71a43f39dda38d42678ee887e30fc426584cd1e0d0fc672684c91c91090e121803087c70fdc89f43db8c222082172c2ed05c907ae0f5827704f6323a0f5c1eb19210eee35e8d9304f233f21cdc567047e0c2205fc3b3017d0e5600183a1072a31e21c9c393097e1314590439391da12f446943839596274c3618a888703009c901411b853a046a1bdc29f032a18e431e84170e1214c2083c4ff020d0dde1ff83fb1a410d562a4853f07e60fdc22484b484bb097469342ef8ab20b2c86942e38d2e0e0216cc44923510b5e9108904824b170c09242d1a14642a20dbcff7036d029e0b980a682cf054c0b342c18aba158a15ec3a50ec50ade0dd82d0845b166c11642b38ae6402a072c04901c903f62d680fc852316d4160428f8ade2bb2138c6c10a0a2b5212ec1a1034a344a12dcd3b1c2908562c891a6818703540618621051d082e2438201875a0e320fec47b038107e6287860683db0b7c16e8de083d709e466741e78d76139a0cfc70d033d06e61278253196106de0eb820f054e01da0d1cdad1b460acc6c5419f96022bf20c1c1030311051665a8e011c2e384c3078e1e81e703cc5c9411d87761b4200ec01d2181037656d88d081b337940d58d3c81a7194c3fe40cb8196428485440cba14606440c781a5191502fe1db83ee810f021c15b40afa03210d2053c17701130aac01840878306365c1598d8680cf15bc2b98888809715ac13640479d963b8415a8db8805f07f40f381ed1d5500ae1f28784801f00ac0078c9b03223662015ce13196a064c6ba401d834a068468a4011a0863d8a006c1510019003e0c6818f19a500162a283e28003127c000800504e202ba000c001001e419c008801d08920fdc30c844d1efa00141ed833d0bf2167416b8fa503e50076008801d005600042fa800f1efa429c79f8184803b114400e402b8022000400282a304e218641d48b930bf2097419e825a8023003c0008011088e11340b58123094a01bc017859d0b3217cc2fa852b061e1514015402f802205ac252806f001e0004091844d1f2214aa015d10d0a260e0a008c001000a00447e68619094a05c41ed40118f12117c00782bd00020ac421b82711e3600ac0088171068a12941c9833d1ffa00bc3cd80670196034c36a80bf03461be40a982230c2900be05280cb005e0e6c01bc343006e1afa008c02b1e361864138878908be003c15e8001056210dc00282d31ffa082c39680cb01a6011c3cd8067002202fc1cd8d090df2197c1298088808f0854052802f07360d0c16c402f8e4615fc344402b801e000422483b3094a01ac0b883e705a60aa4295400f801e00ac228844d003b07ac1f7400f805605ac226845f04e218648ee801b05de003c1a380dd06aa1c0411c400f866a00140dc802b066a05ac252839300de09c430c801b23ba0bbc226845108be000415182b1000a0d2400e91bd001e01dc153820b0a4618cc10a811d1df23aec6ff8ed7005e0b7c62d400f82d646f4138861900360bbc226848903c63c640f984e1010e170434e87390c923c2c1f480470b1e262c52e8323001d00be7488eb71de609dc4d8402b800200141388619005e0cd41ed81710096167401582d680970cd42fc91c10a8e012a015c1f3005612648e0402f8c3200141a383da8003441c002802f0002029c06c80e38c321a6206ccf7d030a0ccc0dc40a78eba0cd400082712381029606c879c800309c45c98619005e10dc002848902de271c15e834706820d248ee801b00de0ecc7e683ef03f212cc1f880a50f3218fc05381b7028a43e400086ff0ede103c1458eb8814f1e6417182010c1502961388b93057a18640b7801b138e01bc1d983f1052209c45c989c707660fdc2fc85c11f9a0fbc05284b30c320e4c0b7801b091207e4137820d0c66029c071819f06ee1bfc1bd8eb886ef1d542058376833f0fa4190819e81c7138c23986570ec2) (ReplayFast.packedGroup 6 0x1b02019c3cd0ada00cc04e808b20122d7c5708aa102320c9c6d3408b8dfa1c1c20b863b23c2066408c8ac08067028c019808b15c20c9c550408b8bc6402437e841723c21b041e98ac10eda102c08c82ef0516022a148c2910b5e0a7480487050e061b2c33386a50c6226348c689be853b27144c981fb13450a464f589c31322278c4db874b13421d1c804855902320a74205911d06120a441bd82ef0a22143c11f81590aad084606081b303be402438186fd0cce105c8f08abf231a294a0efc5bd16b906ce4cf89c103f6263a0cfc007006a0cd407281b3096a06ec0a085d1025a489c0cf81df055e19ac10782110a4a0c842be87a2855f12d429287a302ea11820efc189012212320cfc007006a0cd407281b3096a06ec2e8812d0bf2151c91383cf0a4a0b940cf8fdf0f463d4c2be832123c6084408c89c0833f0a342ee847507f505d6286851513b1039615c8f7d066a00d40728f9505d213da072c00705723df42088335240a3cbc913817b051a479c01a80e50896115429280a50afa402437e841702ea067c71684cb1dcd05d613e829f23be3b9c4d584cb1c5903960038335240a0ae4797922702f60a3401980351efa10440ba91e7084a17442fc85470ada152c29f83c90e5e0d3414d91b1055e126c16c907d03be0e342929195014a06ec2be82bd01a2402438286fd0d6a105c15f819f0e0238b490a8e851a96072424180e4857f030413e91df057d0ae601a82b9000e0cd48319205244e3cbc2c5848d012218dc0e08f810282062433582f51f2a0ba483742e581820afc1ff84630afa2a7c5c7896b053a0b92231c4bd15122e049148b7e88c326dc25e89d487ff29b45978b3724522ca215fc9e9131e276c487829d057d0d36212920d233d0ae625b8007084a174419a85f90a9600d48319205244e0ae4335817302ee0c3c17a8f2f0b2e186c23080151f0203a48e042b9896e001c21285d1066a17e42a3854b244e00d415c834b060a05040ea86b103121774048844b233e3ee4300838c857312dc00384250ba20cd42fc85470a9648141a282ff04c6423c11885dd236e11541fb421f92f212f44b942119d123b7c1408d4e8387347471582811c1506ce31585d1238201f45c191a4832f445c88f8480827b174424081470dd904b6097812d207a04f2053c4cb099238c201ac0070ba200d49138335240a07441a480a7022a065c21681b10c21065e25a81b3005e083c88686b0822b260c4b9897f130225f413a805a814f0cd40038035244e48140e88347069206c405340c38aa6287a053c007084a17442fc856d232a179c2408379079605ec244801b0a4a08ec0f180a7097a286c50f8a1d142e1dac29c40a7946a28cc0928a38806b0d040d88349068e074400392050ba217e42a5862b0386066c15c817b02e644341878127041e06cc2cb85a3090210fc374848701e60eb400d80a70a4a129c108834d047607dc21b8463049a08a425b809d079a00d408a8321056a15f40238dc3018635ba08ac1970c7a1c24804857d1dd63b846fa80c385be0d9a01ac21f01860c842be8e9b1b4a3b346a38ed3006a04541ce80d50d0d030e75f8ebd1a863a5c13d83ff01850ae60e88007240a18ac2e8828d0bce453415c84b5085a18460a3860f890e182e801801a85733b0c76f8df31b5a0b7c08c82b914ee29ec5318a7900b629f22f3c5d10bf215243158425232a12041d6838d0e5e112c37d81d48b1710942c5845c8bb71dac2c04583a21e34e228ec72b141d12668a280c0892f19a4760436786ce2a7a249c4bd16c511a65b284bd1631107e51186c103f627e21b9c4bd146d02865a381fb150d005e3528138800f001c00b8a151462489c5158a2f0bb628b402dc50d00b5005e00380170982287a00bc4c1000e286c9138a19086a2872003c00706e6005c05084bd16cd028619a862b16f22dd45bd850d02f62a142c18f7f1efa1bdc30e8af6802f001c1b984bd066a005c19a862b16e22a0480487030d4a03041768e9f16d5005e190857108161ca400b8b650a1a18ac5b04017864215c420587290c56005c2868a8302f60c842b8840b0e52143456384030dfa105c36189cc802f2dcc53f83210ae2102c394851d02f61b043c7849305de088c20186fd082e1c0c35287050d6a1a842da801703f61b0c24b8b3f01423df4578437396360cd458b8b190642158438186a50c562c542868f7f14c9001e2608373000e12ec5924007866a05ec3158ab9166e2ccc59c85e7053e135c2e1856f0a1a16bc20f846916221b747be800715d50dce2da90090e061a9430590090e061a9430790090e061a541b983350c5618447be8b0f09322b6c5854611866a18ac80487030d4a16d4308848f002e2b6c5354611a0121c1435a8ae91662001c2828b2a8c1f12ec591822b1639182e060848f002e29b2304c28b05dd181e2038b048c0b15c47a845f19ff228144bf85f113f5065606089fd1302065450345f18d863dc42b0444595c225b406089eb1542187c5cb4435891e2b6a189ca551f822b0a146c32101e20c4c21a86b715c217c436041f98b5e005a0cac31b09fe1b0a054c31b0889022e26b855920121c1c31d8705032a2d3c0cc81c9099a022c05482ef0e52184c14681f88c0710d4190831b12e115ae2f9856b141117ce18e8313064225022abc1cb2251079e2ab81e68a9b))) (q (q (ReplayFast.packedGroup 6 0xe5a0b1c00302c500ae001802a84d7000c2844253800647a2086c0030219056e001815a849f000c1e4412b800604aa116c00323950896001822c819f000c067421b8006455210cc00307c9031600180c48427000c8d64205800646aa0fbc0032055042e001810a820b000c08241e9800616920b6c32d0d9d01462f4805116b5053e2ac8565104103e647588ed01f223ba0a5c31b064624fa0a2c135063a21e209ac00705fd04560d6811480a7014c051412d88861f1c18a87c28247443433640ff95c20c5c4b640f98b523d2c38186a50bc615bc28682db0425036e2cb859d025a3e3a055c56f23dd01ee6e981a503423442030c01700c20292031c01d0d1215fc3a88372806f0cfc00780a50afe00dc00b40618afe003a02ac62b09f5014e0d381af008501467a585b30b522102021c3a71a3900e615085348027099c0a2400381b6015460a806100aa018c1e984af153a119c1d18053072a013c009805100860154001803917f630e463b8c89029e08641a784ed05c617ea031c06100d601bc02a8423094e018a030c05500060d6c030842300f644841f5407b815603fc1db8273224e015407f80ab00c20bdc64480f9024601ec8c8412380aa108c2a084e109be07d40f981230a1503e602a800306b636c4129406180aa305403080ab093e2e0c801846701f202141db80ff80aa0fea07cc00300aa3bc464483a100721374270814b02d605c40b28beb18a62fec07d822503d20b8414940ab80aa11c2031c2050746014c028804f00aa13746448c3918ee0ce41d2405581f201540358069004601b4037854f0b42138403181d3068e0d241a08007061e0b4c03b83d303e60f6405584b3228503e602a83a300a6014402785990b3e137421f8a9d07321e543c687910a0e31347bb406380aa1374390871f0e2e1c6403185a91fb6170c283848921f9018e10283a300a6013c26e87150e3e1c5c38c850701f1015603185990a8e11b407f80550b32167c2a785a10a821374270859305ee09b409a915903e613e41a5808322da0cd479284811e7205b48478c7c826b03fc2a7854104da0bdc02a85990a8e16841358743083e093c2c785f9067a01dc88f8003189a132c7b040ffa242015602a80db8b32151c236405580aa018e2cc85471fd101562a7854105ee018c136834301b607dc1358743083e093c2c783ff049e000c6168bed176e410410d805502a618bc1af83fc80c7164c2cc859f0b4204d4169806301d607dc8af834b066a0ccc207818522a212cc801406385ee04d42d082d304d62f7c2a7854104d2018c07f84cd190104d62cc854702690ffe26e858f1eae1b944b2426b8a9e1504134800306b611520fbc5a109c207dc1ff82d284a7153c2a0826b1856163a055c3d903de456c04280ab0929093e1278253174911565ff8db51e82163a20fc0031756307c3068c6081b7018460180db17450ffe270905a87f731fc2668c1487c7042429743d3804601ac09443b19c1e0a0469443a799ea064c64643a589da1e421d1c06f00da14a202dc5a900b50e7e02480450d1a34c42678d32873b0a044c3437786ee3fec4564397854614021bdc0c1091e23921bbc8ad0d0222f209dc13b1e590c7618e889c86e71c442bf839686cf22bc24788a48687454c5d18c0703262f6a189c5bb06420c8c48d43099c96064467742ff86420c8c43642f18102020c17f42ef8e460cac4d242e58c5a226215fc3210636224a15cc1030a5d03960728582853310948ca801b0901072e13d82770531026e04d8193196507260e581c91f5109961228fd4843f06d40bb910d061e167410f4215857209946f682e11d050846108860b04290af620580c2832f256c14589d4825b04b40cb42b984ca0b7c16e8dda855f36dc76f41ed8e6e07b46f5429f884a11fc10884810ba6116a14cc4fd1a2d04b6212812c81cb09dc072400d9d7a003474e42919d063a7413c8d48814f029c773428d999a36440c68e0a84eb011413d8fae84a310441f840c38aa60ec4061421f88fe014c27842118b221654240419f86ee1d6a0ccc4c91c3505660ac81991e120e8477f41679fbe0a620acc3a3033d055e72385d71c9505560b3815702a902a62b585f30151045608a8dca82ab38940aa81591b01067e1ce83a51e0506661cf83a71e0100d601a8e32832b005c0a6c343029900ce75f8def1d4600cc6a54119934a263a08acd6b031a32b2080ccb704a2384a006cd491bda003474140e584f634b200bcda9002e38c204ec23303e1022e0ea838d0756186c1f1810109cd00d66d5818d19c500ce0068e84802f06346704007a44e005c003803302f6022c04e841f022a00d44ff8fc1145100d613a80fd00b6284a019d227043e00cc01a80e513fe47f451440e584ea3d2c38286cb01ca03f48f889f281cb286425e8a34800f005c00385d1066a17e42b69227057205ec7be851d0116027407289ff130628248fd8a4681cb15642d48f4b0e0a1ad42ed409d832a2932045ca4b0be2030201aca1d097a28e2019c3731435005e00385d1066a17e42b69227006a0394096819f085a479c0bd84b9051a08441488033002e457c146821101160274178811903f60d9c6d440178ba204b414682110146022c04e829f05e2477c193867d002e2a6a04ec3130d81022e2d790090ab21c1438186fd0d6a1a9420b84a123c2) (ReplayFast.packedGroup 6 0xce405742e18ae615bc4f240b59d1a07b46fc82e11d91024e16e9177016a024a1e0c2a900ed0ed60b884a4871b37b40d58d4886c31094240848709360e32082c42508b23c9408283ea810745e4084808307190a3e2e78273866609aa055c4e509ce0a3c1da827305260de426e84e5079a1044055814b10c6135c43585e3077e15c42ad88070b9615dc36384c50bfa1b4c20e8483218609041b04273876a174426e84e5051e0f3420880ab0296218c43583bf0ae2156c24e849b097a215c13991950956113440383cb03fe36546ef84c5017109ce403849d0bc6218c0a5870b02f6204c3cc8272815710942ad80ab09120f0426b850d0b86451c36e86d90d4a158c2ec85a70b5e08b43fb864b093f17840a543c190ca400438286b50782216a055c4250ba2156c149848106f202ac43290010dfa131425e84830296214c24f817b09961b0463d85e08157170c055449f90ca214c800817b03621bf43608c0f0bc10ed627284c109bd0d8640987d50a560672055c55b0a1a02ac34d9146851f0f3425c828f10d60a3c272884106c2217a147c4e509ba156c24f828f076a12f4273885289db489c241449f89ba139424f828f90860a3c41e84e78c56131419a8482893f13741e6841109223c1c24f8b831dd2174421686fb23ce41bc00c85430aa20ccc19f826d0151139641a883309ba400438286b50ab6052c2b985810a2a20b2270c2a30362042a26ec3cd0f350c46425884d06220a7c4144311909e156419a8829081612f4422862b09ba212418883b51efa20da091c1730245137e14f884b0816213426ec3350c56213c1478848853f13142414057884a0a7c88b805689b7001c42a44d984fa2b2a269c4c1156d134631586c0895f268c4d0899f095e266407e84d0895f134c257899a89a7134c7be899489a726844cf840d051e13463608997244e131443f44af897a265a1b8c17f06e11286290845c88cb1dac0ce43a7874e38942648e2286c7132469240af94e62d345a489bb0ab202bc55d843f107102be41c8b4b08ca0a8c4dd83331fc23cfc0578a7312a207743578b4d168e0c8c0ff8e83065a0d8c46c4465969a28841908007066623644dd8a73065a12d476f4363a44e2d1c1b18b4d0b522cec5a485c9161102be15282a30666173c7918465018a02ba24ad07f0e091216084803089071f043de87bf0ab216a42f487b90e0a1ad43df87bd21d61ed2181c2a10605022624f83f080430084044445580421152121c0210485048e010812284d7008413541d980420762215c02108550bd601082f482b700840ad447b8042163204cc02101310066010801888db008429144658042119221cc0210a3510d6010851286eb00841ba437180420dc2032c02100c9108e0108438878f008427242658042136a0e9c02109a506d601084d0833300841e34031804200c2042c021010901be2668eb480b3132c02c406d84ca429a035cef3099a38f2034c2a30ba2093c0fb84b4809f489c003804f00d226e45388b3923f615344d34069809e01a42ac806f15b6123c03585d100d901be4db8a6f087e2ada036c5590b6e16a407e85e90e0a1c0c36586a50cee10943184069800e05ec21d806900d726bc58c864714c901a621a84bb1645013e0038b33136629ac2ac843f0d8205ec21d8b1f09762c52026c2a10845008e0cc8e188043008c010804d0f2e13043c5404d93ce008423d87950042279c23d84c10f0d008e010879309821e0a010c02300422b440c48ad100d20134027879f1f1501a6568846d00d601a40e98007054601b403781b50b721abc79f447f8342347a23dc47b0f22016c3ba447b891e130456d877c88db11b4390447185d60f9a236c71d0e1e1c7c4f387190c8e1c4a22ec571242d015e849845d00ae11f2087c5cb0aed022608780890301118e75f84cd1c410a0e141886288c306dc10a4199899a066222dcbe90bd91156151837503d1110e75284cb1c2510fe18d8be9218d108e11f831909fe0c0a20fc64b03ed0d0e2ac85a90fbe3d2c38286cb06861ffc8f8884885ef0c8c17b4343881e12ec247885510a614341a1440f90ae12ec42643ff834a33ea1fec50503cd0be62b7840b09b212120cec7f5000e226c2628a1c825b1c440ce82f8810701f404080830259039e1d59096811f039c04743fb812a0b421f5d0690901042e7f390370ba2042a1cbc39708f63ff21f2c5590b520c6c86743d99e4a050c15482d2818f031c35543d3800e052a1e4c10903623f9a1dbc0c522850e9e26684cb1d9d0e962b9850d0a7a47c21d1c8af03fe2232096c143053102a6054812c873306cc060439782163dea1cac8a306e7016c455435f8a1a1414569435b8ab6451a1a7c56f0a3d0c4640c8af706222a9418d834f066a18ac57a8af315e2296c2b0850d0ade2b6c15084c922390c4640c834f000e0cc47ec89a9128618ac57a8a5b06222bca1a7c8c7098a2b92188c54d15e1091e431880303f620f20a5c14b0c561f843ed87e30fca016c3f3414b866a1ec426287da81ff052c07f417582ea3d5c4f0851513c505d64ee817513b5090e1238242825b04b418843438b5243fa19cca8d171207ec566431da2260b4a17fc1fb11210bde2b98608816f025405b42e38ffa196c40642db9182241447081fb11610a4e212919e822b0454051427389ae090433d40038006)) (q (ReplayFast.packedGroup 6 0x17441c482c116e2272420a8b6885830e2419d8355207e1c1435a85d10746143402d82c1135d0e8e19d838906aa40fc38286cb0ba22a044e58fc316d50e2619d8355207e1c1436585cf0ba22a0c5b980c1139a3e4c5b643558ba221342e785d1109217443ff85d102961534425433b8ba216741998fdf12b2173c5ba8a8516f6273c2a68b7886630cc445984c515450cc62578aab149e2a9c2f285591552489c1d286c084e310fc24141ab835611fa0f3c33b03ce2b54150824883cf16dc2c381e7066209c41508a9a86772b7c1508a9e866316dc1fe431d896a439c25b42d583220b5215ece071cde133c73841a99bde3b6c0d48d4a857703141fd8180823b047421e834a83db0af40784113898617342d9848b15621c0c34a86a511be044c0f6888d03f215a4238887a83db119c0bd89b08347068c0238893098a28020d1c19d0346011c0fd82bb098a27c20d1c04714060aec4f98a03065206741508a2903da25d41f283ea807f00fc0d1430d926a24ac18e830d097a24c2186c9090f8a24dc2ac817b124e431c37e830d125a3df449483bf0bc609048a7833512650c3618682a3126e156436684c10dfa24244978417097a24c40bd824f124e0f0c14d91de863b24ac262886e861b001c3e24307972e111c360406f902e02ac41840238046132c03740f381e61f22117c22f20f50bfe14880c08113479c04442d58996063c65242bb833a0bfc44a429996322c1c55781fb14c90a46055882284db22f40fd88dc84c32b2c0fd80ae8067120c48288af04c2067419084030e0a1b2c13688bf066618ac47e80331fbe3d4c44683a3021e23547d984011a5900ce2418261120a067420187050d6a00cc43b426d920a15641364261920a120c457855904c222fc136c43f11190986482825b1fc20ccc7c88877111a18ac2e882f711fa06dc00084c907463a1a12dc3230636232a11dc349003d03be13080ee843f16c455a4189899a0622109c17908a9084615186a683a30c6c296830681cb039414841cf8182013c41941b184b606bc0d38d188313132c6b04119896e073425a40f3851e1f32058c6a504e900ce2ae888d0c0a2352012c81b01562152006c00d008e001c1a0834903a218ac7f5814b0a7e152c0198025019202c413680f302f6443425b846a81e70f2c0a785b5015217ac37e841723c22044055880a804b00cc20885d1068218ac0068047000e0d1c0d881cf0052009c0128361024e12e4239820f0f3602d44024033801a001c0a583410362073c0e880f3023200ca079c3411fd6152c0d8834902f6007c0e3821f01e60d5208cc5d106823fac31581b106920744014802706c210e425a83a90c6e11aa019c5d10c5604f401981d503120d8410880c4806717447be842d0c1d00361a3834103620d240e781d1033618ac7f585d11f2206dc29f854b0426109414c8361090200a42928489047607540f18f7d019206dc20880b104da00cc33a800d08c2171c15f85ad15cd00361e1811901ca0032019c739078600ca109c2a304260b4c2d184870c16120209dc2df02a204ea152c05b1319000e001831c84932a4454a8a931e8a22a419a8a690c56016c5474245899a13246c04233870a0212118c2fd05f60212116c58f0a0e254a0f7c103007a08c416941d38342063c0c9908882df15441258249085503b6212822c80cb08648598454808f001c1f5403f99be397415d8ec2803f007c22680ed048a47ac8db803f00fe07bc34282d5066205ec7ef85970b460a9487384b4807f11340768245236e0d047ec907b1fbd007e22680ed048a007c19d8fd90e7e46da00fc44d01da09148db844d00ca05bc04891eb23ee0d048868fd91fbe00fc0eb85a3055a074c01882d5054a3e3400382d9138e0fac0a585370712119400f804704ee09ec69b406584660192152c2a501da091418691f7236e0b540eb802f07a511963cc913b0181114e2328498889b08a4199844c8343427c0d281a119e511368e38fde85cf0b9c187444188da14ea20fc2652159016602c88c91c75103e2078b2109762c5a207c4c1092500fe34286630206071c8f580911fb200fa147c44d051d0d0e20587ca851f3df4147431f90260c64435428f90b2215c42a87cf0b52190442284250ba20a3c38286fd1f06105c18f834307d611044284343884a08640fb880f053618d486c431f86320c7c407821907d50a3e7878fad07d60c6420f41cd896607343e7885910ae16a480887050d6a215441590eb10a107362298301039a192c25284b300d20a3c199826b0b8212ec20783431095073625283eb089a3c3c3828f83039a12f44198441105907360608f0f0e06199c18f8805039a2172252c4bd1069114e229886b08a6205440484a5244e052c43484aba3f62192252c4bf0905114e02e844d063219440a585a908b612f43fe444d897a1f2a1f5c7f7033a1fcc3f684c500b6120c91387f087972094055886887870fac22642bf8796114a0a2c007028909d62d586ea844b001c15f402b844a00aa10bc3c321a906ee0dd8ace82e305c416c41c9838a0722024c049042d035606a827488b30c6c3608a5100b6294a226c7f910120c643e2441d8ff21fa418a880887d70fac18d8abc87d7249c1918a5483db28940fd8a04816b07b405a43cd835a06bc68543cb87960c6c18b896a879724f41918ade8673) (ReplayFast.packedGroup 6 0x240c4478573066618ac482803d05ae004447f85af0b121a6c1ad41618d2222c2008c8d3030e235c7a587050d96004419988a302c2220446891f111a9061e0cb88d68023220445188d70022061c0cbc5a911a9061e45a845b11ad004645a801111ad05862bd802c80070584001416f8766061a02ec05d062103be06b80ef059d05b6078803906ad01761c4816d098220c419a8559106616a42e2848f00ba17ac38186a50bb21434315882e82db130441a41499e2a3efc13a41459026203414f88151022489c069c05b0d81017601c83eb05460174069864b101a203c127816c81a701740a281490b5200e41f582a30296034c127829b0c6a3d2c7b886f481a70174069816d89820c420a2c14500ba034c7be85a90ab2214487490ea81a705144158f7d05c5017625e82e300720fac2d48f4b0dfa017425e84170e061a9438286cb054620b428a822b062203b414d814b01a6407c276414995b202ba0a2c0ab079601bc2d48f4b0e0a1ad4875881c807300e418a81450d82139c4064039828a219440a8149064a0cd424188090296080c120867d007105260a2862b10c905161588145056216bc82c814b03fe10720a2c2ed083904d64028869018216a40bd8811106207ec41f83350966053c41083db082217a4632849f0df904b607c812d10ae05ec01a84c5106504b607c865082273f6c7a585b316a503e607c8035028a04d405d8fe1026a044c09680f9017606741908035065a0a240e2801f066638aa089c135025a03e401a80bb05122a847f08333033a071400f8321022504d607c812d029205b409a803482db15644ef8034829303e41ea4145898a2ce209ac4c5156d04b64f580f9006a02ec144812d1fc2067422681c520120c84277412d806a26444f584af063613fc91840f981760a2400380f913d6156409a852b095e04b44db90c70e0a1ad491785030d6605d209ac00d016613044db40f981760d7407c8ae116722a84193840b026a003407141358512001c19a834b025a0bf409a81450c6e099c16480a2828b001c144816d05920abc1dd80a322be063c31140f981760d740038289066a03e41a582fd025a04d40a4814502db0f747f58768828b0a24017831b058601a40a2414981760d7418d8289066a18dc1148feb028b134c0594135800e0cd4144834b01ca18dc13382c9014609dc146412d866a0d2c3158ff682270a24715827b04ee3474705863709e503e600680f78166130402740bb809a02ec01a84c5129902ee026896d0ab21f5448880bb032e05ec49f843f061902ee25e894c809b013418080f70516157412680bb0b9e044c18b80f90889044e1808807063e0a0a05dc04d060203dc11e828b0aba02ec403831f10660c9c25083028177013407b855d062e02ec07cc43f0ee20bda05dc04d060203dc11e828b0aba09345508445064e0acc181404d81ee013407c80b3098208f4145855d10662ce455b8209000a1c1432a825703c6044c05d80070069044e135803a81f303e45708ab71026102c17b40f98ba208f4145855d084602ec01a817b000e489c0e7885705f2218a05dc19d017618ac08940bb847a0a2c2ae845d01761b6c36c85fd0cb23c3c07c825e822715744198b3914de2cc419185ef1e8e05b207cc32d154103de4c880f7095e052c00289eb009a03e40598113138609ac00384c3006903e60028423136e001c262803481ef26444f5855d047e0c640a590c70a4e1bf2071c4c101650136192833506660cfc1a08035009a0a2c0718ae110260c8c07b40e3851600d4071886b062e03de0e28e1281c70a2c2ae89df06320f7c1f5844304420a8c1cb404d93d6264402684ae8167213405980e302f611a2059cb7b158e0c6c4e680b30dfa105c3618a8281c7239c2628b1881bb00147c840b396f63f6c5b6409985520a9c1ba835105e900b63158feb006a00b401ec8e90982235a01ac033018100b601688e311ca016c467402d891e130406e88d280230c6c24140058582130c01680050582004425d88a6805b00b400282c10b9e05ec01a803d116222ac56d88ac807b130c1604035898622ba016c00505821744247802d151605ec2618366805b123c2638a6e80230b040bd8386800b001419983550582173c0168011006a44341b84035898612ec07c402d866600142ce833b06aa0b042e785d1061e05240ee802d006a0d1c10a84c3028a120a01ac4c3090600f409a821501c6098c7958fd5006900f6247803306f500b6002859d06660cec01e8f63221a00b41d18410807b0c3c125910d013200c42c281ef03e600f2016c59d000a3ecc199830f049617440a4910d06760d5416085cf005a3d8c1d180b3097203dc0b7839104b61ae424183db025903de1b5845707ce42bc1a380f70461096e3c483910d72130c053825b0646123c43a8adb10e50e8e7be83bc800b167419d83330582173c2e8817b0c8a001c79f910d024605cc12583a3096a12dc17a836d072201f41d58fd500090e8e19985cf058205ec32280071e7e154409181b70ba2166c1da834707460bf41f880b70ed10ed62e883e7222602d21d1cf8d07690e26261848286bb0cdc7ec800686ab0b041aa817b06b90d562ce833b0582173c2618903120a23fc43c854d111d0cee1998fde85830cec2e785d10b3a0ccc7ef82c1061a255c4a989550c8e2432160c33b0b9e)))) (q (q (ReplayFast.packedGroup 6 0x1a642cb834b0256006c902816500ea02d401e8035072a22b201fc06d17062e4c0338089004e174402480910c5600fc0c582590212082a01fc06d17062e4c0338089004e060c80185d1009202442fc8549240a129c7c683b308aa0fb434c81a3079e02c401f406780da009c2e88637009217e42a4862b096a019c03b92050382129c0c382f1000e00941a5407787c642cc1054067804e12d40368b83236a2e4c801862b023a174431b85f90a9605ec79f817d1ef61a641a5828900ea00f401a806708c6065c0e74075803a06f4229406d804e174431b80490bf2152c3158481233e042407380a700b20fc40af84b9096a0214056806d221a05ec79f8fbd041e0d2c0aa83a705120e3c15a852500ce0fac22981c5057a0ec40498e0e80db02442e8852f240a01b422a8235046501b6003816d034501262d18431085a3f7c8a140278ba217e4315822900ea0a5c024802700da01dc21680a1096a0ea412840a18ba217e411480770b463f7c2168297237211d40e0818480ef18ac2e885f9045201d40248029004e01b414b85490a7e01dc100848702ca09940b7862b005208042e885f90a96057c25c848d039a009417340778ba217e4315919f04423c9c30d83f7097101b614a85d1013207d415181f7058e0d32024c5d10bf208a414a834500ea152c315806d01ae012421284810212060488681e08093035c31585250ba217e4114834500da0a5c8dc80751e320a541e780c5014207a4240919f20f63c94793861b05623f840aa808501a2029c02c83a7073e0fdc0ac826f00920ddc03b82ef1d1e057474940d78c5617442fc8229068a01b414a80750a9202641e780c5014207a40ed801b0ba20f3c0f4907b02d603a2050c5a3085a3f7c0c54099893a126c132401b878e0a5414b826500363e342428486810b09146df84cb1afd01b61148075052e0a549028265013247040988f1903c60a242b685490a7e0f3c058816f20e602141fb80a7074e01b41b4812303b202840d182b5048902162028f2721ca3cf47ef808480db15b41fb861b06d24394091806d010902c68e08411016212e41f840b188ea3e3422a80ea8133109424d847d070a1154003802480ef1b042f2835f1d25004e03b82550996004c0dc810080db132403640858162028424880d7010a06cc04c8a7924522d5a06bc1df03fa0a7453e91fb1585028606080a107d22a844f58b9715c2079c33740b180da03040508339097a2ce2050c1130ab20b2a036c06d010a06cc04c84d50abe3f6c382870301622e0459783650d8102661248c8316a1021609b850d0a2a2c9c36084bd014101b629281df12160fa42d68ed51dee3a5416e8a9480cf00d4241803d06420c6c036806707a204da036c8bd1fb2226201dc5a3078a009400382a7007612cc0bc8439013207bc08b403b868a0cfc1a4803b02be0c1201dc025000e0a9c167803b00fa01e420f403b8b46009419f8349000e0b3c1c780d7078a0a9c21c817b0b3a084c0dd803b027e02147c6838508f900ee00382a71e860cfc1a480a30872168c2ce8597021a1d7431581ef2266029c05282d502ea026c1408042804b0cfc1a4814102f6443409181730052049c01284b7096a04640cc82f508520db414b833b02b607bc2cb857b07ee1e2404f91130639009619f814102e6048c8868025033200ec07a908f03de168c0b3403b867e05048868173004a06640918029000a045c1a9836d043204a41f5803b00da0c3c1178208807701e48c483450075045e2ff8116804b05040bd802500dd049e19f814102e6048c886817b06923fac21d842f240a0d142a483eb024e07bc09783f11f1a099425384eb042e05a2097c4b7096a0464097826482830a240a2814b02820f2c03782ff029e16a42f487050dfa1ad420b845d0d2220120e6c06f00ba479c012c4bd0049050619f805d068a48147f58141039a00ec1c7905f075107361a4805d067e0c140a0815f028a18ac1238feb0a9214fc1a292050296174425a84ad0376073425382cd1706061c0b783eb071e11943a991f9083907360a2805d067e0d2423e861b220a3c9c02c80a7064e117c20e414180ba0d2419f830502823fac902862b0ba23df4212822b039a099424d836f025e11f4142914307ed08ae02e84250692149423282210936446c3bc422186920fc423e80f51e4d085e0149111039a0db4097911b07dd08560ad84b6825f10941c28216825305cc8a581290a56189a01dc03b07d604bc01f4213867e0d248e04209868a00fa0fec30716b107ce0d39192837b07cc168418d837a08dc0c683fe83e7342415a81a080770d1416783c100ee00ec15385a302be0cfc1a48441086a06120f7c3592235025e006805c8097090c025408f811e06fc7b78095020606041a58f2b012e3cfa0f2ccbd099232fa074c1e500c9032607480c883bb10342058aea839f22641a78896832f0b94176834f1155061e216908d03fa05942538f8d042505a61ed86fe80270cf470e82c902d246d483984570046004c3158fa282c30c641cd403d807a1b2c481888f1162058401e86b51206223c2b9862b0666241416d813911e23df4466855b081a160428a88f882c323fc8f88904807b19fc01e88c102c2223a01ec03d11e204e625e8010807b1bdc481803d11c20ccc3158905027223fa01ec005084e086444e8f7d119a) (q (ReplayFast.packedGroup 6 0x16c010402b86e600f2010c03d0ab2222413886c0803f16a42da819c800b00141998021003e17e431580dd001600ac0058037111a13144db4037806e00f426289b8806f16a47a587030d4a00dc4b98545044d00de02d84c5111100ae4c98987054a2642010c01f01ba0f4a00fc01f0512002c1a280370042012401e4021803e0ccc1a48345006e03747b7802102fa44340da817f006210cc0f7862b000a17e42a5830f045e00fc2cb85251e2e002c022802b211a01d2022c1c500b20ec4196844e807f14941f5803f08ca3c947bd805f0579008600f8345006e037419980051ec6011419d822f004202443144045803e0d1401b8f6f01ba0ccc88683490016189c30084131e5e128c0228f4302861acc01f805307a20292022c333000a0ab4299403f8906119410e4037804a001c036812907cd007e199801f0c56011200fc0571fea1ae4005801f066644341a3803f051600142fc903505e60dfc02381c707920c3439c80e5006e07ac0c9834280af0ccc02b862b008a018a038c05904f606241b18d2280c73ef41a5405780ae18ac7d98045801600fc09680dd0516001c02287d70f96016c3e84057807e002c0968057001600fc145879f002200f4260805b0c56238c00d887280af015c06e862b00160d2c17882631f6e1064031405783363eca023c68500da198a01fc047007e066c00580570d723fd4199834701ba443400f903505e6081c0f8868501b2039404383eb08160c4a02bc047007e066c7d98688808f00fc1e4833303363ecc0d8403f807e011c00580498ab200cc2d485e9092a0042023c0dd001615642b98007008e16d48618f590e0a1ad422e88330a1a489c4174045866e05ec002833b0476165c15582ad00ce05dc1a582e90192236c0b1802f013e085201fc03d01ba05ec0038835097a216201bc3bb00e100d60d681aa80530d0401b4017864a072a005c00b008a00a400b803500da001c25e8830806b00d406085a9007e01244a58a6d156a13a44da4049897a002a00bc04500ce005a014c029001612f45864045801612a41c9403f8d5a00d200bc00b0952103a005c00b008a017401f8035002e01140248ac5087e272a01fc035002e012401f84c1087e2ad2005c00b00ed005e03b800b00ae00d42b28045018216a4024833100ba2fe400b405780ae3df403bc04516c61304590406d800a09ca02bc029008a2d042608b0c808b015c1c980450052015c05784250ba2086426d4067866a003400d404580ae2b2c022803506362152022c057008a1bf420b885500ae2b2c01a831b0705015e024800b00ce01b41bb80771efa01f4108805701e2104419e8341037e2ab4049846280fb01b406085c700ce002c2e88105006a42cc1bb807701823df4216841100fa15ec1a0833d0112029c23184890936020c28b8503020e19e4066809385a20b92044c0f1057e0ebc167407da1660ddc03e80768107112c1cb407d8ba20d84556808280ef3df42e8862b082242cc1b081091ef60f2402c406d84fa00d406085a9066a479c00682a102c201b400d890e80db00d412083271e4204d2033c03516b6002c0148abf13820c9c1208f21107d012654488ad005229e47be817b006a489c06085a9006a201452f8a5314da263c28c8a96808b00d478a8b7e807f13044da4029807e00a45408029009201145444029809200fc01480c1086e07ec13e8b6304c210ec26d404980520cd431580c1092200d42f18421097a2cbc26b85c30092286c53688470de207e2024c0290952103c2e884bd066a0304211821e808b2014014833523ce18ac0bd80c1006a001c22c806914a6263c811829b081100fe060803f03f6119c13e840e807f13045364029818200a401f84bf11421362014c301005100fe06088ad086e00d4248826d066600b42a58f3f11320b940fc84830de20c84332811a806b00d45c384bd166d00d680e827d13d2090459b857906022a7c27a86910cfe19743659227172a07fc0878401050d00a613e8392802f26ac1cc89cb1efa12ec4e94015803618ac00a803f1f66009c01e85e3014e047401a85a9002e102c47d888b10ea08f42b38fad0e0a0fe42ba4017814e119c7188d4b1dd6038402284011dd23b948da84790c3608046d48def1dc61ccc014815301f6031c1d08017039244441118ea2807f00540cd80a7007e3ba48da8da9240a012415b8637237237bc00b807d017101266a58f8108023b9201fc015014e00fc20580c109120adc31b91b91706101c20585d10bf218ac21286e907ee181c57f814915f500fe00a80a71f0213340cf4015802a3ecc0138010802b029c315811d007e0d1418282b7002a3c5c02484cd1db6352c05e839d1d09012671b8e2f1c16070c362403f814e18ac08e848906960bac01f84cd071603045978b370b8616a4825403f803648140cd80a70c5604747518eeb1c623b6c06f82231dd246d416c8da90e663b8c0a983a1007e1e0406a87651a9618dc00b403f8446037c0cd80bb009e14343bd8642804f07cc71581af1a39006e2e885f90a9614fc3158027003600fc14980e70c36012479f830f01b60fc2024c5d10bf214fc2a5803f084a120408491431efa13dc41d907d05d208141a5403f884a026424e834b04d2081439e401b804e02442e886370bf215242a5862b00da04748018067007e443479f830f041e) (ReplayFast.packedGroup 6 0x17442d18017011611f40398b55023a003a00bc3350c56457c7be803b20e61494007c00f0146029400b81748013001c00c8013002a457c00f82a300220614256801b064a17dc19e85f5067e0314129855507c212e400483d90d1200dc1688d0901f200848da84e3020a01ec26185d508ee243479a89588037004400c8013002a012401240198062102c0278184802b004c00a8019003600440e2871b1e4a0f8c0ca401b814e0e9c00f8335038218ac1a58059036e006c88980ef0329006e19a862b00ce104c1e180ff0c021b4416e81570322334200cc015003e001c8da8001032a0b4c07785d10122168c1a5833500c90056009801f000e0cf417d82fd068a18ac00c91b5000205c421e819500d20054048801d0b460aa484180348033016401180a700e20084257831b1326244c194801b0ed20042009c01f000e02540dd8637003202dc7d98335009e18ac18291c1081609fc1a584c1032a46d416482c5027a029c00980b3045a0c2200cc63703763ecc19a804f00ce102c00080b7060a029c133834b0d160532003c0070c6e0064003804307e241c419a801b038211248df4007891a040c0028019008a001c020803c800f01140218019066a123400382a3038218ac1f8803d222614c41428292808b0064002841104720fcc0ee831b0bbd010e0088043091a040c7928005147a0972021d061002200141f1825c807b198c839844907e100e6014846f06460c5c55c4037802200a40748091012a032a01acf8108f500ce538831b14a100c6202800b000a00cc01885d11efa4754216801f00d2102c01a84e1090e411c1d6811e806b17440058005003e0a8c06280291efa00d4090804f003e0a8c0148011147a14bc84681d3057500d62e8800b000a007c15180c500523df482a815f009e0214008852f038a07940c980a68063002c01980051efa102c14c8031005900ce005840d0cc2002c206840b15d619cc2df86fd082e00142ef802906fa013c0084031809e00a6014800a805b130c00840298066001402e8145005a156401882a3029600d401380290b5203b414d8635219e0c641478067030900d6002814500ba17440a58241006600b42ac80310546086c7be829b0c6a0c2c7b88050806700cc00884c500dd00ce0168559244e052c055879b05221fec1d2881e805b00140a2886b005a0cd40c2880903f6210c7be83ca805b052c00281450c5600b2018c005003d00be0148027005e00dc21285d1244e2ccc17089b90a1a00c48ca848106f212240928b2c806304c453882a10cdd00be25d8b1a80572c440fd8a70805300ac25f8028805700a40138011244e00ac25e85bf0e0a1b2c33b81fb01fa29aa015d227000a07f414e91fb097a29c2014c027015e07ec0148011244e02bc013849100562b6c543402b800a0ce2014c027015e07ec01c4027800a06140138b2301c6009c026806712b5009e013804d097a019c4a64027897602ca012c047006a34340d28dcc8033001400080270032174400f82a300521ac41db81d5018a00c404a83350c5617e400d853b036e14fc23a81e9005610dc012848d009e114420583f5082208e2012c01f036e0514055814b01e600940728319005900ae002801f00021744067848d0c6a07340a5806b017e446c0174029800229d401340198ba21bec2168019003d009e0008005004e084400f4027800a061200fc01f0682011400f802b0022231401383cd0719009e1e4801f803e00ac0198011007a00440138a3d037641840818114803f00ac0198011003e0ae41f1906105a206840c7825d22be07b438d401f80520cfc015838100a6010c005801f0096027200fc033067a0cfc015801104ce02a40c681c50202245c492801f03a2241a029c02b1f65012e89a8266808700ac1c08011222e3cbc168807f23a602a2014c33f00560e04019800b00a602a402b8043003a099c0148f2f00fe07d200ec01105720f8c34481a1003a063c3a2404380560614021852f22be023408883d70961010e02980a9067e010c01590b31e5e040c04080790096106a021c33f00a602a41338057006600ac008800f038a010c0eb860304f2026a02bc00b005600cc830808f1e3e00a2029c00b067e00ac0198053147a41840818f1f00c1014e005802b00660044168911707c600a4015801105a20126224870a808f00d40d381af1a05011601980c3005600fe2628010807b13140614039898a299a01bc4bf002100ce005805d006610b41f581450056004401b85d110d6052c2d78039065615cc36f867f0cfa1b2c352863110ca080c404403787d605140158037002100ce1f5814500560044019803787be052a019c02b002212fc42c402d90d612ac404402b805a001c012802a805b001c054806700b900ae003805d000e0cd404b834b002a0bc4131841880430a2c18b84ae80230014008803d003e120c112800b006616fc381802b004218ac1928203113e274443e4021806600f42df87030d4a0e540198fbb004100ae01e80051122224c22d887a804300f42ac800511760ee4443401180160084002803d0ab2004424184c1116e229421f888280430014019803d0ab204e4010857b005a00442058571005622e44428483087e229a015c5d1000a15641518211018a16fc38286b50b02140c35986791e4a41a40a34021800a00cc01e80110056))) (q (q (ReplayFast.packedGroup 3 0x1ae4007c2f3118a061401881a88013003c0028013001200fc00a84c100ce2b24033862b16ea47ec4e7401580ce13045424009800a00cc0028009157200ac018862b1efa2ccc575855b074a26e2009c0050636004c5288005095e191c268400f800a00e400780138c56004a007c005000e00e40e383c90786005c4a0800f08160d24002801b001a005200dc00500221ae4179801b02662b242e880551e91006e3738de4802f00141e183170c5625a48fd8912802b13045644013800a0c6c069400f897a2b32004cab9005e2c92003c005003e0a8c0038013003200548af8009066a18ac2088449211e0f843b4820d00d2) (ReplayFast.packedGroup 2 0xa8c00380090002003400886b90216003a000c00700120d241a38005003e0ac40008003002600542478ec11be23b7475282df02a23cb433888c50c9a353413d832e802b001c0048347000a007c001801300020d2415888c50c56006400a908f08c208340728988802b125c76d8ea3027637ba009c0050336)) (q (ReplayFast.packedGroup 1 0x41a08006800300040138005000e000c07b40058002001c0138003005a02ca001c005003e174421684e120aa121c006869f09360152000c005003e) (ReplayFast.packedGroup 0 0x290016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24191 : (runProg 6 (evenMask 217) (s24191,get4 s24191 0) p24191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h77 h78 h87 h91 h94 h96 h103 h112 h114 h124 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have good : Claims4 f s24191 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4805 u78 78) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5329 u103 103),Z938,Z938⟩,⟨(R u47 Z1995 47),Z6298,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z3341,Z7399,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4926 u87 87) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,(R (R Z5477 u91 91) u120 120),Z1146,Z1146⟩,⟨(R Z2238 u111 111),Z6666,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3595,Z7586,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5051 u120 120) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z5699 u124 124),Z1447,Z1447⟩,⟨Z2665,Z6899,Z2665,Z2665⟩,⟨Z3875,Z7806,Z3875,Z3875⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z5205 u87 87) u124 124),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1789,(R Z5828 u120 120),Z1789,Z1789⟩,⟨(R Z2880 u64 64),Z7077,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4539 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4845 u78 78) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5374,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2089 57),Z6370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,(R Z7434 u94 94),Z3388,Z3388⟩⟩,⟨⟨Z243,(R Z4954 u91 91),Z243,Z243⟩,⟨(R u57 Z1248 57),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6740,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3675,(R Z7645 u94 94),Z3675,Z3675⟩⟩,⟨⟨Z466,(R Z5084 u120 120),Z466,Z466⟩,⟨Z1519,(R (R Z5728 u103 103) u120 120),Z1519,Z1519⟩,⟨Z2689,Z6939,Z2689,Z2689⟩,(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R u47 Z712 47),(R (R Z5232 u87 87) u124 124),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u4 Z1834 4),Z5962,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2943 121),Z7123,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4682 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4865 u78 78) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5406 u114 114) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2161 u46 46),Z6469,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3471,Z7462,Z3471,Z3471⟩⟩,⟨⟨Z304,(R Z4977 u126 126),Z304,Z304⟩,⟨Z1311,(R Z5548 u124 124),Z1311,Z1311⟩,⟨(R u48 (R u47 Z2406 47) 48),(R Z6789 u46 46),(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,⟨Z3778,(R Z7692 u94 94),Z3778,Z3778⟩⟩,⟨⟨Z532,(R Z5113 u126 126),Z532,Z532⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5757 u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u117 Z2738 117),Z6980,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4233 u87 87)⟩,⟨⟨(R Z756 u111 111),(R (R Z5273 u87 87) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u53 Z1885 53),Z6050,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2999,(R Z7159 u46 46),Z2999,Z2999⟩,(R (R Z4749 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4894 u78 78) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,(R (R Z5452 u91 91) u126 126),Z1114,Z1114⟩,⟨Z2186,(R Z6562 u94 94),Z2186,Z2186⟩,⟨Z3547,(R Z7522 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z352 4),(R Z5019 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R (R Z5584 u124 124) u126 126),Z1349,Z1349⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6842 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3830,(R Z7739 u94 94),Z3830,Z3830⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5180 u114 114) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1729,Z5791,Z1729,Z1729⟩,⟨(R u53 Z2759 53),Z7022,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z859,(R (R Z5303 u87 87) u120 120),Z859,Z859⟩,⟨Z1964,(R Z6130 u94 94),Z1964,Z1964⟩,⟨(R Z3078 u64 64),(R Z7223 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R Z4779 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z966 u87 87),(R Z5338 u126 126),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2033,Z6314,Z2033,Z2033⟩,⟨Z3355,Z7412,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z176 1),(R Z4932 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R (R Z5484 u91 91) u120 120),Z1182,Z1182⟩,⟨Z2242,(R Z6694 u46 46),Z2242,Z2242⟩,⟨Z3620,(R (R Z7593 u46 46) u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5058 u87 87) u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1472 u13 13),(R Z5709 u103 103),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2669,Z6906,Z2669,Z2669⟩,⟨Z3879,Z7835,Z3879,Z3879⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z5213 u87 87) u91 91),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1805,(R (R Z5835 u124 124) u126 126),Z1805,Z1805⟩,⟨(R u57 Z2921 57),Z7089,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4546 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4850 u78 78) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z5380 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2117 121),Z6382,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3417,Z7442,Z3417,Z3417⟩⟩,⟨⟨Z251,(R (R Z4960 u91 91) u114 114),Z251,Z251⟩,⟨(R u121 Z1271 121),(R Z5529 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z6746,Z2295,Z2295⟩,⟨Z3719,(R Z7650 u94 94),Z3719,Z3719⟩⟩,⟨⟨(R Z488 u78 78),(R Z5090 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1565,(R (R (R Z5739 u103 103) u114 114) u120 120),Z1565,Z1565⟩,⟨(R (R Z2716 u114 114) u124 124),Z6944,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z4127⟩,⟨⟨Z722,(R Z5249 u87 87),Z722,Z722⟩,⟨(R u68 Z1848 68),Z5982,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2947 57),(R Z7131 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4697 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4871 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5412 u120 120) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2173,(R Z6478 u46 46),Z2173,Z2173⟩,⟨Z3493,(R Z7475 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4998 u120 120),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1328,(R Z5557 u126 126),Z1328,Z1328⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6800,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,⟨Z3787,(R Z7701 u46 46),Z3787,Z3787⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z5142 u103 103) u114 114),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5764 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2744 117),(R Z6992 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4242 u87 87) u124 124)⟩,⟨⟨(R u48 Z771 48),(R Z5280 u87 87),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u117 Z1914 117),Z6066,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3013 57),Z7191,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1124 u94 94),(R (R (R Z5458 u91 91) u103 103) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2191,Z6602,Z2191,Z2191⟩,⟨Z3568,(R Z7529 u94 94),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z366 68),(R Z5027 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1367,(R (R Z5660 u103 103) u124 124),Z1367,Z1367⟩,⟨Z2585,Z6857,Z2585,Z2585⟩,⟨Z3837,(R (R Z7755 u46 46) u94 94),Z3837,Z3837⟩⟩,⟨⟨(R u68 Z586 68),(R Z5185 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1739,(R Z5802 u114 114),Z1739,Z1739⟩,⟨(R u53 Z2763 53),Z7042,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4406 u120 120)⟩,⟨⟨Z885,(R (R (R Z5308 u87 87) u120 120) u126 126),Z885,Z885⟩,⟨Z1969,(R Z6153 u46 46),Z1969,Z1969⟩,⟨(R (R Z3179 u46 46) u64 64),Z7242,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R (R Z4784 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4822 u78 78) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R Z5360 u124 124),Z970,Z970⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6326,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3373,Z7423,Z3373,Z3373⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4937 u91 91),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1205,(R (R (R Z5495 u91 91) u114 114) u120 120),Z1205,Z1205⟩,⟨(R u48 Z2254 48),Z6722,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3637,(R Z7619 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5070 u87 87) u124 124),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1505,(R (R Z5715 u103 103) u126 126),Z1505,Z1505⟩,⟨Z2673,Z6912,Z2673,Z2673⟩,(R Z3987 u78 78)⟩,⟨⟨Z666,(R (R (R Z5219 u87 87) u91 91) u124 124),Z666,Z666⟩,⟨(R Z1816 u103 103),(R (R (R Z5860 u114 114) u124 124) u126 126),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 Z2930 121),(R Z7097 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4604⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z5388 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2125 121),Z6418,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,(R Z7447 u94 94),Z3425,Z3425⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4964 u91 91) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1288,(R (R Z5536 u103 103) u114 114),Z1288,Z1288⟩,⟨(R (R Z2342 u111 111) u125 125),Z6779,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3737,Z7665,Z3737,Z3737⟩⟩,⟨⟨Z493,(R Z5094 u91 91),Z493,Z493⟩,⟨(R u96 Z1582 96),(R (R Z5744 u103 103) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u53 Z2725 53),Z6965,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4178 u124 124)⟩,⟨⟨(R u77 Z732 77),(R (R Z5260 u87 87) u103 103),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u68 Z1857 68),Z6006,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2951 57),Z7138,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4734 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4877 u78 78) u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z5420 u91 91) u103 103),Z1088,Z1088⟩,⟨Z2177,Z6514,Z2177,Z2177⟩,⟨Z3503,Z7501,Z3503,Z3503⟩⟩,⟨⟨(R u4 Z335 4),(R Z5007 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1336 u94 94),(R (R Z5573 u114 114) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6812,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3801,(R Z7719 u46 46),Z3801,Z3801⟩⟩,⟨⟨(R u4 Z554 4),Z5149,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1689 65),(R (R Z5775 u114 114) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2751 117),(R Z6999 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4270 u103 103)⟩,⟨⟨(R u96 Z792 96),(R Z5287 u87 87),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1945 u46 46),Z6078,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u127 (R u121 Z3037 121) 127),Z7196,(R u127 (R u121 Z3037 121) 127),(R u127 (R u121 Z3037 121) 127)⟩,(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4915 u114 114),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1128 u94 94),(R (R (R Z5462 u91 91) u103 103) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u47 Z2207 47),Z6622,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3581,Z7559,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z373 68),(R Z5034 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1404,Z5675,Z1404,Z1404⟩,⟨Z2635,(R Z6879 u46 46),Z2635,Z2635⟩,⟨Z3859,Z7782,Z3859,Z3859⟩⟩,⟨⟨(R u68 Z592 68),(R Z5194 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1760,(R Z5807 u120 120),Z1760,Z1760⟩,⟨(R u53 Z2809 53),Z7068,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4498 u120 120)⟩,⟨⟨Z911,(R (R Z5316 u91 91) u103 103),Z911,Z911⟩,⟨Z1973,Z6182,Z1973,Z1973⟩,⟨(R Z3183 u46 46),(R Z7252 u94 94),(R Z3183 u46 46),(R Z3183 u46 46)⟩,(R Z4794 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4840 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z5368 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6350,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3382,Z7428,Z3382,Z3382⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4948 u120 120),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5500 u91 91) u124 124),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2266,Z6735,Z2266,Z2266⟩,⟨Z3644,Z7637,Z3644,Z3644⟩⟩,⟨⟨Z459,Z5076,Z459,Z459⟩,⟨Z1509,(R (R Z5722 u103 103) u124 124),Z1509,Z1509⟩,⟨Z2679,Z6934,Z2679,Z2679⟩,(R Z4032 u78 78)⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z5225 u87 87),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨(R u4 Z1827 4),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2936 121),(R Z7108 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4673 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4860 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5394 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2138,(R Z6434 u46 46),Z2138,Z2138⟩,⟨Z3451,Z7455,Z3451,Z3451⟩⟩,⟨⟨Z290,Z4971,Z290,Z290⟩,⟨Z1304,(R (R Z5540 u103 103) u126 126),Z1304,Z1304⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6784,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3762,Z7676,Z3762,Z3762⟩⟩,⟨⟨Z517,(R Z5104 u103 103),Z517,Z517⟩,⟨(R u96 Z1637 96),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u53 Z2732 53),(R Z6972 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨Z739,(R (R (R Z5266 u87 87) u103 103) u126 126),Z739,Z739⟩,⟨(R u68 Z1863 68),Z6030,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2955 57),Z7143,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4745 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4881 u78 78) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1100,(R Z5444 u91 91),Z1100,Z1100⟩,⟨Z2181,(R Z6545 u94 94),Z2181,Z2181⟩,⟨Z3536,Z7510,Z3536,Z3536⟩⟩,⟨⟨(R u4 Z345 4),Z5013,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1340 u94 94),(R Z5578 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6824,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3826,(R Z7733 u94 94),Z3826,Z3826⟩⟩,⟨⟨(R u4 Z563 4),(R Z5163 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1706,(R Z5781 u126 126),Z1706,Z1706⟩,⟨(R u53 Z2755 53),(R Z7005 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4314 u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R Z5298 u87 87) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6102,Z1957,Z1957⟩,⟨(R Z3073 u64 64),Z7213,(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4770 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4919 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z5469 u91 91) u120 120),Z1135,Z1135⟩,⟨Z2224,Z6646,Z2224,Z2224⟩,⟨Z3589,Z7576,Z3589,Z3589⟩⟩,⟨⟨Z387,(R (R Z5045 u114 114) u126 126),Z387,Z387⟩,⟨(R Z1420 u32 32),(R Z5693 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2648,Z6889,Z2648,Z2648⟩,⟨Z3866,(R Z7792 u46 46),Z3866,Z3866⟩⟩,⟨⟨(R u77 Z640 77),(R Z5200 u87 87),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1765,(R (R Z5812 u120 120) u126 126),Z1765,Z1765⟩,⟨(R u53 Z2822 53),(R Z7072 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4533 u103 103)⟩,⟨⟨(R Z916 u114 114),(R Z5322 u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u47 Z1979 47),(R Z6217 u46 46),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7261 u46 46),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,(R (R Z4799 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4808 u78 78) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,Z5330,Z941,Z941⟩,⟨Z2000,Z6302,Z2000,Z2000⟩,⟨Z3351,Z7400,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z173 68),(R Z4928 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R (R Z5478 u91 91) u124 124),Z1151,Z1151⟩,⟨Z2239,(R Z6673 u46 46),Z2239,Z2239⟩,⟨Z3596,(R Z7588 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5052 u120 120) u126 126),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1469,(R (R Z5702 u120 120) u124 124),Z1469,Z1469⟩,⟨Z2666,Z6902,Z2666,Z2666⟩,⟨Z3876,Z7810,Z3876,Z3876⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z5206 u87 87) u126 126),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1790,(R Z5830 u126 126),Z1790,Z1790⟩,⟨(R Z2881 u64 64),(R Z7078 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4540 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4846 u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5377,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2095 57),Z6377,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3412,Z7438,Z3412,Z3412⟩⟩,⟨⟨Z248,(R (R Z4955 u91 91) u103 103),Z248,Z248⟩,⟨(R u57 Z1254 57),(R Z5521 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2292 u124 124),Z6742,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3684,(R Z7646 u94 94),Z3684,Z3684⟩⟩,⟨⟨Z476,(R Z5085 u124 124),Z476,Z476⟩,⟨Z1520,(R (R Z5729 u103 103) u124 124),Z1520,Z1520⟩,⟨Z2690,Z6940,Z2690,Z2690⟩,Z4058⟩,⟨⟨Z713,(R (R Z5233 u87 87) u126 126),Z713,Z713⟩,⟨(R u4 Z1836 4),Z5970,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2944 121),(R Z7124 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4686 u114 114) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z4866 u78 78) u126 126),Z88,Z88⟩,⟨(R u117 Z1056 117),(R Z5408 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2163,Z6470,Z2163,Z2163⟩,⟨Z3472,Z7466,Z3472,Z3472⟩⟩,⟨⟨Z306,(R Z4991 u103 103),Z306,Z306⟩,⟨Z1316,(R Z5549 u126 126),Z1316,Z1316⟩,⟨(R u48 (R u47 Z2408 47) 48),Z6791,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,⟨Z3780,(R (R Z7693 u46 46) u94 94),Z3780,Z3780⟩⟩,⟨⟨(R Z540 u91 91),Z5129,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1649 96),(R Z5758 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2740 117),(R Z6982 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4234 u87 87)⟩,⟨⟨Z758,(R (R Z5274 u87 87) u124 124),Z758,Z758⟩,⟨(R u117 Z1903 117),Z6054,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3001 57),Z7161,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4895 u78 78) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1115,(R (R Z5454 u91 91) u103 103),Z1115,Z1115⟩,⟨Z2187,Z6570,Z2187,Z2187⟩,⟨Z3550,(R Z7525 u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z353 4),Z5024,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1358,(R Z5653 u103 103),Z1358,Z1358⟩,⟨Z2576,(R Z6843 u94 94),Z2576,Z2576⟩,⟨Z3832,(R Z7742 u94 94),Z3832,Z3832⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5181 u114 114) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1734,(R Z5792 u120 120),Z1734,Z1734⟩,⟨(R u53 Z2760 53),(R Z7023 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4362 u91 91) u126 126)⟩,⟨⟨Z864,(R (R Z5304 u87 87) u124 124),Z864,Z864⟩,⟨Z1965,Z6138,Z1965,Z1965⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7228 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R (R Z4780 u78 78) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4814 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u91 91),(R Z5352 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u48 Z2038 48),Z6318,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3357,(R Z7413 u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4933 u87 87) u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1186,(R (R Z5485 u91 91) u124 124),Z1186,Z1186⟩,⟨(R u48 Z2243 48),Z6713,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3632,Z7599,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z427 65),(R Z5063 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1473 u13 13),(R Z5712 u103 103),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2670,(R Z6907 u94 94),Z2670,Z2670⟩,⟨Z3881,(R Z7838 u46 46),Z3881,Z3881⟩⟩,⟨⟨(R u77 Z651 77),(R (R (R Z5216 u87 87) u91 91) u114 114),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R Z1813 u103 103),(R (R Z5854 u114 114) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2922 57),(R Z7091 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4548 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4851 u78 78) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z5385,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2119 121),(R Z6386 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3418,(R Z7444 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z257,(R Z4961 u91 91),Z257,Z257⟩,⟨(R u121 Z1279 121),(R Z5530 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u13 13) u46 46),Z6749,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3726,(R Z7656 u46 46),Z3726,Z3726⟩⟩,⟨⟨Z490,(R (R Z5091 u91 91) u103 103),Z490,Z490⟩,⟨Z1567,(R (R (R Z5740 u103 103) u114 114) u124 124),Z1567,Z1567⟩,⟨(R (R Z2717 u120 120) u124 124),Z6953,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u47 Z723 47),(R (R Z5254 u87 87) u120 120),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u68 Z1851 68),(R Z5990 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2948 57),(R Z7132 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4872 u78 78) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5413 u120 120) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2174,Z6486,Z2174,Z2174⟩,⟨Z3495,Z7477,Z3495,Z3495⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R Z4999 u124 124),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨Z1329,(R Z5562 u120 120),Z1329,Z1329⟩,⟨(R u48 (R u47 Z2461 47) 48),Z6801,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,⟨Z3789,Z7703,Z3789,Z3789⟩⟩,⟨⟨Z546,(R (R Z5144 u103 103) u120 120),Z546,Z546⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5765 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u117 Z2745 117),(R Z6995 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4243 u87 87) u124 124)⟩,⟨⟨(R u48 Z773 48),(R (R Z5281 u87 87) u120 120),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u117 Z1917 117),Z6070,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z3014 57),(R Z7192 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4757 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R (R Z5459 u91 91) u103 103),Z1125,Z1125⟩,⟨(R u47 Z2194 47),Z6606,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3575,Z7533,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z367 68),Z5031,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1394,(R (R Z5661 u103 103) u126 126),Z1394,Z1394⟩,⟨Z2613,Z6861,Z2613,Z2613⟩,⟨Z3840,(R Z7757 u94 94),Z3840,Z3840⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5188 u120 120) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1740,(R (R Z5803 u114 114) u120 120),Z1740,Z1740⟩,⟨(R u117 Z2789 117),(R Z7043 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4410 u124 124)⟩,⟨⟨Z888,(R (R (R Z5310 u87 87) u124 124) u126 126),Z888,Z888⟩,⟨Z1970,(R Z6154 u46 46),Z1970,Z1970⟩,⟨(R Z3180 u64 64),(R Z7244 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4785 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4823 u78 78) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z5363 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6330,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3375,(R Z7424 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z207 65),Z4938,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1207 u32 32),(R (R (R Z5496 u91 91) u114 114) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2256,Z6724,Z2256,Z2256⟩,⟨Z3639,Z7621,Z3639,Z3639⟩⟩,⟨⟨Z440,(R (R Z5071 u87 87) u126 126),Z440,Z440⟩,⟨Z1506,(R (R Z5719 u103 103) u114 114),Z1506,Z1506⟩,⟨Z2674,(R Z6913 u46 46),Z2674,Z2674⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z669,(R (R (R Z5220 u87 87) u91 91) u126 126),Z669,Z669⟩,⟨Z1818,(R (R Z5863 u120 120) u124 124),Z1818,Z1818⟩,⟨(R u121 Z2932 121),Z7098,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4856 u78 78) u103 103) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5391 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2126 121),Z6422,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z7448 u94 94),Z3427,Z3427⟩⟩,⟨⟨(R Z279 u78 78),Z4967,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1299,(R Z5537 u103 103),Z1299,Z1299⟩,⟨Z2379,Z6780,Z2379,Z2379⟩,⟨Z3741,Z7667,Z3741,Z3741⟩⟩,⟨⟨Z512,(R Z5097 u91 91),Z512,Z512⟩,⟨(R u127 (R u96 Z1583 96) 127),(R (R Z5745 u103 103) u126 126),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u53 Z2728 53),Z6966,(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z4182 u126 126)⟩,⟨⟨(R u77 Z733 77),(R (R Z5263 u87 87) u103 103),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u68 Z1859 68),Z6010,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2952 57),Z7139,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4878 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R (R Z5427 u91 91) u120 120),Z1090,Z1090⟩,⟨Z2178,(R Z6518 u46 46),Z2178,Z2178⟩,⟨Z3505,(R Z7502 u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5008 u103 103) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1337 u94 94),(R (R Z5574 u114 114) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2507,(R Z6819 u94 94),Z2507,Z2507⟩,⟨Z3803,Z7721,Z3803,Z3803⟩⟩,⟨⟨(R u4 Z557 4),Z5160,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1694 65),(R (R Z5776 u114 114) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7001,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z4294⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5288 u87 87) u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1948 u46 46),Z6082,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z3039 121),Z7197,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4764 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4916,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1130,(R Z5465 u91 91),Z1130,Z1130⟩,⟨Z2213,Z6630,Z2213,Z2213⟩,⟨Z3583,Z7567,Z3583,Z3583⟩⟩,⟨⟨(R u68 Z378 68),(R Z5042 u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1415 u32 32),(R Z5676 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2639,Z6884,Z2639,Z2639⟩,⟨Z3860,(R Z7783 u46 46),Z3860,Z3860⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z5197 u87 87) u103 103),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1761 u114 114),(R Z5808 u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2810 53),Z7069,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4502 u124 124)⟩,⟨⟨(R Z913 u114 114),(R Z5317 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1974,Z6202,Z1974,Z1974⟩,⟨(R u128 (R u127 Z3242 127) 128),(R (R Z7253 u46 46) u94 94),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩,(R (R Z4795 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4841 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5369 u103 103) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6354,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3384,Z7429,Z3384,Z3384⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4949 u124 124),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1235,(R (R Z5501 u91 91) u126 126),Z1235,Z1235⟩,⟨Z2270,Z6736,Z2270,Z2270⟩,⟨Z3647,Z7641,Z3647,Z3647⟩⟩,⟨⟨Z461,(R Z5077 u103 103),Z461,Z461⟩,⟨Z1510,(R (R Z5723 u103 103) u126 126),Z1510,Z1510⟩,⟨Z2680,Z6935,Z2680,Z2680⟩,(R (R Z4034 u78 78) u120 120)⟩,⟨⟨Z705,(R Z5227 u87 87),Z705,Z705⟩,⟨(R u4 Z1828 4),Z5923,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2937 121),Z7109,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4862 u78 78) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R Z5403 u114 114),Z1018,Z1018⟩,⟨Z2151,Z6442,Z2151,Z2151⟩,⟨Z3456,Z7456,Z3456,Z3456⟩⟩,⟨⟨Z301,(R Z4973 u114 114),Z301,Z301⟩,⟨Z1305,Z5543,Z1305,Z1305⟩,⟨(R u48 (R u47 Z2402 47) 48),Z6785,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,⟨Z3763,(R Z7683 u46 46),Z3763,Z3763⟩⟩,⟨⟨Z518,Z5106,Z518,Z518⟩,⟨(R u96 Z1638 96),Z5753,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2735 53),Z6973,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4198 u87 87)⟩,⟨⟨(R u77 Z742 77),(R Z5269 u87 87),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u68 Z1864 68),Z6034,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2956 57),Z7146,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4889 u78 78) u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R Z5445 u91 91),Z1103,Z1103⟩,⟨Z2183,(R Z6549 u94 94),Z2183,Z2183⟩,⟨Z3539,Z7516,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z346 4),(R Z5015 u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1343,(R Z5579 u126 126),Z1343,Z1343⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6829 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3827,(R Z7735 u94 94),Z3827,Z3827⟩⟩,⟨⟨(R u4 Z564 4),(R Z5169 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1712,(R (R Z5783 u120 120) u124 124),Z1712,Z1712⟩,⟨(R u53 Z2756 53),Z7007,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4326 u91 91) u103 103)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5299 u87 87) u114 114) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1959,Z6110,Z1959,Z1959⟩,⟨(R Z3074 u64 64),(R Z7217 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R (R Z4773 u78 78) u87 87) u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4921 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R (R Z5470 u91 91) u124 124),Z1137,Z1137⟩,⟨Z2225,Z6653,Z2225,Z2225⟩,⟨Z3591,(R Z7578 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z389 1),(R Z5047 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1431 96),(R (R Z5694 u114 114) u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2649,(R Z6891 u94 94),Z2649,Z2649⟩,⟨Z3868,Z7797,Z3868,Z3868⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z5202 u87 87) u114 114),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1782,(R (R Z5814 u124 124) u126 126),Z1782,Z1782⟩,⟨(R u127 (R u117 Z2843 117) 127),Z7073,(R u127 (R u117 Z2843 117) 127),(R u127 (R u117 Z2843 117) 127)⟩,(R Z4535 u103 103)⟩,⟨⟨Z917,(R (R Z5323 u91 91) u120 120),Z917,Z917⟩,⟨(R u47 Z1982 47),(R Z6218 u46 46),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z3321,Z7263,Z3321,Z3321⟩,(R (R Z4801 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z942,(R Z5336 u120 120),Z942,Z942⟩,⟨Z2030,Z6306,Z2030,Z2030⟩,⟨Z3352,(R Z7401 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z174 68),(R Z4929 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R (R Z5479 u91 91) u126 126),Z1153,Z1153⟩,⟨(R Z2240 u111 111),(R Z6674 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3606,(R Z7591 u94 94),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5054 u124 124) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u13 13),(R (R Z5703 u120 120) u126 126),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2667,Z6904,Z2667,Z2667⟩,⟨Z3877,Z7821,Z3877,Z3877⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z5208 u87 87) u91 91),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1793,(R (R Z5832 u120 120) u124 124),Z1793,Z1793⟩,⟨(R Z2883 u64 64),Z7080,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4542 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4847 u78 78) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z5378 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2112 121),Z6379,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,Z7439,Z3413,Z3413⟩⟩,⟨⟨Z249,(R Z4957 u91 91),Z249,Z249⟩,⟨(R u121 Z1268 121),Z5523,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6743,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3710,(R Z7647 u94 94),Z3710,Z3710⟩⟩,⟨⟨Z482,(R Z5086 u126 126),Z482,Z482⟩,⟨Z1553,(R (R Z5730 u103 103) u126 126),Z1553,Z1553⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z6941,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,(R Z4106 u120 120)⟩,⟨⟨(R u47 Z714 47),(R (R Z5247 u87 87) u103 103),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u4 Z1837 4),Z5974,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7126,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,(R Z4693 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4868 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5409 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2164,Z6471,Z2164,Z2164⟩,⟨Z3488,Z7468,Z3488,Z3488⟩⟩,⟨⟨Z307,Z4992,Z307,Z307⟩,⟨Z1317,(R Z5555 u120 120),Z1317,Z1317⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z6796 u94 94),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3784,(R Z7695 u94 94),Z3784,Z3784⟩⟩,⟨⟨(R Z543 u91 91),(R Z5135 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5759 u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2741 117),Z6986,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4238 u87 87) u120 120)⟩,⟨⟨(R u48 Z762 48),(R (R Z5275 u87 87) u126 126),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u117 Z1905 117),Z6058,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3002 57),(R Z7168 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4753 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4896 u78 78) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1121,(R (R Z5455 u91 91) u103 103),Z1121,Z1121⟩,⟨Z2188,Z6577,Z2188,Z2188⟩,⟨Z3564,(R Z7526 u94 94),Z3564,Z3564⟩⟩,⟨⟨(R u68 Z361 68),(R Z5025 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,(R Z5654 u103 103),Z1363,Z1363⟩,⟨Z2581,(R (R Z6844 u46 46) u94 94),Z2581,Z2581⟩,⟨Z3833,(R Z7748 u94 94),Z3833,Z3833⟩⟩,⟨⟨(R u68 Z581 68),(R Z5183 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1735,(R Z5793 u124 124),Z1735,Z1735⟩,⟨(R u53 Z2761 53),Z7025,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4382⟩,⟨⟨Z879,(R (R Z5305 u87 87) u126 126),Z879,Z879⟩,⟨Z1966,Z6142,Z1966,Z1966⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7232,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R (R Z4781 u78 78) u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4815 u78 78) u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5357 u114 114),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u48 Z2044 48),Z6322,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3359,Z7417,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4934 u87 87) u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1189,(R (R Z5486 u91 91) u126 126),Z1189,Z1189⟩,⟨Z2245,Z6716,Z2245,Z2245⟩,⟨Z3633,(R Z7601 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z428 65),(R Z5064 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u77 Z1485 77),(R (R Z5713 u103 103) u120 120),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2671,Z6908,Z2671,Z2671⟩,(R Z3978 u78 78)⟩,⟨⟨Z663,(R (R Z5217 u87 87) u91 91),Z663,Z663⟩,⟨(R Z1814 u103 103),(R (R Z5855 u114 114) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2928 57),Z7093,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4600 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z5386 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2121 121),Z6394,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3422,(R Z7445 u94 94),Z3422,Z3422⟩⟩,⟨⟨Z270,(R (R Z4962 u91 91) u120 120),Z270,Z270⟩,⟨(R u121 Z1280 121),(R Z5532 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u77 Z2328 77),(R Z6754 u94 94),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3732,Z7658,Z3732,Z3732⟩⟩,⟨⟨(R Z491 u78 78),(R Z5092 u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1570,(R (R (R Z5741 u103 103) u114 114) u126 126),Z1570,Z1570⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z6961 u94 94),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u47 Z724 47),(R (R Z5258 u87 87) u103 103),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u68 Z1853 68),Z5998,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2949 57),(R (R Z7133 u46 46) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4714 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4873 u78 78) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R (R Z5415 u124 124) u126 126),Z1076,Z1076⟩,⟨Z2175,(R Z6494 u94 94),Z2175,Z2175⟩,⟨Z3498,(R Z7479 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R Z5000 u126 126),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1330,(R Z5564 u126 126),Z1330,Z1330⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z6808 u94 94),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,⟨Z3792,Z7710,Z3792,Z3792⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5145 u103 103) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1659,(R Z5766 u126 126),Z1659,Z1659⟩,⟨(R u117 Z2747 117),(R Z6996 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4246 u87 87) u126 126)⟩,⟨⟨(R Z779 u32 32),(R (R Z5282 u87 87) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u57 Z3015 57),Z7193,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4905,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1126 u94 94),(R (R (R Z5460 u91 91) u103 103) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u47 Z2196 47),Z6610,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3577,Z7537,Z3577,Z3577⟩⟩,⟨⟨(R u68 Z371 68),(R Z5032 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1398,Z5667,Z1398,Z1398⟩,⟨Z2623,(R Z6870 u46 46),Z2623,Z2623⟩,⟨Z3854,(R (R Z7759 u46 46) u94 94),Z3854,Z3854⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5190 u124 124) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1743,(R (R Z5804 u114 114) u124 124),Z1743,Z1743⟩,⟨Z2806,Z7047,Z2806,Z2806⟩,(R Z4411 u124 124)⟩,⟨⟨Z895,(R Z5313 u91 91),Z895,Z895⟩,⟨Z1971,Z6162,Z1971,Z1971⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7248 u94 94),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,(R (R Z4788 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4824 u78 78) u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R Z5364 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6334 u46 46),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3376,Z7425,Z3376,Z3376⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4942,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R u96 Z1219 96),(R (R (R Z5497 u91 91) u114 114) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u48 Z2259 48),Z6725,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3641,Z7625,Z3641,Z3641⟩⟩,⟨⟨Z452,(R Z5073 u91 91),Z452,Z452⟩,⟨Z1507,(R Z5720 u103 103),Z1507,Z1507⟩,⟨Z2677,Z6915,Z2677,Z2677⟩,(R Z4016 u78 78)⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R Z5223 u87 87),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u4 Z1822 4),(R (R Z5864 u120 120) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2933 121),Z7101,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z5392,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2131,Z6425,Z2131,Z2131⟩,⟨Z3428,(R (R Z7449 u46 46) u94 94),Z3428,Z3428⟩⟩,⟨⟨(R Z280 u78 78),(R Z4968 u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1300,(R (R Z5538 u103 103) u120 120),Z1300,Z1300⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6781,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3756,Z7673,Z3756,Z3756⟩⟩,⟨⟨Z514,(R (R Z5098 u91 91) u120 120),Z514,Z514⟩,⟨(R u127 (R u96 Z1589 96) 127),(R (R (R Z5747 u103 103) u120 120) u124 124),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u53 Z2729 53),(R Z6967 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4190 u87 87)⟩,⟨⟨(R u77 Z734 77),(R (R (R Z5264 u87 87) u103 103) u120 120),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u68 Z1860 68),(R Z6014 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2953 57),Z7140,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4740 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4879 u78 78) u120 120),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1093,(R (R Z5429 u91 91) u126 126),Z1093,Z1093⟩,⟨Z2179,Z6526,Z2179,Z2179⟩,⟨Z3531,Z7506,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z5009 u103 103) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,(R (R Z5575 u114 114) u126 126),Z1338,Z1338⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6821,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3806,Z7725,Z3806,Z3806⟩⟩,⟨⟨(R u4 Z560 4),(R Z5161 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1698 65),(R (R Z5777 u114 114) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2753,Z7003,Z2753,Z2753⟩,(R Z4298 u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R Z5289 u87 87) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1950 u46 46),(R Z6086 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3068,(R Z7198 u46 46),Z3068,Z3068⟩,(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4917 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1132,(R (R Z5467 u91 91) u114 114),Z1132,Z1132⟩,⟨Z2219,Z6634,Z2219,Z2219⟩,⟨Z3585,(R Z7568 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5043 u114 114) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1418,(R Z5677 u124 124),Z1418,Z1418⟩,⟨Z2645,Z6886,Z2645,Z2645⟩,⟨Z3861,Z7785,Z3861,Z3861⟩⟩,⟨⟨(R u77 Z638 77),(R Z5198 u87 87),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R Z1762 u114 114),(R Z5809 u126 126),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2818 53),Z7070,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4520 u103 103)⟩,⟨⟨(R Z914 u114 114),(R Z5318 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1975,Z6206,Z1975,Z1975⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7255 u94 94),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩,(R (R Z4796 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4843 u78 78) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R Z5370 u103 103) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2083,Z6358,Z2083,Z2083⟩,⟨Z3385,(R Z7430 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z228,(R Z4950 u126 126),Z228,Z228⟩,⟨(R u57 Z1239 57),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2272,(R Z6738 u94 94),Z2272,Z2272⟩,⟨Z3649,(R Z7643 u94 94),Z3649,Z3649⟩⟩,⟨⟨Z462,Z5079,Z462,Z462⟩,⟨Z1517,(R (R Z5726 u103 103) u114 114),Z1517,Z1517⟩,⟨Z2683,(R Z6936 u94 94),Z2683,Z2683⟩,(R (R Z4036 u78 78) u120 120)⟩,⟨⟨Z710,(R Z5230 u87 87),Z710,Z710⟩,⟨(R u4 Z1831 4),Z5954,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2938 121),Z7112,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4863 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5404 u114 114) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2157 u46 46),(R Z6454 u94 94),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3458,(R Z7457 u46 46),Z3458,Z3458⟩⟩,⟨⟨Z302,(R Z4975 u120 120),Z302,Z302⟩,⟨Z1308,(R Z5545 u114 114),Z1308,Z1308⟩,⟨(R u48 (R u47 Z2403 47) 48),Z6787,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3775,(R Z7688 u94 94),Z3775,Z3775⟩⟩,⟨⟨Z523,(R Z5111 u120 120),Z523,Z523⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5755 u114 114),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u53 Z2736 53),Z6976,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4210 u87 87) u103 103)⟩,⟨⟨(R u77 Z743 77),(R (R Z5271 u87 87) u114 114),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R u121 Z2982 121),Z7152,(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4747 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4890 u78 78) u114 114) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1105,(R (R Z5448 u91 91) u114 114),Z1105,Z1105⟩,⟨Z2184,(R Z6550 u94 94),Z2184,Z2184⟩,⟨Z3540,(R Z7518 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z347 4),(R Z5017 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1346,(R (R Z5581 u120 120) u124 124),Z1346,Z1346⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6833,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3828,(R Z7736 u94 94),Z3828,Z3828⟩⟩,⟨⟨(R u4 Z566 4),(R Z5178 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1723,(R (R Z5784 u120 120) u126 126),Z1723,Z1723⟩,⟨(R u53 Z2757 53),Z7009,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5300 u87 87) u114 114) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1961,Z6114,Z1961,Z1961⟩,⟨(R Z3075 u64 64),Z7220,(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4775 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4922 u87 87) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1141,(R (R Z5471 u91 91) u126 126),Z1141,Z1141⟩,⟨(R Z2236 u111 111),Z6654,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3593,Z7582,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z395 1),(R Z5048 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1432 96),(R (R Z5695 u114 114) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2660,Z6892,Z2660,Z2660⟩,⟨Z3873,Z7801,Z3873,Z3873⟩⟩,⟨⟨(R u77 Z644 77),(R Z5203 u87 87),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1787,(R Z5823 u114 114),Z1787,Z1787⟩,⟨Z2875,Z7074,Z2875,Z2875⟩,(R Z4536 u103 103)⟩,⟨⟨Z926,(R (R Z5324 u91 91) u124 124),Z926,Z926⟩,⟨Z1984,Z6226,Z1984,Z1984⟩,⟨Z3331,Z7281,Z3331,Z3331⟩,(R (R (R Z4802 u78 78) u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5337 u124 124),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u48 Z2032 48),(R Z6310 u94 94),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3353,Z7409,Z3353,Z3353⟩⟩,⟨⟨Z175,(R (R Z4931 u87 87) u114 114),Z175,Z175⟩,⟨Z1155,(R Z5483 u91 91),Z1155,Z1155⟩,⟨(R Z2241 u111 111),Z6682,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3613,(R Z7592 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z422 65),(R Z5057 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u13 13),(R Z5708 u103 103),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2668,Z6905,Z2668,Z2668⟩,⟨Z3878,(R Z7833 u46 46),Z3878,Z3878⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R (R Z5211 u87 87) u91 91) u103 103),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1799,(R (R Z5833 u120 120) u126 126),Z1799,Z1799⟩,⟨(R u57 Z2918 57),Z7083,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4544 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4849 u78 78) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z5379 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2115 121),Z6381,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,(R Z7440 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z250,(R Z4958 u91 91),Z250,Z250⟩,⟨(R u121 Z1270 121),(R Z5528 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6744 u46 46),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3713,(R (R Z7648 u46 46) u94 94),Z3713,Z3713⟩⟩,⟨⟨(R Z487 u78 78),(R Z5088 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1564,(R (R Z5738 u103 103) u114 114),Z1564,Z1564⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6942 u46 46),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,(R Z4114 u126 126)⟩,⟨⟨(R u47 Z715 47),(R Z5248 u87 87),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u4 Z1838 4),Z5978,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2946,(R Z7128 u94 94),Z2946,Z2946⟩,(R Z4694 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4870 u78 78) u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5410 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2166,Z6474,Z2166,Z2166⟩,⟨Z3489,Z7474,Z3489,Z3489⟩⟩,⟨⟨(R Z329 u103 103),Z4993,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1322,(R Z5556 u124 124),Z1322,Z1322⟩,⟨(R u47 Z2412 47),Z6798,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3786,Z7699,Z3786,Z3786⟩⟩,⟨⟨(R Z544 u91 91),(R Z5136 u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5763,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2742 117),Z6990,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4241 u87 87) u124 124)⟩,⟨⟨(R u48 Z767 48),(R Z5277 u87 87),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u117 Z1907 117),(R Z6062 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z3003 57),Z7190,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1123 u94 94),(R (R Z5456 u91 91) u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z6594,Z2189,Z2189⟩,⟨Z3566,(R (R Z7527 u46 46) u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z365 68),(R Z5026 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1366,(R (R Z5657 u103 103) u114 114),Z1366,Z1366⟩,⟨Z2582,(R Z6846 u94 94),Z2582,Z2582⟩,⟨Z3835,(R Z7754 u94 94),Z3835,Z3835⟩⟩,⟨⟨(R u68 Z583 68),(R Z5184 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1736,(R Z5794 u126 126),Z1736,Z1736⟩,⟨(R u53 Z2762 53),Z7038,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4398 u114 114)⟩,⟨⟨Z882,(R (R (R Z5307 u87 87) u120 120) u124 124),Z882,Z882⟩,⟨Z1968,Z6145,Z1968,Z1968⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7238 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R (R Z4782 u78 78) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4818 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5359 u120 120),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u48 Z2050 48),Z6325,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3372,Z7421,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4935 u87 87) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),(R (R Z5494 u91 91) u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2248 48),Z6718,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3635,Z7618,Z3635,Z3635⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5069 u87 87) u120 120),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5714 u103 103) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2672,Z6911,Z2672,Z2672⟩,(R (R Z3984 u78 78) u87 87)⟩,⟨⟨Z664,(R (R (R Z5218 u87 87) u91 91) u120 120),Z664,Z664⟩,⟨Z1815,(R (R (R Z5858 u114 114) u120 120) u126 126),Z1815,Z1815⟩,⟨(R u57 Z2929 57),Z7095,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4854 u78 78) u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z5387 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2123 121),Z6402,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3424,(R Z7446 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4963 u91 91) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1282 u91 91),(R Z5533 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u77 Z2330 77),Z6758,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3733,Z7661,Z3733,Z3733⟩⟩,⟨⟨(R Z492 u78 78),(R Z5093 u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5743 u103 103) u120 120),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u53 Z2722 53),Z6964,(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4174 u120 120)⟩,⟨⟨(R u47 Z725 47),(R (R Z5259 u87 87) u103 103),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u68 Z1854 68),Z6002,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2950 57),(R Z7135 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4722 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4874 u78 78) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z5419 u91 91),Z1087,Z1087⟩,⟨Z2176,Z6502,Z2176,Z2176⟩,⟨Z3501,(R Z7484 u46 46),Z3501,Z3501⟩⟩,⟨⟨Z334,(R Z5003 u103 103),Z334,Z334⟩,⟨(R Z1335 u94 94),(R Z5572 u114 114),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u48 Z2472 48),Z6809,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3799,Z7718,Z3799,Z3799⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5146 u103 103) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u1 Z1663 1),(R Z5774 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),(R (R Z6997 u46 46) u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4254 u91 91)⟩,⟨⟨(R u96 Z790 96),(R (R Z5283 u87 87) u126 126),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1937,Z6077,Z1937,Z1937⟩,⟨(R u127 (R u121 Z3036 121) 127),Z7194,(R u127 (R u121 Z3036 121) 127),(R u127 (R u121 Z3036 121) 127)⟩,(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4906 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z5461 u91 91) u103 103) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,(R Z6614 u46 46),Z2198,Z2198⟩,⟨Z3579,Z7555,Z3579,Z3579⟩⟩,⟨⟨(R u68 Z372 68),(R Z5033 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1403,(R Z5670 u126 126),Z1403,Z1403⟩,⟨Z2634,Z6872,Z2634,Z2634⟩,⟨Z3858,(R (R Z7764 u46 46) u94 94),Z3858,Z3858⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5193 u87 87) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1749,(R (R Z5805 u114 114) u126 126),Z1749,Z1749⟩,⟨(R u53 Z2807 53),Z7051,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4414 u126 126)⟩,⟨⟨Z901,(R Z5315 u91 91),Z901,Z901⟩,⟨Z1972,Z6174,Z1972,Z1972⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7251 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,(R (R Z4793 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4838 u78 78) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R Z5367 u103 103) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6342,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3378,Z7426,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z213 65),Z4947,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1222 96),(R (R Z5499 u91 91) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2261 48),Z6733,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3642,(R Z7633 u94 94),Z3642,Z3642⟩⟩,⟨⟨Z453,Z5074,Z453,Z453⟩,⟨Z1508,(R (R Z5721 u103 103) u120 120),Z1508,Z1508⟩,⟨Z2678,Z6933,Z2678,Z2678⟩,(R (R Z4028 u78 78) u114 114)⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z5224 u87 87) u103 103),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R u4 Z1825 4),(R (R Z5866 u124 124) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2934 121),Z7107,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4859 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5393 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨Z3430,(R Z7451 u94 94),Z3430,Z3430⟩⟩,⟨⟨Z289,Z4970,Z289,Z289⟩,⟨Z1302,(R (R Z5539 u103 103) u124 124),Z1302,Z1302⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z6783 u94 94),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3759,(R Z7674 u46 46),Z3759,Z3759⟩⟩,⟨⟨Z515,(R (R Z5100 u91 91) u126 126),Z515,Z515⟩,⟨(R u127 Z1595 127),(R (R (R Z5748 u103 103) u120 120) u126 126),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u53 Z2731 53),Z6969,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R Z4193 u87 87) u91 91)⟩,⟨⟨Z736,(R (R (R Z5265 u87 87) u103 103) u124 124),Z736,Z736⟩,⟨(R u68 Z1862 68),Z6022,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2954 57),(R Z7141 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4880 u78 78) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1098,(R (R Z5443 u91 91) u103 103),Z1098,Z1098⟩,⟨Z2180,(R Z6538 u94 94),Z2180,Z2180⟩,⟨Z3534,Z7507,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5010 u103 103) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1339 u94 94),(R Z5577 u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6823,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3823,(R Z7728 u46 46),Z3823,Z3823⟩⟩,⟨⟨(R u4 Z561 4),(R Z5162 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1700 65),(R Z5779 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2754 53),Z7004,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4302 u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z5290 u87 87) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z6094,Z1954,Z1954⟩,⟨Z3072,Z7200,Z3072,Z3072⟩,(R (R Z4766 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4918 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R Z5468 u91 91),Z1134,Z1134⟩,⟨Z2223,(R Z6638 u46 46),Z2223,Z2223⟩,⟨Z3586,(R Z7574 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z384,(R (R Z5044 u114 114) u124 124),Z384,Z384⟩,⟨(R Z1419 u32 32),(R Z5678 u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2647,Z6888,Z2647,Z2647⟩,⟨Z3862,Z7789,Z3862,Z3862⟩⟩,⟨⟨(R u77 Z639 77),(R Z5199 u87 87),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1763 u114 114),(R (R Z5811 u120 120) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2819 53),Z7071,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4530 u103 103) u114 114)⟩,⟨⟨(R Z915 u114 114),(R (R Z5321 u91 91) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1976,Z6214,Z1976,Z1976⟩,⟨(R u128 (R u127 Z3246 127) 128),Z7259,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩,(R (R Z4797 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4844 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z5371 u103 103) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2086 57),(R Z6362 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,Z7432,Z3386,Z3386⟩⟩,⟨⟨Z242,(R Z4952 u91 91),Z242,Z242⟩,⟨(R u57 Z1242 57),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6739,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3651,(R Z7644 u94 94),Z3651,Z3651⟩⟩,⟨⟨Z464,Z5080,Z464,Z464⟩,⟨Z1518,(R Z5727 u103 103),Z1518,Z1518⟩,⟨Z2684,Z6937,Z2684,Z2684⟩,(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z711,(R (R Z5231 u87 87) u120 120),Z711,Z711⟩,⟨(R u4 Z1833 4),Z5958,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2942 121),Z7122,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4678 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4864 u78 78) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5405 u114 114) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2159 u46 46),Z6462,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3470,Z7459,Z3470,Z3470⟩⟩,⟨⟨Z303,(R Z4976 u124 124),Z303,Z303⟩,⟨Z1310,(R Z5547 u120 120),Z1310,Z1310⟩,⟨(R u48 (R u47 Z2405 47) 48),Z6788,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3776,(R Z7691 u94 94),Z3776,Z3776⟩⟩,⟨⟨Z526,(R Z5112 u124 124),Z526,Z526⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5756,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u117 Z2737 117),(R Z6978 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R (R Z4230 u87 87) u114 114)⟩,⟨⟨(R u77 Z745 77),(R Z5272 u87 87),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u53 Z1874 53),Z6046,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R (R Z2998 u114 114) u124 124) u126 126),Z7158,(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R Z2998 u114 114) u124 124) u126 126)⟩,(R (R Z4748 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4891 u78 78) u114 114) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,(R (R Z5450 u91 91) u120 120),Z1108,Z1108⟩,⟨Z2185,(R (R Z6554 u46 46) u94 94),Z2185,Z2185⟩,⟨Z3546,Z7520,Z3546,Z3546⟩⟩,⟨⟨(R u4 Z351 4),(R Z5018 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1347,(R (R Z5582 u120 120) u126 126),Z1347,Z1347⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6839 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3829,(R (R Z7737 u46 46) u94 94),Z3829,Z3829⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5179 u114 114) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1726,(R (R Z5786 u124 124) u126 126),Z1726,Z1726⟩,⟨(R u53 Z2758 53),Z7010,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5301 u87 87) u114 114) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z6126,Z1963,Z1963⟩,⟨Z3076,Z7221,Z3076,Z3076⟩,(R (R Z4776 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4923 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1143,(R Z5476 u91 91),Z1143,Z1143⟩,⟨(R Z2237 u111 111),(R Z6658 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3594,(R Z7584 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z396 1),(R Z5049 u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5698 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2661,Z6895,Z2661,Z2661⟩,⟨Z3874,Z7803,Z3874,Z3874⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z5204 u87 87) u120 120),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1788,(R (R Z5824 u114 114) u120 120),Z1788,Z1788⟩,⟨Z2878,Z7076,Z2878,Z2878⟩,(R (R Z4538 u103 103) u120 120)⟩,⟨⟨Z935,(R (R Z5325 u91 91) u126 126),Z935,Z935⟩,⟨(R u47 Z1986 47),Z6294,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z3337,(R Z7288 u46 46),Z3337,Z3337⟩,(R (R Z4804 u78 78) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24191 ok24191)
