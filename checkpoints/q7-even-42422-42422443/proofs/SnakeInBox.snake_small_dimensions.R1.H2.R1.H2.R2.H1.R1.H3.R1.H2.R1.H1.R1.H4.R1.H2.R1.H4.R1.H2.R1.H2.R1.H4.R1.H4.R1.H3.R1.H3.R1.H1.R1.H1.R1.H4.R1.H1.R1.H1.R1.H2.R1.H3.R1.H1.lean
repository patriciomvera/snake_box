import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s38518 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 87970863104020) (lf 90117)) (node (lf 10847144904496058220550) (lf 918829986595848220) (lf 882809986878046270) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 9371972905825460846638) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 103364160151574) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1646745) (lf 3424633) (lf 855787293360242710) (lf 1646745)) (node (lf 130304812916909) (lf 123153356161052) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232104534031) (lf 13825114190) (lf 52232104534031) (lf 52232104534031)) (node (lf 17248919729) (lf 104466221916222) (lf 17248919729) (lf 17248919729))) (node (node (lf 7674638256168252850316) (lf 11678031918) (lf 882809991307231294) (lf 7674638256168252850316)) (node (lf 11363716797751741530148) (lf 9298077834343338311710) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151174) (lf 9371972912422530613306) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466033208) (lf 6789077436038792790028) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 156136825397268) (lf 1026932871938015239) (lf 140750106263600) (lf 156136825397268)) (node (lf 34638576082975) (lf 94566053740588) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825498701855) (lf 1144052852273938516) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 846758103335731214) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3424597) (lf 7969822183543728963604) (lf 1138823)) (node (lf 3825541157) (lf 13825064988) (lf 1153035866970128452) (lf 3825541157)) (node (lf 15638143177) (lf 7600896326860307644468) (lf 15638143177) (lf 15638143177)) (node (lf 128108608659625) (lf 124807724400708) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 15944059559947) (lf 3441023) (lf 8117540252421261557782) (lf 15944059559947)) (node (lf 26941189316623) (lf 7527046288075924013086) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523155985) (lf 125358687682646) (lf 44535523155985) (lf 44535523155985)) (node (lf 974931) (lf 104460249186366) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 98964972666932) (lf 140750777221190) (lf 46732801187861)) (node (lf 134702322458773) (lf 1144001175227105310) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 8486466156383682871372) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224653501) (lf 140748226920460) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521357582479) (lf 8926462036) (lf 990895284463304760) (lf 88521357582479)) (node (lf 21475344432) (lf 7527082325669036064814) (lf 21475344432) (lf 21475344432)) (node (lf 1585320401457315920) (lf 9372081019704308629600) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 972865489972428814) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3342687) (lf 7969876226739257507860) (lf 1220741)) (node (lf 3154485291) (lf 1144016568389681180) (lf 972891875030270032) (lf 3154485291)) (node (lf 42336231399437) (lf 1135006070466052148) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 1022431475628900388) (lf 1941675) (lf 1941675))) (node (node (lf 81604190059559036492267526) (lf 8053293061) (lf 936839992696242214) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 98966650126366) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101206729) (lf 139653412798566) (lf 15101206729) (lf 15101206729)) (node (lf 1108019663920054450) (lf 124808529166416) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 711652314142883974) (lf 1089620) (lf 846777896021721124) (lf 711652314142883974)) (node (lf 101716906541208) (lf 8412499018511429255212) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866687688) (lf 9372081008709192351820) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304358953151) (lf 1153022669072302092) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2885984291) (lf 123154228772960) (lf 1153035866164822072) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 7527109347266800336942) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153045214162190496) (lf 1022438071088152588) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391789) (lf 1153022669206519822) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598033) (lf 3457383) (lf 972865490509299734) (lf 598033)) (node (lf 1417261) (lf 1135020364117164060) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 117660227125306) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 1022424879364341808) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 86869471903749) (lf 855785095008075832) (lf 1140973581)) (node (lf 11879702673) (lf 10604183582) (lf 11879702673) (lf 11879702673)) (node (lf 48933972254741) (lf 9298086856935755857978) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 6493893502061884063756) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 16912539772) (lf 103365233852454) (lf 10805780629)) (node (lf 103916399665325) (lf 837764094328520748) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555702301) (lf 9371981930616901648462) (lf 53332555702301) (lf 53332555702301)) (node (lf 3514795) (lf 882782499087351820) (lf 3514795) (lf 3514795))) (node (node (lf 125905424130211) (lf 927828389891653660) (lf 107764756758596) (lf 125905424130211)) (node (lf 118211393167559) (lf 8412643134799017001006) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598678076771388835266596) (lf 124805308383252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 1153040261392826382) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 846766899831537684) (lf 548871)) (node (lf 127005338427555) (lf 1026916379263352860) (lf 936853182406590526) (lf 127005338427555)) (node (lf 5973352521) (lf 102266661453876) (lf 5973352521) (lf 5973352521)) (node (lf 1108013067185963174) (lf 1022435872735952918) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1006739467) (lf 3187075) (lf 990895282181603350) (lf 1006739467)) (node (lf 130303739076749) (lf 125352379449372) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 126457662455886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638077617) (lf 108864268427334) (lf 15638077617) (lf 15638077617))) (node (node (lf 5570224147) (lf 1026916379263352837) (lf 104464342827070) (lf 5570224147)) (node (lf 101716973740197) (lf 8265069173412979130398) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 7896134317226884448332) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 7969669056758351577100) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 113258758045774) (lf 1153030368069730352) (lf 1302559)) (node (lf 105015911243935) (lf 9298122878036193493036) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825364353055) (lf 8486529212276024311894) (lf 69825364353055) (lf 69825364353055)) (node (lf 3277077) (lf 720658413281001486) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3359063) (lf 855787293226024980) (lf 1204363)) (node (lf 7046897705) (lf 15301640220) (lf 1153040265016705092) (lf 7046897705)) (node (lf 5167996939) (lf 9371783757939645825076) (lf 5167996939) (lf 5167996939)) (node (lf 1049465172316979368) (lf 124809335013468) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 80999653353768227677749252) (lf 8926167047) (lf 1044917583902130198) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 8412490003615593103390) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 139652339056726) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 1022431477776384068) (lf 679987) (lf 679987))) (node (node (lf 99516071190675) (lf 98964099989509) (lf 1044949473497514064) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 9298122870339612098590) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 8412724216084984234060) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104127525053) (lf 846773496364531724) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12819095703) (lf 138547525812308) (lf 7674701319752812838968) (lf 12819095703)) (node (lf 13624713411) (lf 9371756733043346669614) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 9372081023002843512934) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178789) (lf 1153011674090078222) (lf 3178789) (lf 3178789)))) (node (node (node (lf 122887) (lf 3473761) (lf 8117540251321749930004) (lf 122887)) (node (lf 3959775243) (lf 1008918473160097820) (lf 140751447769168) (lf 3959775243)) (node (lf 59928820162573) (lf 9298122882434240004148) (lf 59928820162573) (lf 59928820162573)) (node (lf 129757540335786) (lf 140752723410980) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 96217938927759) (lf 774706006386376734) (lf 1044926383753330726) (lf 96217938927759)) (node (lf 855780697969082510) (lf 7896017198347805163550) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5839167571) (lf 7600977394952135344186) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 118753900347480) (lf 8121131093) (lf 8121131093))) (node (node (lf 963857191810515078) (lf 14362402902) (lf 1153022670682914852) (lf 963857191810515078)) (node (lf 11585104751532957909034) (lf 810742496564248620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008925627905540248) (lf 1144027563506171982) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114775742) (lf 972880883000999948) (lf 17114775742) (lf 17114775742))) (node (node (lf 11476983971) (lf 125353252028516) (lf 990893079400251448) (lf 11476983971)) (node (lf 918844288368394372) (lf 8412553062806469427246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 124805308334094) (lf 811075) (lf 811075)) (node (lf 3408175) (lf 990895281644732430) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187975) (lf 3457387) (lf 140748227002390) (lf 1187975)) (node (lf 11068532859376786292748) (lf 126450682986524) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793800333) (lf 12483231802) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484269) (lf 1044959919931719728) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957261) (lf 837764097616855084) (lf 990893083829436472) (lf 5435957261)) (node (lf 1466419) (lf 7600896314765679738910) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 1144016568389894202) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 7674485122781442850828) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 17046757502) (lf 1153025969352065062) (lf 14563942553)) (node (lf 103916332548268) (lf 837764096744439852) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725718556701) (lf 1035945568885194836) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 936825694615896076) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 86869471903772) (lf 108864268386374) (lf 99517413531813)) (node (lf 127007486173379) (lf 963865983540953134) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474179749) (lf 103364025933844) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 1153049057485979662) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 7010555462912068419604) (lf 286739)) (node (lf 1035923583082487942) (lf 927840484519739420) (lf 1153040264614051902) (lf 1035923583082487942)) (node (lf 14027399367) (lf 117659824472116) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498697) (lf 124805576917028) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476770955) (lf 3416479) (lf 855766398881218582) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 1144040757645852700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 14362001492) (lf 113813078204559) (lf 113813078204559)) (node (lf 129757943038128) (lf 120958896332892) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 14161191059) (lf 95665565057029) (lf 972885282389688388) (lf 14161191059)) (node (lf 103916265447589) (lf 9298086841542593069086) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 9298086866831360507980) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 792721504743063564) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 52231030431759) (lf 113257751363591) (lf 990888681353740336) (lf 52231030431759)) (node (lf 105015844126878) (lf 9371954890327439704108) (lf 105015844126878) (lf 105015844126878)) (node (lf 1843297) (lf 9298194958719975735382) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 675618015739559950) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3490135) (lf 990895282047385620) (lf 1597587)) (node (lf 15637749927) (lf 17046683676) (lf 1153049061109858372) (lf 15637749927)) (node (lf 13758980235) (lf 9371864822732938641460) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 1022408385884373028) (lf 909411) (lf 909411))) (node (node (lf 112711552868493) (lf 98959536390151) (lf 828752502127525924) (lf 112711552868493)) (node (lf 97318524510375) (lf 95668115193886) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448525) (lf 138553498501216) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 1044959921273897028) (lf 2007251) (lf 2007251))) (node (node (lf 98966046916740) (lf 1144013270325116980) (lf 140751985180760) (lf 98966046916740)) (node (lf 8120639541) (lf 9371954882630858309662) (lf 8120639541) (lf 8120639541)) (node (lf 66526426865737) (lf 9371954907919625748556) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153060608667254972) (lf 1153018271025725452) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 123705863954577) (lf 1035945571099918422) (lf 1153025970560024632) (lf 123705863954577)) (node (lf 14161633475) (lf 11677630510) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441489) (lf 124805308317708) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309861) (lf 1153012773601722382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1171591) (lf 3375461) (lf 738678309885607958) (lf 1171591)) (node (lf 12550774955) (lf 1135019264605519900) (lf 140751984640088) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 9298167918430513791028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 1044959919260631078) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198697611) (lf 10604290078) (lf 855780696961564720) (lf 113811198697611)) (node (lf 3288719405) (lf 102265185058846) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 8412634134196832010298) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 140752723837016) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893719) (lf 15301910628) (lf 140748494979108) (lf 5972893719)) (node (lf 11585104751532957909034) (lf 11543412780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810635) (lf 963883578008715342) (lf 1810635) (lf 1810635)) (node (lf 17249050849) (lf 7231979437793722482700) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351717) (lf 126451891093511) (lf 882809993186279486) (lf 1351717)) (node (lf 1026932878649892996) (lf 918829987132964910) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 1022425976594284558) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 855762000834707470) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187973) (lf 3359091) (lf 792716004097916950) (lf 1187973)) (node (lf 97318390292621) (lf 1008923970718318620) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 13690896460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 1022421581366280248) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 1008900883457245228) (lf 104466222415934) (lf 11879456911)) (node (lf 12148170915) (lf 9297996769550045495326) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721043) (lf 9298122885732774887482) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783959) (lf 6493920523659648335884) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302675) (lf 963872583899070522) (lf 846777896827027504) (lf 1302675)) (node (lf 138551150149804) (lf 9298077842039919706156) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980353229) (lf 1026943867054456916) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 1153040261258608652) (lf 3326217) (lf 3326217))) (node (node (lf 6641602578041397330052) (lf 11543085084) (lf 990910677894529112) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 1144009971320127534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 1022425976996937748) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 792721505279934484) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 846777894947979284) (lf 1138821)) (node (lf 3288670247) (lf 1135006070465789980) (lf 1153049060707205182) (lf 3288670247)) (node (lf 14564270277) (lf 12080578612) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 124806919094328) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 3539325) (lf 8117459187627968741398) (lf 13624270987)) (node (lf 1433647) (lf 6420241643651337650206) (lf 1433647) (lf 1433647)) (node (lf 114363102445710) (lf 983124) (lf 114363102445710) (lf 114363102445710)) (node (lf 958563) (lf 127558584074344) (lf 958563) (lf 958563))) (node (node (lf 1466515) (lf 12080685108) (lf 936857584882286662) (lf 1466515)) (node (lf 134702591025317) (lf 1026907583170641950) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1026932871938080844) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585663037532) (lf 882793497290637324) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10551960982613777367054) (lf 117656804573268) (lf 855787295641944120) (lf 10551960982613777367054)) (node (lf 139650795946142) (lf 1135001672419835948) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332555800657) (lf 8486529217773582450784) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326231) (lf 103364831592462) (lf 3326231) (lf 3326231)))) (node (node (node (lf 172037) (lf 3277145) (lf 7969849205141493235732) (lf 172037)) (node (lf 12416589993) (lf 963872580610506780) (lf 972886377472131142) (lf 12416589993)) (node (lf 1663171) (lf 9371873829932193398836) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 124807187562532) (lf 614443) (lf 614443))) (node (node (lf 918828891447050372) (lf 8926167068) (lf 140748495519780) (lf 918828891447050372)) (node (lf 97318524477583) (lf 7895990176750040891422) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 138553766936676) (lf 14027448465) (lf 14027448465)) (node (lf 2023603) (lf 124807858077766) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 13691314252) (lf 17181179998) (lf 84023517438318590189256710)) (node (lf 11511308765289616048152) (lf 1134993975838441502) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297584074776) (lf 9298194953222417596492) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14093884496544902529086) (lf 7674674273965792755724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123156108132496) (lf 1135024762902249558) (lf 882806688343162936) (lf 123156108132496)) (node (lf 55531042086981) (lf 126455514972206) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214430691536) (lf 1022424876948422668) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309863) (lf 7010591488410552565774) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204807) (lf 3506533) (lf 103364831658006) (lf 204807)) (node (lf 11745452171) (lf 1008919572671741980) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 9372080995515052818484) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941733) (lf 1022418282294476848) (lf 1941733) (lf 1941733))) (node (node (lf 7600842263877932630150) (lf 963857187447488517) (lf 96767761432624) (lf 7600842263877932630150)) (node (lf 3288702993) (lf 117658348077086) (lf 3288702993) (lf 3288702993)) (node (lf 48933972369429) (lf 927843783457488954) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549861) (lf 127558583386206) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 1089656) (lf 1153022670817132582) (lf 10268893333)) (node (lf 12685107371) (lf 126455380754476) (lf 12685107371) (lf 12685107371)) (node (lf 53332555767885) (lf 9371954909019137376334) (lf 53332555767885) (lf 53332555767885)) (node (lf 3227907) (lf 855760901323079692) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 139646903238776) (lf 104466221875262) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9298077843139431333934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 140747018625038) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277113) (lf 1153030365788028942) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253521) (lf 3539315) (lf 7969822184643240591382) (lf 1253521)) (node (lf 103915728511141) (lf 1135024762163740700) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 126457528238156) (lf 1695823) (lf 1695823)) (node (lf 17248919785) (lf 1022435875017654328) (lf 17248919785) (lf 17248919785))) (node (node (lf 14026940557) (lf 94566053412869) (lf 120958896832604) (lf 14026940557)) (node (lf 837768498751226002) (lf 8265060166213724373022) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 1008908579166224442) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 7231790286609372577804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1532051) (lf 102263507845178) (lf 936852088397889584) (lf 1532051)) (node (lf 8523341883) (lf 927836089292013612) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701911) (lf 126451891093588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 1153049057351761932) (lf 3293453) (lf 3293453))) (node (node (lf 8412526040113757855876) (lf 1008900880973791260) (lf 140752253845596) (lf 8412526040113757855876)) (node (lf 1646665) (lf 9371909855430677545006) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 140752723279892) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260741) (lf 882793497827508244) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 140748226986004) (lf 155653)) (node (lf 96218610196643) (lf 927837185984806940) (lf 1153029269497610302) (lf 96218610196643)) (node (lf 5436416069) (lf 9298194936729743179822) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 1022424877619511318) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646761) (lf 3449251) (lf 891816090379272214) (lf 1646761)) (node (lf 130304007577741) (lf 1135030259721961500) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 117661569302606) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906513073) (lf 124807321976894) (lf 15906513073) (lf 15906513073))) (node (node (lf 1204243) (lf 11678048302) (lf 936853186835775550) (lf 1204243)) (node (lf 11363716797751741530132) (lf 9371864810638310735902) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 103367511432038939215151126) (lf 9298194943326812946490) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543862660726840) (lf 846759202713157644) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 156136825397260) (lf 112158239719429) (lf 8117423173124600873008) (lf 156136825397260)) (node (lf 69823216705583) (lf 1144008871808499756) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418639) (lf 8412724221582542372950) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 7010429358823966933006) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3473749) (lf 8117396136133673811988) (lf 1204359)) (node (lf 7046766629) (lf 688156) (lf 8117540277710028996676) (lf 7046766629)) (node (lf 1663051) (lf 837768492375031860) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 124807858618438) (lf 15638257833) (lf 15638257833))) (node (node (lf 42333143932939) (lf 3473791) (lf 8560262110191096102934) (lf 42333143932939)) (node (lf 61026184060967) (lf 7600833264370896437278) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 126458199326806) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 1044959920871243838) (lf 974899) (lf 974899))) (node (node (lf 83417800140907063963435012) (lf 98961684070407) (lf 972891879459455056) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 8265105202209998159902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882133) (lf 963882478497087564) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224522429) (lf 6789140486433576091660) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 105014166282391) (lf 8053751815) (lf 103366441812024) (lf 105014166282391)) (node (lf 1597507) (lf 810743596075876398) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098192) (lf 9371981942711529554020) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359007) (lf 990879888481943566) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1351813) (lf 3375457) (lf 8117450179329202356244) (lf 1351813)) (node (lf 3959791659) (lf 927853678659469340) (lf 8560262142076933308496) (lf 3959791659)) (node (lf 51132727140421) (lf 1144013269855010868) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 1022435873675477028) (lf 1859787) (lf 1859787))) (node (node (lf 81605370651179753903570950) (lf 8926461980) (lf 972868789715271718) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 6862999530218191224862) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206673) (lf 16912449656) (lf 15101206673) (lf 15101206673)) (node (lf 2007157) (lf 1044959922079203408) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 1106004) (lf 7231952429390097743908) (lf 7895918115861830975622)) (node (lf 12416516248) (lf 9297942734051098345516) (lf 12416516248) (lf 12416516248)) (node (lf 1008925627905540248) (lf 963883575726997582) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17181958390) (lf 855787292689154060) (lf 17181958390) (lf 17181958390))) (node (node (lf 11208532131) (lf 123153356161031) (lf 8117540271112959230008) (lf 11208532131)) (node (lf 112713432342723) (lf 7600896323561772761134) (lf 112713432342723) (lf 112713432342723)) (node (lf 9445746396616225063072) (lf 124803965763596) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3440941) (lf 855787292823371790) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598041) (lf 3309929) (lf 990879889018814486) (lf 598041)) (node (lf 24741897609229) (lf 1144027563506122780) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 123157785346106) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1022425978875985968) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 86870479274014) (lf 882806692772347960) (lf 3288473615)) (node (lf 11879686313) (lf 138549069316126) (lf 11879686313) (lf 11879686313)) (node (lf 51132995510293) (lf 963872580610719802) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523817079) (lf 6789041407241773760524) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 17046683653) (lf 1044938478783889446) (lf 12416393365)) (node (lf 139100906021045) (lf 7896044227642150830124) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 1135020364117508174) (lf 68725987057693) (lf 68725987057693)) (node (lf 3547567) (lf 8560172032700990390284) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499043) (lf 86867055984668) (lf 140750643232836) (lf 99517413499043)) (node (lf 127007486189767) (lf 8486430111093989425198) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132933) (lf 1022407285298987028) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473723) (lf 990869989656068110) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3440973) (lf 1153011674492731412) (lf 155659)) (node (lf 783718705347707014) (lf 95665565057052) (lf 1153035866567475262) (lf 783718705347707014)) (node (lf 7047094345) (lf 112162266251316) (lf 7047094345) (lf 7047094345)) (node (lf 1108012517094375590) (lf 1022438071759241238) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2885787659) (lf 3219847) (lf 103364160110614) (lf 2885787659)) (node (lf 130304812884109) (lf 1144039658134208540) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 13825409102) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248690353) (lf 114361826566224) (lf 17248690353) (lf 17248690353))) (node (node (lf 10134659219) (lf 1026916381478387758) (lf 1044939577892864062) (lf 10134659219)) (node (lf 103915996995749) (lf 8412643126002923978782) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 8265069198701746569292) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 8117243009348296425484) (lf 1007675) (lf 1007675))) (node (node (lf 34636696838159) (lf 963883579015348302) (lf 1153035865627951152) (lf 34636696838159)) (node (lf 140200551866543) (lf 9371909854331165917228) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913153249393488019486) (lf 1026938370838528086) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293461) (lf 6124994650483552600078) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3408215) (lf 882808890990297108) (lf 1335435)) (node (lf 11342766245) (lf 15435874332) (lf 990899676470018116) (lf 11342766245)) (node (lf 13893214411) (lf 7600977391653600460852) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 15235022942) (lf 909421) (lf 909421))) (node (node (lf 81000833945388945089052676) (lf 8926461959) (lf 140747555454998) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 774706005379743774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502259728) (lf 125359358771296) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 1022435875822960708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 98964972961844) (lf 140751448309840) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 9371909846634584522782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 8486511192379956658252) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153060609204256988) (lf 7010555458514021908492) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12819095695) (lf 1008923973335646294) (lf 7969849224932702535736) (lf 12819095695)) (node (lf 14161584323) (lf 102266258800686) (lf 14161584323) (lf 14161584323)) (node (lf 141302345474257) (lf 1022395190134030348) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195173) (lf 846767998940528654) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3490145) (lf 1153040261795479572) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1026932871938015260) (lf 1153049061915164752) (lf 90067113590792198824411146)) (node (lf 51132458639373) (lf 9371909858729212428340) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 103365233893414) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 783713205641134110) (lf 140748629737510) (lf 113810124972175)) (node (lf 855780697969049742) (lf 8264952079822667284510) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5704933395) (lf 918836584202731578) (lf 5704933395) (lf 5704933395)) (node (lf 8121131061) (lf 124809066037336) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 15033475168) (lf 140750106165284) (lf 1253401)) (node (lf 1414197357364863026) (lf 102266124582956) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 123159866572952) (lf 8265105228598277226574) (lf 123159866572952) (lf 123159866572952)) (node (lf 17249067261) (lf 990895281510514700) (lf 17249067261) (lf 17249067261))) (node (node (lf 12013854883) (lf 125352379449351) (lf 1153042463234687032) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 837765196256067630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 1022413881966198798) (lf 811043) (lf 811043)) (node (lf 3457327) (lf 103363623239694) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3506539) (lf 738672808569372694) (lf 1253511)) (node (lf 11068532857727317475340) (lf 8053751836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960629901) (lf 138550948364346) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 140752723509296) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436219409) (lf 918828890909671468) (lf 101165807943736) (lf 5436219409)) (node (lf 3959857203) (lf 7896044219945569435678) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 8265105217603160948794) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800663) (lf 5534689831825006821388) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 927843786880041018) (lf 1153030367398641702) (lf 14564139161)) (node (lf 1135011022429913260) (lf 918828887621337132) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718491165) (lf 117655797940308) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227913) (lf 1153035863212032012) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 1134993975837704220) (lf 140750777450566) (lf 125905692598437)) (node (lf 127008023044291) (lf 1035923578652622894) (lf 127008023044291) (lf 127008023044291)) (node (lf 134706081079461) (lf 124807187431444) (lf 134706081079461) (lf 134706081079461)) (node (lf 3375425) (lf 720658413683654676) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 7969786154746709934100) (lf 548883)) (node (lf 1035923583015338118) (lf 98961684070428) (lf 990896377935134782) (lf 1035923583015338118)) (node (lf 14564270279) (lf 123157382692916) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 124805711134758) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624254603) (lf 3441021) (lf 1153025968278323222) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 138546787581980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114363102478534) (lf 15033172052) (lf 114363102478534) (lf 114363102478534)) (node (lf 140753327751344) (lf 124809335242844) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1237139) (lf 95666438078510) (lf 990899680899203140) (lf 1237139)) (node (lf 103916265447573) (lf 9371873817837565493278) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068102) (lf 9371873843126332932172) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436586065756252) (lf 828750301762093068) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1288063580368977934) (lf 113258758340686) (lf 1153042462697816112) (lf 1288063580368977934)) (node (lf 139650796044462) (lf 8486529189186280128556) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690051161) (lf 9371981935014948159574) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227927) (lf 1153003977508569102) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3178841) (lf 103364025892884) (lf 1597603)) (node (lf 11879653541) (lf 918836583665713180) (lf 8117504250012521594950) (lf 11879653541)) (node (lf 13893198019) (lf 927840484922605620) (lf 13893198019) (lf 13893198019)) (node (lf 909387) (lf 1022413883442593828) (lf 909387) (lf 909387))) (node (node (lf 774698310208405636) (lf 1089564) (lf 103365100175396) (lf 774698310208405636)) (node (lf 105015240155307) (lf 7527055295275178770462) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858316945) (lf 139653010145376) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007219) (lf 140752723673156) (lf 2007219) (lf 2007219))) (node (node (lf 98966248267908) (lf 12483338298) (lf 120957017243740) (lf 98966248267908)) (node (lf 66524279119913) (lf 9298185920734395400222) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865689) (lf 8486529206778466173004) (lf 66526426865689) (lf 66526426865689)) (node (lf 1139544861982818492) (lf 846777894411108364) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88521290481808) (lf 117655797940229) (lf 7674728341350577111096) (lf 88521290481808)) (node (lf 8338874188302428700867) (lf 117659421818926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 1022413881831981068) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162407) (lf 8117360104038119899150) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3391845) (lf 747685509140365334) (lf 1237127)) (node (lf 11611234443) (lf 1144026463994478620) (lf 140752253075548) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 9371954894725486215220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 140748629237798) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198828687) (lf 10604306462) (lf 936845490254381104) (lf 113811198828687)) (node (lf 3288719401) (lf 112160789856286) (lf 3288719401) (lf 3288719401)) (node (lf 1728707) (lf 918836586618650682) (lf 1728707) (lf 1728707)) (node (lf 7852564565) (lf 1044959922884509788) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410069) (lf 15301640199) (lf 8117360117232259432486) (lf 3825410069)) (node (lf 105016045559979) (lf 117659287601196) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728715) (lf 9298122896727891165262) (lf 1728715) (lf 1728715)) (node (lf 141304291885280) (lf 7674701295563557027852) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 55528357404707) (lf 138546787581957) (lf 936853188714823742) (lf 55528357404707)) (node (lf 1630279) (lf 7896125293534955274286) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 1022431474152505358) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 1153025967741452302) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3391859) (lf 1153018271696814102) (lf 1253509)) (node (lf 103915460059301) (lf 1026938369496236060) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 117661435084876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 1022424879901212728) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 1008900883591462956) (lf 107764757299268) (lf 14026940559)) (node (lf 12148170899) (lf 7600977379558972555294) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 9371909862027747311674) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550660235) (lf 1008908580172857402) (lf 8117396151526836600880) (lf 12550660235)) (node (lf 1564735) (lf 9371864818334892130348) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 123153356161108) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195149) (lf 990868890144440332) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 918828887084204060) (lf 118759873036376) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 8412679163596036030510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 1022431474555158548) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178821) (lf 828750302298963988) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 7010591491709087449108) (lf 1204357)) (node (lf 3825541159) (lf 1144013269854748700) (lf 7969930296323065118788) (lf 3825541159)) (node (lf 15638012101) (lf 138550545711156) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 101165808181304) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1400971) (lf 3359103) (lf 891795195900248086) (lf 1400971)) (node (lf 26941189349415) (lf 6641602572536254922782) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813011087502) (lf 16912449620) (lf 113813011087502) (lf 113813011087502)) (node (lf 958547) (lf 17181409379) (lf 958547) (lf 958547))) (node (node (lf 1728659) (lf 837768495663366196) (lf 972886381901316166) (lf 1728659)) (node (lf 134702591025301) (lf 1035914782559600670) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270018969750) (lf 112158239785036) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224719069) (lf 936836692819181580) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805829783) (lf 123154228576340) (lf 882808893406216248) (lf 10805829783)) (node (lf 4228325425) (lf 1144008871808794668) (lf 4228325425) (lf 4228325425)) (node (lf 12986944728738600517712) (lf 9371972933313251541088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 855771899660582926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 303109) (lf 3342681) (lf 8117423157731438084116) (lf 303109)) (node (lf 15637815465) (lf 1008908577555300380) (lf 990900775981645894) (lf 15637815465)) (node (lf 1663115) (lf 963869282075836468) (lf 1663115) (lf 1663115)) (node (lf 109412288176133264657432618) (lf 1022421580024102948) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891648401540) (lf 117653515763719) (lf 792724804620124198) (lf 918828891648401540)) (node (lf 105015240155279) (lf 8264925058224903012382) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 139653278580836) (lf 14027432137) (lf 14027432137)) (node (lf 1859795) (lf 1044959921408114758) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 13825515598) (lf 8560036937906308562980) (lf 10256777027746147745798)) (node (lf 101716906541208) (lf 1144001175227400222) (lf 101716906541208) (lf 101716906541208)) (node (lf 103972048137830297449857048) (lf 9371981929517390020684) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14093884496544902398014) (lf 7969822179145682452492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1008894837821472912) (lf 1026943867054456839) (lf 1153029269094957112) (lf 1008894837821472912)) (node (lf 97926090784102505085681668) (lf 11677925422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 1022425976460066828) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162411) (lf 7969822180245194080270) (lf 3162411) (lf 3162411)))) (node (node (node (lf 598023) (lf 3359079) (lf 855771900197453846) (lf 598023)) (node (lf 12550758563) (lf 1026933971449659420) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 112162668904506) (lf 112713566560397) (lf 112713566560397)) (node (lf 2072813) (lf 103365904982064) (lf 2072813) (lf 2072813))) (node (node (lf 7600842271574581174406) (lf 963857190736281630) (lf 1044931881311469616) (lf 7600842271574581174406)) (node (lf 11215841098488869093392) (lf 123155906297886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 7896134307331279798330) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 17181728862) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 983047) (lf 855787294433984550) (lf 10805780631)) (node (lf 12819325107) (lf 11543707692) (lf 12819325107) (lf 12819325107)) (node (lf 68725987057749) (lf 1026933972792016974) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293443) (lf 1153025967607234572) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 10603446300) (lf 140750240579646) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 9371864819434403758126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930162274341) (lf 140752723230734) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309881) (lf 8117504219226196017166) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3252619) (lf 8117396137233185439766) (lf 1384593)) (node (lf 97318390243469) (lf 1144031961552699420) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784583) (lf 13691191372) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906709713) (lf 1022438074040942648) (lf 15906709713) (lf 15906709713))) (node (node (lf 11879587985) (lf 94566926450732) (lf 12617777246) (lf 11879587985)) (node (lf 1482805) (lf 8412634118803669221406) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 9298167921729048674362) (lf 52232641470487) (lf 52232641470487)) (node (lf 66527500640313) (lf 7969660049559096819724) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1532043) (lf 102263642062906) (lf 972880885416919088) (lf 1532043)) (node (lf 4228243487) (lf 9298086849239174463532) (lf 4228243487) (lf 4228243487)) (node (lf 53332690001951) (lf 1144040757645852756) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 720657313769357326) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 1026915279751708700) (lf 17181409374) (lf 1368103)) (node (lf 4899528773) (lf 1008901982096457774) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 124805308399638) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293509) (lf 936836693356052500) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 6493992585651732906004) (lf 155655)) (node (lf 127004935774371) (lf 95663149137948) (lf 891817186132803646) (lf 127004935774371)) (node (lf 5973286981) (lf 1135002771931463726) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 1022425977131155478) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379454317793767374980) (lf 3473785) (lf 936852086653059094) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 1144037459110920220) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 123159127523406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248886993) (lf 107764756799556) (lf 17248886993) (lf 17248886993))) (node (node (lf 1543675923) (lf 927837189810274350) (lf 972881983854805054) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 927828390294700062) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511405016791359471638) (lf 1144016568390189114) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496542763149099064) (lf 7010438364923710062604) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1279072873654419468) (lf 112159112495180) (lf 1153025970023153712) (lf 1279072873654419468)) (node (lf 69823216705567) (lf 8265105209906579554348) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232641437727) (lf 1008923972329013334) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195157) (lf 7674512145478718750734) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3490133) (lf 828743701605318676) (lf 1335431)) (node (lf 3825606697) (lf 14362001436) (lf 972885277960503364) (lf 3825606697)) (node (lf 5302231115) (lf 7896044232040197341236) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 124808529707088) (lf 15638241481) (lf 15638241481))) (node (node (lf 42333143965709) (lf 3506559) (lf 1153040261929697302) (lf 42333143965709)) (node (lf 34637904994319) (lf 774706002963824670) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412305) (lf 14362280022) (lf 53331750412305) (lf 53331750412305)) (node (lf 811091) (lf 140752723623998) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 1008905281503756340) (lf 990906277968969808) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 8412679154799943008286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348809) (lf 9298122895628379537484) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664527037) (lf 846766899294666764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014166282383) (lf 9060679764) (lf 140750106329144) (lf 105014166282383)) (node (lf 4765294659) (lf 7896017207143898185774) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1144039658134372452) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408159) (lf 87970460450830) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1613957) (lf 3408225) (lf 882786897133862932) (lf 1613957)) (node (lf 3959808043) (lf 112155823800348) (lf 990906273539784784) (lf 3959808043)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 1022438072698765348) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723237347941498886) (lf 139646903238684) (lf 990883188224786470) (lf 81605370723237347941498886)) (node (lf 855780697969082534) (lf 7527082316872943042590) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8265082710607389065360) (lf 17046683768) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389599349) (lf 140752723771472) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 14362386518) (lf 7969822192339821985828) (lf 963853893275631750)) (node (lf 101716906541208) (lf 98967589650476) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866687640) (lf 113257751412814) (lf 123159866687640) (lf 123159866687640)) (node (lf 140754603131070) (lf 882808890453426188) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 11476967587) (lf 123154362990688) (lf 972878680890736696) (lf 11476967587)) (node (lf 125907840311491) (lf 837765193840148526) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 1044959917515800588) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 936852086116188174) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598057) (lf 3359083) (lf 87970997321750) (lf 598057)) (node (lf 26941055082509) (lf 117653516222492) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 125356808634426) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676909) (lf 1022431476434206768) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 810742499852582956) (lf 936849888300892216) (lf 5435957263)) (node (lf 11879686289) (lf 139648580960286) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 102262635135034) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 846754804666581004) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 17046741118) (lf 140750106181670) (lf 14563877013)) (node (lf 139100906021037) (lf 8264979109117012951084) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556749) (lf 1144027563506466894) (lf 68725718556749) (lf 68725718556749)) (node (lf 3383707) (lf 1153029266142167052) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565667) (lf 963857187447488540) (lf 972886383780364358) (lf 125905692565667)) (node (lf 127008023060679) (lf 9298086850338686091310) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644037) (lf 1022413882368851988) (lf 134705812644037) (lf 134705812644037)) (node (lf 3506491) (lf 1153042460416114702) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 6494001592850987663380) (lf 286731)) (node (lf 8486285992611741450374) (lf 1135002771930857500) (lf 8117540274411494113342) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 113261777895476) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 124804636852246) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3375485) (lf 140750106050582) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 126451891093532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 138552290541646) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753327947984) (lf 118759873077336) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1220755) (lf 1026916379263352839) (lf 140750240350270) (lf 1220755)) (node (lf 103915996995733) (lf 8486430102297896402974) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 8486430127586663841868) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 675616916227932172) (lf 2072701) (lf 2072701))) (node (node (lf 52228882882575) (lf 1008919575289135182) (lf 8117540266714912718896) (lf 52228882882575)) (node (lf 140200551866527) (lf 1008900882584829996) (lf 140200551866527) (lf 140200551866527)) (node (lf 12913288357932668993566) (lf 9371972927815693402198) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3326229) (lf 6789077437138304417806) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3424599) (lf 936852086518841364) (lf 1597579)) (node (lf 11879653543) (lf 983068) (lf 1153042464039993412) (lf 11879653543)) (node (lf 13758980291) (lf 918833285667848244) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 127558583844968) (lf 893027) (lf 893027))) (node (node (lf 81000834017446539126980612) (lf 139646903238663) (lf 747687708834709540) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 9297933719155262193694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632368042000) (lf 126458870415456) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023669) (lf 1022438074846249028) (lf 2023669) (lf 2023669))) (node (node (lf 83572884127876) (lf 98964099989511) (lf 990910676015480920) (lf 83572884127876)) (node (lf 9002857885867424645268) (lf 1008893186003435550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769429) (lf 1008918474770874444) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153060609204256956) (lf 7969786150348663422988) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 855771900802154638) (lf 1026938371845161046) (lf 8117423177522647384120) (lf 855771900802154638)) (node (lf 13624729795) (lf 112161863598126) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1022398488668962828) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227941) (lf 7305658328797149446158) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3514795) (lf 1153042460818767892) (lf 319495)) (node (lf 11745468587) (lf 1035940071326973980) (lf 990910671586295896) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 8412724202890844700724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 1022424878693253158) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198713999) (lf 810734797835190277) (lf 828759099197292592) (lf 113811198713999)) (node (lf 855780147877691534) (lf 9297969747952281223198) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761491) (lf 7896125300132025040954) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 1044959922616074328) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 15033491552) (lf 8117423166527531106340) (lf 1677910037)) (node (lf 1414197357364863018) (lf 112161729380396) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 14832787659) (lf 8412679181188222074958) (lf 14832787659) (lf 14832787659)) (node (lf 141304359002337) (lf 103363489021964) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12013887651) (lf 1144039658134208519) (lf 140749837156408) (lf 12013887651)) (node (lf 1026930679425286276) (lf 9371783754641110941742) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 103363623280654) (lf 1876195) (lf 1876195)) (node (lf 3211569) (lf 140750105985038) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3285391) (lf 747680007824130070) (lf 1384583)) (node (lf 97318390292645) (lf 138546787287068) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 139650460008506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 103366441852984) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 918828887084204039) (lf 1044936279357980728) (lf 9731956877)) (node (lf 3959840787) (lf 8264979101420431556638) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400518164) (lf 8412679170193105797178) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798679) (lf 720657313635139596) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 102263507550266) (lf 8560262118987189125158) (lf 7969822190145161576596)) (node (lf 138551150198964) (lf 8265060173910305767468) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101305037) (lf 1135024762163740756) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 8117540246923703418892) (lf 3260681) (lf 3260681))) (node (node (lf 125906229469349) (lf 1144001175226662940) (lf 990906279848018000) (lf 125906229469349)) (node (lf 127008023109831) (lf 95665565368366) (lf 127008023109831) (lf 127008023109831)) (node (lf 134705543946405) (lf 1022421578950361108) (lf 134705543946405) (lf 134705543946405)) (node (lf 3408193) (lf 846759203250028564) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3211601) (lf 792714904586289172) (lf 548899)) (node (lf 1384489) (lf 1008905279020367900) (lf 1153042463637340222) (lf 1384489)) (node (lf 15638012103) (lf 125356405981236) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 124806382223408) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1171595) (lf 3473789) (lf 7969876227838769135638) (lf 1171595)) (node (lf 8707709974640019669132) (lf 139646433427484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936862535504150670) (lf 15301640276) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140753059315888) (lf 12617277534) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 12013723795) (lf 1135002771930857479) (lf 107762877710404) (lf 12013723795)) (node (lf 134702859493557) (lf 963857187447930910) (lf 134702859493557) (lf 134702859493557)) (node (lf 972895731106496662) (lf 963882476215369804) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065690716) (lf 103364831576076) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1288081174635470870) (lf 1135020364117164039) (lf 140749300285488) (lf 1288081174635470870)) (node (lf 139650796044446) (lf 1035922480349102124) (lf 139650796044446) (lf 139650796044446)) (node (lf 53332690051153) (lf 1135024762164019286) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277079) (lf 792721504877281294) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 140750106034196) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 927843783054671900) (lf 1153035867104346182) (lf 12416524453)) (node (lf 1695947) (lf 7896134304032744914996) (lf 1695947) (lf 1695947)) (node (lf 909355) (lf 1022418281489170468) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 1105948) (lf 855774099891798052) (lf 918813498284261508)) (node (lf 97318524510351) (lf 7600842271570151194654) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448521) (lf 126459138850916) (lf 14027448521) (lf 14027448521)) (node (lf 2023651) (lf 1022431477910601798) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 12483354682) (lf 140752253616220) (lf 1237015)) (node (lf 8120639529) (lf 9371972897029367824414) (lf 8120639529) (lf 8120639529)) (node (lf 103971162662587912732344344) (lf 9371972922318135263308) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089087) (lf 7010591487311040937996) (lf 2089087) (lf 2089087))) (node (node (lf 1008894837821472912) (lf 117655797940231) (lf 7969876246530466807864) (lf 1008894837821472912)) (node (lf 1613893) (lf 123156980039726) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 103363489062924) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227943) (lf 1153018271159943182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3424613) (lf 792721505414152214) (lf 1368199)) (node (lf 11745452195) (lf 113255335444508) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 9371972909123995729972) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 140752723427366) (lf 8389500973) (lf 8389500973))) (node (node (lf 6420178585566483398790) (lf 927828393717252126) (lf 972874287273410608) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 113260301500446) (lf 3288719377) (lf 3288719377)) (node (lf 1728659) (lf 9298077849736501100602) (lf 1728659) (lf 1728659)) (node (lf 7852564533) (lf 140752253116508) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 15435874309) (lf 1153018272770555942) (lf 5972893717)) (node (lf 12819341499) (lf 123156845821996) (lf 12819341499) (lf 12819341499)) (node (lf 14765670602) (lf 9371909873022863589454) (lf 14765670602) (lf 14765670602)) (node (lf 3162371) (lf 7969849200743446724620) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 138547391594616) (lf 972881985733853246) (lf 55528894341157)) (node (lf 56630687948871) (lf 8412634127599762243630) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1022435872199081998) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 1153029266276384782) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384581) (lf 3424627) (lf 846777895082197014) (lf 1384581)) (node (lf 95119232770189) (lf 1035945568885194780) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 123158993305676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 1022431476971077688) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 1026915281966759980) (lf 114361827065936) (lf 10805715085)) (node (lf 12550824099) (lf 918821191039942686) (lf 12550824099) (lf 12550824099)) (node (lf 65427317923927) (lf 8412724206189379584058) (lf 65427317923927) (lf 65427317923927)) (node (lf 139654554501334) (lf 846758103201513484) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1302667) (lf 1026922978548154426) (lf 1153022671488221232) (lf 1302667)) (node (lf 4228341807) (lf 7896134299634698403884) (lf 4228341807) (lf 4228341807)) (node (lf 138553499295948) (lf 1144037459110920276) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244301) (lf 1153042460281896972) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 94563637493788) (lf 140751985410136) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 963865985822670894) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003056068993060733092) (lf 1022435872601735188) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195205) (lf 103364831641620) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 7231952420594004721684) (lf 1335429)) (node (lf 7046766631) (lf 12482723868) (lf 936856480941473860) (lf 7046766631)) (node (lf 14564335817) (lf 139650057355316) (lf 14564335817) (lf 14564335817)) (node (lf 13282196222757233557544) (lf 12617777251) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1663115) (lf 3383707) (lf 8117504223624242528278) (lf 1663115)) (node (lf 26941189349391) (lf 94568603549726) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 17046683732) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 17181728956) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 918833288956182580) (lf 990900780410830918) (lf 1220629)) (node (lf 103915996881045) (lf 86869472346142) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 1135019264605585484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719037) (lf 990879888347725836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805829775) (lf 125351037140999) (lf 936852088934760504) (lf 10805829775)) (node (lf 175926021652528) (lf 98967723868206) (lf 175926021652528) (lf 175926021652528)) (node (lf 1585320401457348696) (lf 9371981940512506298464) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473693) (lf 882793497424855054) (lf 3473693) (lf 3473693)))) (node (node (node (lf 565253) (lf 3277151) (lf 855765299369590804) (lf 565253)) (node (lf 15637881001) (lf 1026922976333217820) (lf 140750776680518) (lf 15637881001)) (node (lf 1679437) (lf 1026919677798547508) (lf 1679437) (lf 1679437)) (node (lf 1941731) (lf 1022424878559035428) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 125353386082332) (lf 828753601639153702) (lf 1171471)) (node (lf 105015105904807) (lf 8412499010814847860766) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101206733) (lf 15436021862) (lf 15101206733) (lf 15101206733)) (node (lf 1859763) (lf 140752723689542) (lf 1859763) (lf 1859763))) (node (node (lf 118208171548823) (lf 13825064967) (lf 846773497975144484) (lf 118208171548823)) (node (lf 12416614568) (lf 95669054717996) (lf 12416614568) (lf 12416614568)) (node (lf 123709622509769) (lf 1135019264605880396) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884496544365527102) (lf 8117396131735627300876) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123156108083344) (lf 1035951068523839584) (lf 1153030368606601272) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 138550143057966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214430691488) (lf 1022431474018287628) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244331) (lf 8117396132835138928654) (lf 3244331) (lf 3244331)))) (node (node (node (lf 204817) (lf 3408231) (lf 882793497961725974) (lf 204817)) (node (lf 12550758539) (lf 1035941170838618140) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 113262180548666) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941709) (lf 124807187660848) (lf 1941709) (lf 1941709))) (node (node (lf 7600842271574514024582) (lf 1008893186875850782) (lf 140749300826160) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 125354929586206) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076869) (lf 8412643141396086767674) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443547829) (lf 140753059471464) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 1106040) (lf 936852087726800934) (lf 12416393367)) (node (lf 12819325099) (lf 138550008840236) (lf 12819325099) (lf 12819325099)) (node (lf 53332555767837) (lf 9371972923417646891086) (lf 53332555767837) (lf 53332555767837)) (node (lf 3416479) (lf 7969876222341210996748) (lf 3416479) (lf 3416479))) (node (node (lf 95119098552483) (lf 837756396002066460) (lf 972885284268736580) (lf 95119098552483)) (node (lf 98531217821735768226848774) (lf 927837186387722286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 140747018821646) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 1153035863346249742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646737) (lf 3375481) (lf 828744801116946454) (lf 1646737)) (node (lf 130304007577765) (lf 1026943867054456860) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 138552156323916) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906709681) (lf 1044959920468590648) (lf 15906709681) (lf 15906709681))) (node (node (lf 14027071633) (lf 1135001673023848492) (lf 127555966599272) (lf 14027071633)) (node (lf 31339638579221) (lf 8486421095098641645598) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 9371954898024021098554) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 1153002877862707212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 102265185779850) (lf 1135009369605242938) (lf 990895283926433840) (lf 102265185779850)) (node (lf 8523341871) (lf 9371873825534146887724) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701903) (lf 138546787582036) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 6493920524759159963662) (lf 3211535) (lf 3211535))) (node (node (lf 10846892702916925472774) (lf 1144008871808172060) (lf 140753059151976) (lf 10846892702916925472774)) (node (lf 5436416071) (lf 8486529190285791756334) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 1022408384944848918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342661) (lf 972865490375082004) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286727) (lf 3293511) (lf 6789140490831622602772) (lf 286727)) (node (lf 127005338443943) (lf 963865983540641820) (lf 8117504245614475083838) (lf 127005338443943)) (node (lf 7047028805) (lf 1144009971320422446) (lf 7047028805) (lf 7047028805)) (node (lf 1108013067185963206) (lf 1022431474689376278) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1138699) (lf 3506553) (lf 972880883672088598) (lf 1138699)) (node (lf 130304812884133) (lf 1035953265466703900) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 125358150811726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248886961) (lf 124807724630084) (lf 17248886961) (lf 17248886961))) (node (node (lf 3422740499) (lf 963865986829303854) (lf 990896382364319806) (lf 3422740499)) (node (lf 103916265447603) (lf 7896134291938117009438) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748167) (lf 927853679062138956) (lf 119311441748167) (lf 119311441748167)) (node (lf 1024123) (lf 7305586270103599759372) (lf 1024123) (lf 1024123))) (node (node (lf 1279072873654419468) (lf 1135019265344110668) (lf 1153029268558086192) (lf 1279072873654419468)) (node (lf 69823216607263) (lf 963864886311043116) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364418591) (lf 9371954913417183887446) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227925) (lf 1153002877996924942) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3539285) (lf 1153022669609173012) (lf 1597575)) (node (lf 7046832169) (lf 15033171996) (lf 8560262135479863541828) (lf 7046832169)) (node (lf 5167996995) (lf 8264979113515059462196) (lf 5167996995) (lf 5167996995)) (node (lf 15638241449) (lf 124809066578008) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217805837) (lf 3539327) (lf 990874387702579222) (lf 42334217805837)) (node (lf 61026184060943) (lf 7895981169550786134046) (lf 61026184060943) (lf 61026184060943)) (node (lf 101553310987325458780586000) (lf 138552827412566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 1022425980218163268) (lf 811059) (lf 811059))) (node (node (lf 83418980840614172431630340) (lf 1026919680013271092) (lf 114359947477072) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 963857189729648670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 9371909871923351961676) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664395965) (lf 6789194529629104635916) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671546511) (lf 138546787287047) (lf 7231979461982978293816) (lf 10671546511)) (node (lf 13356277955) (lf 8264952088618760306734) (lf 13356277955) (lf 13356277955)) (node (lf 141302345474265) (lf 1135033558257041510) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490079) (lf 140748226936846) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3440993) (lf 1153029266679037972) (lf 1105927)) (node (lf 3959775267) (lf 963882476215304220) (lf 1153042464845299792) (lf 3959775267)) (node (lf 51132727140365) (lf 963869284357554228) (lf 51132727140365) (lf 51132727140365)) (node (lf 1663147) (lf 1044959919126413348) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723245044590043142) (lf 139647037456412) (lf 91270203293734) (lf 81605370723245044590043142)) (node (lf 792729753094504590) (lf 810734799982854174) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728595) (lf 139654889193596) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 1022438076188426328) (lf 8121131109) (lf 8121131109))) (node (node (lf 963857191877664902) (lf 14362001415) (lf 8117396144929766834212) (lf 963857191877664902)) (node (lf 1531963) (lf 7527082324569524437036) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 1135020364117213262) (lf 119311374549144) (lf 119311374549144)) (node (lf 17181958334) (lf 936852085981970444) (lf 17181958334) (lf 17181958334))) (node (node (lf 12013838499) (lf 125352379449349) (lf 1153040264211398712) (lf 12013838499)) (node (lf 125907840344261) (lf 7896044228741662457902) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 140752723214348) (lf 843875) (lf 843875)) (node (lf 3506477) (lf 972880883135217678) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 1044923084547358742) (lf 79791760605869320014184452)) (node (lf 11068532859376786292772) (lf 123151745450012) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 126456320278586) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 1022435874480783408) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 11543814188) (lf 972878685319921720) (lf 3288473613)) (node (lf 797232803100295312) (lf 7527109338470707314718) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400632852) (lf 1135009369000935482) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 7010402336126691033100) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 17046683655) (lf 8117423167627042734118) (lf 12416458905)) (node (lf 139100905971885) (lf 8412553061706957799468) (lf 139100905971885) (lf 139100905971885)) (node (lf 51132995575837) (lf 1026938369496236116) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178761) (lf 7969930265536739541004) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436579) (lf 1026907583170199580) (lf 990900782289879110) (lf 125906229436579)) (node (lf 118211393151171) (lf 9371873826633658515502) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644005) (lf 1022418280415428628) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522875) (lf 140747018584078) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 846773496901402644) (lf 548875)) (node (lf 1035920284480454790) (lf 12080021532) (lf 972881979425620030) (lf 1035920284480454790)) (node (lf 13490512069) (lf 12080283700) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755045) (lf 1044959918186889238) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 3391869) (lf 8117423158830949711894) (lf 1155211)) (node (lf 8707709976289488486564) (lf 1135033558256893980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 139651802185806) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753327947952) (lf 124809066807384) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 12013707411) (lf 1035923580733145134) (lf 936856485370658884) (lf 12013707411)) (node (lf 99517816152213) (lf 927828392710619166) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 927853681478058060) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 1153003977374351372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52231030431767) (lf 113258624122958) (lf 1153040263674527792) (lf 52231030431767)) (node (lf 140200551768223) (lf 9298167914032467279916) (lf 140200551768223) (lf 140200551768223)) (node (lf 12913288357382309134366) (lf 1035945570093285462) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162391) (lf 8117243010447808053262) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3473751) (lf 972880883537870868) (lf 1335443)) (node (lf 12416524455) (lf 16912449564) (lf 140750642462788) (lf 12416524455)) (node (lf 1679563) (lf 918833288083767348) (lf 1679563) (lf 1679563)) (node (lf 892971) (lf 17181728928) (lf 892971) (lf 892971))) (node (node (lf 112711552835723) (lf 98964972404764) (lf 792723705108496420) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 9371720695450234617886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573325) (lf 15033368672) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007267) (lf 124807723860036) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 1135006071070359604) (lf 118757993988184) (lf 810731505810817156)) (node (lf 1515577) (lf 9298167906335885885470) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 9298167931624653324364) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153060609204125884) (lf 792710506539778060) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 123705863954585) (lf 1035945570965700694) (lf 855785090578890808) (lf 123705863954585)) (node (lf 14161600707) (lf 113261375242286) (lf 14161600707) (lf 14161600707)) (node (lf 141302345474209) (lf 1022399588180606988) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260709) (lf 8117315068041846112270) (lf 3260709) (lf 3260709)))) (node (node (node (lf 581639) (lf 3539297) (lf 140747421237268) (lf 581639)) (node (lf 11611234467) (lf 112158239719452) (lf 1153042465382170712) (lf 11611234467)) (node (lf 100344827939109294114947084) (lf 8486511179185817124916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 1022435873809694758) (lf 7315693645) (lf 7315693645))) (node (node (lf 113810124955787) (lf 810734803405406238) (lf 103365905481776) (lf 113810124955787)) (node (lf 1450033) (lf 9371756724247253647390) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 8265060181606887161914) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 140751984681048) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410071) (lf 15301640197) (lf 972867685774458916) (lf 3825410071)) (node (lf 1414197357163462698) (lf 113261241024556) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1810643) (lf 8486466157483194499150) (lf 1810643) (lf 1810643)) (node (lf 17249067233) (lf 140750105968652) (lf 17249067233) (lf 17249067233))) (node (node (lf 8338730055520019054755) (lf 126452763656294) (lf 1153049060304551992) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 7600977388355065577518) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 1022424877082640398) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 8117423154432903200782) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3482023) (lf 8117360108436166410262) (lf 1646727)) (node (lf 103915728511147) (lf 139646433132572) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 113263388508236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927759) (lf 124807187726392) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 94566926155820) (lf 140749837697080) (lf 10805715087)) (node (lf 12550840499) (lf 837756400163045406) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 963872582892437562) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 6051198665889813790732) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550660243) (lf 102263641767994) (lf 140748629196838) (lf 12550660243)) (node (lf 138551150198956) (lf 918828890037256236) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980386013) (lf 1144031961552699476) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 972854491634925580) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 783720896249823260) (lf 140751448539216) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 1135002771931168814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229124) (lf 1022424877485293588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522881) (lf 7010438369321756573716) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 1153018271562596372) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1035926877187244060) (lf 140750239809598) (lf 2751782949)) (node (lf 14027399365) (lf 126455917625396) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 101165807984696) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3506557) (lf 882787996645490710) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 1144052852273938460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114363102478478) (lf 15435874388) (lf 114363102478478) (lf 114363102478478)) (node (lf 974965) (lf 127555966140515) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 1144009971790233646) (lf 140750643003460) (lf 14161207443)) (node (lf 101716973625493) (lf 1008893184392724510) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068054) (lf 1008918473160163404) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347548) (lf 855771899526365196) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1288081174635470862) (lf 117656670355540) (lf 1153049059767681072) (lf 1288081174635470862)) (node (lf 1144019321196232862) (lf 9298194935630231552044) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690018385) (lf 1144031961552978006) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 828750301896310798) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106501) (lf 3227993) (lf 7674701299961603538964) (lf 106501)) (node (lf 15637749925) (lf 102260219002908) (lf 8117540278809540624454) (lf 15637749925)) (node (lf 13893197963) (lf 927840487338524724) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 103365099675684) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 113254932381703) (lf 972867690203643940) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 783713202218582046) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206735) (lf 15301804132) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 1022435875957178438) (lf 2023635) (lf 2023635))) (node (node (lf 10256524826167014998022) (lf 13691297868) (lf 127554087092318) (lf 10256524826167014998022)) (node (lf 8120639513) (lf 9298194927933650157598) (lf 8120639513) (lf 8120639513)) (node (lf 103972048106303450790821912) (lf 1035940072535146572) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544902529118) (lf 7231952416195958210572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123156108132504) (lf 117656804851798) (lf 8117450199120411656248) (lf 123156108132504)) (node (lf 55531042054213) (lf 125356003328046) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 124807187365900) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260711) (lf 846777894545326094) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3457381) (lf 828750302433181718) (lf 1630343)) (node (lf 12550791339) (lf 963883575726948380) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 1144013269855305780) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 140748629434406) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600770206283894702214) (lf 86870478979102) (lf 990888685782925360) (lf 7600770206283894702214)) (node (lf 3288703017) (lf 10603888670) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369477) (lf 9371864826031473524794) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852433461) (lf 140752723869788) (lf 7852433461) (lf 7852433461))) (node (node (lf 5973155865) (lf 15436128358) (lf 7969822193439333613606) (lf 5973155865)) (node (lf 12685107379) (lf 125355869110316) (lf 12685107379) (lf 12685107379)) (node (lf 1810525) (lf 1008919574282502222) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8117423153333391573004) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 139646433427461) (lf 990896384243367998) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 918829989548884014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 64328477483045) (lf 1044959917650018318) (lf 64328477483045) (lf 64328477483045)) (node (lf 3178809) (lf 8117459183229922230286) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646725) (lf 3506547) (lf 7010591492808599076886) (lf 1646725)) (node (lf 103915460059277) (lf 117655797940252) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 125358016593996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449731119) (lf 972878681226281016) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 1026915279751708679) (lf 118759873577048) (lf 11879456909)) (node (lf 12550824083) (lf 7896125284738862252062) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 8486511182484352008250) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440295513) (lf 7010429357724455305228) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1532063) (lf 102262634921989) (lf 855787295105073200) (lf 1532063)) (node (lf 4228341791) (lf 8265069181109560524844) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001999) (lf 1144039658134208596) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260685) (lf 140746884366348) (lf 3260685) (lf 3260685))) (node (node (lf 8412526040113556504708) (lf 963864884028997660) (lf 120958896291932) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 9298122879135705120814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 1044959918052671508) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 855771900063236116) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 7674674278363839266836) (lf 1597573)) (node (lf 3288670245) (lf 13690830876) (lf 8560226106682844512324) (lf 3288670245)) (node (lf 15638077641) (lf 7527109350565335220276) (lf 15638077641) (lf 15638077641)) (node (lf 15638257893) (lf 15235252384) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155085) (lf 3408255) (lf 936831192174034966) (lf 1155085)) (node (lf 34637904994343) (lf 6862963501421172195358) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 123159664394326) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 1022424880303865918) (lf 974947) (lf 974947))) (node (node (lf 46730922074131) (lf 98961684070405) (lf 108862389338182) (lf 46730922074131)) (node (lf 134702859460757) (lf 1134993975838146590) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777753) (lf 1144026463994544204) (lf 1777753) (lf 1777753)) (node (lf 141304224653533) (lf 87970326233100) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12819112095) (lf 8053751813) (lf 972880885953790008) (lf 12819112095)) (node (lf 21475344440) (lf 6862999539014284247086) (lf 21475344440) (lf 21475344440)) (node (lf 1585320401457348688) (lf 1144037459111116896) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 936836692953399310) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155205) (lf 3318163) (lf 1153025968144105492) (lf 1155205)) (node (lf 1400875) (lf 102262634922012) (lf 1153049061244076102) (lf 1400875)) (node (lf 44535388921869) (lf 98964100251700) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941707) (lf 1022425978070679588) (lf 1941707) (lf 1941707))) (node (node (lf 43433863667727) (lf 126450682527751) (lf 103365234393126) (lf 43433863667727)) (node (lf 96218744414351) (lf 783713204634501150) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 138553901154406) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 1022435876628267088) (lf 1728691) (lf 1728691))) (node (node (lf 118208171532435) (lf 13825531982) (lf 7010555471708161441828) (lf 118208171532435)) (node (lf 12416614552) (lf 7895990184446622285868) (lf 12416614552) (lf 12416614552)) (node (lf 123709622509721) (lf 1144026463994839116) (lf 123709622509721) (lf 123709622509721)) (node (lf 115457101795695841518534718) (lf 828739303558807564) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 8117504242315940200504) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 139649654702126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214430625952) (lf 1022435872064864268) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375405) (lf 828740403070435342) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335889) (lf 3424615) (lf 936836693490270230) (lf 335889)) (node (lf 6862972516324592599178) (lf 113257751363612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 12482936890) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941677) (lf 1022421580829409328) (lf 1941677) (lf 1941677))) (node (node (lf 1187857) (lf 1008893187010068510) (lf 103366442352696) (lf 1187857)) (node (lf 11879702697) (lf 126454441230366) (lf 11879702697) (lf 11879702697)) (node (lf 51133264076821) (lf 927843785873408058) (lf 51133264076821) (lf 51133264076821)) (node (lf 138554908639412) (lf 720654015100207116) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14563877015) (lf 16912523388) (lf 972880884745830438) (lf 14563877015)) (node (lf 855787295844221098) (lf 139649520484396) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 68725987057741) (lf 9298194954321929224270) (lf 68725987057741) (lf 68725987057741)) (node (lf 3449251) (lf 8117450174931155845132) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063587) (lf 918821190502694940) (lf 990899682778251332) (lf 99517145063587)) (node (lf 98531217821735768159698950) (lf 7896134300734210031662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280612) (lf 1022399588717477908) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 972855591146553358) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384601) (lf 3408249) (lf 1153022669743390742) (lf 1384601)) (node (lf 103915728511117) (lf 1035951066443415580) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 139651667968076) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248919761) (lf 140752723574840) (lf 17248919761) (lf 17248919761))) (node (node (lf 14027202705) (lf 1144008872278605868) (lf 17181409440) (lf 14027202705)) (node (lf 31339638464533) (lf 918821193455861790) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907479) (lf 8486529196882861523002) (lf 65427317907479) (lf 65427317907479)) (node (lf 13872496543863466164280) (lf 720658413146783756) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129237020685) (lf 112159246417996) (lf 103365904941104) (lf 51129237020685)) (node (lf 8523341855) (lf 963864884029325356) (lf 8523341855) (lf 8523341855)) (node (lf 53332689936415) (lf 139646433427540) (lf 53332689936415) (lf 53332689936415)) (node (lf 3244303) (lf 6789068429939049660430) (lf 3244303) (lf 3244303))) (node (node (lf 88859811084653856798556166) (lf 11677319196) (lf 7969876249829001691198) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 1026916380605972526) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 1022413882503069718) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162439) (lf 990879888884596756) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p38518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223a3eec6750e231c1c38847658eca1f729dfc6cd0c9a4bba9dec37f26311f1643787c4a777452c81a82ff23494ee601f8045097a11da9dbc3d51d714ed625b8498a4bf497c1cf47138e0e1c4a935c24524d54ece1378648855707ec16782aaa5d712dc34947118e221ce69758738902321bc40852f5a5ea1f7298cc70726321c42283c5070d810c061758300a76300fc02182dd049a0a42953d2a70d554ebe0ea8e389ca3085c72853ad896e1a329d5d1cf229217648dd53a98086011485890ed0bb2438a9d3d29b0fd54e962ba927a90af21bc42b53a38cda17ea3b5c87b0ed6019a9d0c4ab26fb4df4033539f8d9a19342e2832903a2177c388939d90aa220c449539b90661e3e444878ea733059c9c44873912221cc3555397906a1e164458784a72b041409c539382be05029c8c4c301094e1e9c38cc6a71f0bac60d4875910621d4355483790f620da3bdc8890ef54e361bc8c6a905f1bb4280882f0bf51dce4458772a71705a49c4c0fb01094e1e1c18bbca70b03f4042538380961e4409c5381876a139229dc53b0edb019c3b68838a6fb4df43b5537f906e4df643d88168f5b21ec3d6537b81e602129bcd25f07394dde0b58084a6eb0b741645373899a0ebc1f75371886a4dbe3a4936d8d6e15529b5c24f00691c5632a8714848f090c12381d6905b220c41652f181fe02123f3c7f10fcd21864378860913718ec97887e28e73226c3ee83498e121ce43518348a6d34a6c44653678e5a1acc1af5365a60a19229b1c89110894d86374866d0e6d4d7e07880d6a6bb0f542fd52998ac2195c0539298a6b7029c1dc8450a6b312c424a5357885611b29aac41b01094d4e3b680668fb720fc3ed535187161d1a9a7c6030c511d963b287bea69b1974346486990d218ea9a5c65f269310d4324472f8ade1cbc9a3c6b10aa94d163788742a6870f5491e53418e0e1bac39d533f89a600d2997c2510cd24cbc1af475d8eba223a99ec2570c914cee215933981a6125a99bc25707160d7c35c8748a66b1c8c89c473d8e121cf2999c07d010206d2998c6730e794cbe3598732a65b06dc89c532b817e3e92994c7070caa0b4438a93278742212e44788910fd91d863b0884aa64b044c0a453238aa21cca2a2c5210a0515062a080810a894c861c68748a63f1c1c38a531d8cbe0dc228dc2030599145628d86b70a294c6e21b843300691c3e384870f26334bdc98bc7090dd219b439c53158d9e30fa989c6530e331b3c38c53118b9e174c10648658eca219431d530f8e2e18ec446889d10c94c3632f92d9051e0b74106530b813a05e421c8034a61310c42168034a60f1b041d8c09d0762046c01a485f90be2282982c5d10ba600d2981c6eb0b061cda406c86f10194c0621280a7089d4bfe33592cea5fb1c2439c52fb84ae0b2297cc5cd0cca4b3a97bd2eb11354bd63b2888d0e21217e441885ea5e70914155482f90c221bc41752f190de21a2977c7070e214bb626485008e6f1c2439b52eb913a22323e5c86f0f951db6436876ca5d30e9c1f8432d808608ac0e181f486470c8c359832c822303ec0de40b3807e09fc059410f8222043c36052e785de0d7a972c6b90d7e144a88cd11922360ff489150dba5ca433411490daa5cb089411390eca2330ffc2049118a5c701040b18084a5c3180c20a92c0a5bf173c32452dd838607ca96dc057075a10ac1f752d9845a08ac14752d79c460ff471252d5857a0d74969c1c904bd4b46207841108d94b3e1288648a59b10ac3244001801e000427083baa597003c00084e3077542b610c821f21594b0602a92c0a59301541178084825704340b1812aa58f219c05a92c5849a19ac961c42f0c914b06107803307e54afe0b381b2a57b015c20a8084a5770a1443352b9821a0c5c09552b781ea06ca433c03f0165217631d85fd10ce224442e47ab91161eaa958c05525614ace11592b2a56b059c0dd52b380aa070c10752b1841e007404247ff80aa08b410847df91121ffa3d2c7df11221e92957c381032f02fc0cb52ad8cc21b6439652ab883e0212954d2a90e2e22343b287dd10e20d2431b86aaa55318b431786ab06924a9e43a88830fc14a1e085813090171c241c2928724e61cfa3afc56707721b4c05385c50bc221543af87c38f86202c93692a58c7211422a1c0790a854a8e407863b0ec221aa950c4c90a42140294fc17102ea00d294ec43907e14a6e44e87dca533127c212844ea52f0f9c01a5295a3a23d0c22291d2a527127c2cf529185a20e82936c65724d94a3e38483830cea091439e927306994a36177832a8bdf17342f7528b8f2621ec3bf528983a20b3c13352878e120e14942c24306991fbe45383a10ec71d8c3f75283a4ba210a940c1b721f549fe38a862f069149f61e28034a4f7133493cc4350aa949de36886550e2149be384926f0eca223419f87df0eba227c39d873d0d2e18ac388433f86961a7419f52758b021c242b1926f0eca223438986970d3a1cec1a59273913e49c644887dea4df1c243ee889b06961a8c39d526d814e09aa935c2eb069149a624f859a867f0d343178710867b0cfc03f833ca4cf1b143298710a4cb149c37392638d960cc4380526185a219d41be839d0e72497e3f5925d913a226a92dc0a71e2949660538182a4af13342aa41b98ab213920dbc1b700f206e292ac3ad07ed) (ReplayFast.packedGroup 6 0x517e1d583c8a8bb1bbc3a1545b8caa4bbaa2cd2f70e6d515e1bf873aa8ab149c2ce47f18fe2205aa29c84510861d7492e94518e2e18ac39b544f8772193c36984c909ca208c40e885710321774280944d8c1a0f4c303544b824206028ded1bd09f241faa24c60d288f147c37e5445a5ee4bbaa21c825112d51061d383eea72b157c9fb849f272a225aa1fd2ef287b4da41a5543b8c9e148436984c90ab20ee4272844d101a208aa01c573280550e6118820a8677058c19d543781020f8429e92b90a2950d6270904ea8670f4c249543187761ff4033542f8a461402a16c6610db21caa414c82910f94486898912109f241a2a15c663078e17baa04c661281150a604a80d4a84f1d7443f5425846a0d0a987c425261d508e089815d028150860b5854aa83f1b1c30786fea83b1da43dc81fca8370b241658255041d506612b835ea82f183c942c64f250950560f78324a827195438b5411877248b20dcc3b90a42132436981b8a81f1d5c3be540d8276502e3c7875aa8131b642f754078db21984a02c56f0e55500e333872aa803025406b53ff822605f29fec4af27f710ac24953f98bba13944128858a7ef157c9fac6530e2d4fbe33385710e554f662919250a74710d42b78554a73f4da41a640db81e6036a9ccc0fd03694e563b0859aa6bb16942aa530f8e0e0914987530d812a0372963c23303f14ae60898140a5531b2429686fca50b0ee42ee527f848a0d42935c3a707e5498630786fc913b148c37e48918e0e4e7a445c70725512226383927e910701449f748818b9a4f62417c5c7105d21ee02a930c90f300fc963433f8e0e0cfa43bc70924c121c6376935c90df158c87c475f8cae1d7a2fec5c70bf921b6385926a90d7012c9ca48698b8e4e8a431c2392731091e01d824690b71c2c94247158e0e1c5228dc2550a350006202800090a7058c95c434d8e160d322eec5c50bb9048e01c81228bf7171c2fd41d9807607620edc03b03b5075e01d81d6877b00f41de43bb807a0eea1dfc03d077d02b601b80ac815300dc05440ab806e02aa09dc04b027504e60258138826f012c09b41278072049a060c0490181031602480c48187012406140c78092031a0ffc04d03fd0806026820083fb01340fe43c1807a0f02092c03902490f6602783d887b7013c1ed43d7809e0f5a1efc04f07bd0f7602783dc8e771c2439d47c191221f023cdc8910f35207e448881e909b22444294771913a1dc2414c89d10b5206644e88288f4722743d147f990da1fe23dbc86d0f6d1ebe43687ae8eef21b43bb478190da1e02402c86d1031200e43688048eb321ec3ac47f790f61fda3dac87b0f691e4e43d87928f0f21ec3c347f190f6200a3eac7f10fa91e863f887a0906321344184825909a2092407c84d101d1e9e42687a68f3f21343cf485590de21a2420c88311011f4e44187d29043220c410483f910621523f4c7e910811ff63f487fc90771fa441d481b8fd2206a404c7e910111fd641f88628f9f20fc3e747b9907e1ee23d8c83f0f611d5e44587568f7b222c3fa424b9112092a3aac8890ea91ece44487b28d5721e435547bb90ee1aaa3b8c8710d5518ee435863a84971eec125476f8f7a092a033c77100cd1da63b780668ecf1da4033475b8ece019a00bc75b002d1d663ac80168eaf1d5c00b53f38772193c3698451013e0a540e885e0a6631c2499843518e160d421a5c70b06950d3e385834e8e2f1c1c38b52678e0e499a39fc7090e7d177e2e285de8bc317142f0529d80ae4a729f4c05727d14f9e02893e6a7af197c9eb53cb8ba24f2a9c9c05327254d7e028935ea78f12c49e353c38cba4f0a9dcc65d27714dce02b9372a6eb09349ba40b381ee02ca974c05725d14c960299324a60719cc98152dd84564b7296ac09b25a904ae020812aa5c308c497052bb811e4aea105c0550415083602a820c841f0154107421380aa084a1f9c05707e50fde02b83f687e3015c1f843ef80ae0fba1fac05707e9495602b92548423015410841f3808607ca05cc03f017102d601f80b4839f174c0e743b38ba20eca098c041026104b6020812c81b3014406c40dd80a20372305c5cf0c154a1e02092868287014c0a1414580a605120a4c0530291051e029814681b7014406d40d580a2035206bc05101ad02de01f80b6817700fc05d412f808204ba0a0c053028104ce02081328be317342f845f58b9a17d2304c5cf0c11181e2e7860683e3010c0f841f9808607e20fac04303e907de02181f6879701141e543c9808a0f221e7c045079d0f3602283cc87a301141e852778e0e49da2f9c5cd0be517de2e685f6891b014424653b18cbe4ec2988c05526214fc62b685548eab1d5400b53ef81aa025c9f6c0990c914fae03381230f0a1da21d7c3f30ba20ebc36044d1899e134401a45fd8cda17f2246c0f3091a4f9a9f4c48b25394f9e04c80d6a7cb014402a82c6a7c74f8c2c1858916514f8e58893e18b0e354a9efc42f06ba19229eec65103aa099a9edc0570a294f662e9864503ea0a429ebc2e527814f5637486eb1b214f4e0d285c0a7a33f4c1509168a79f19d43368c02a79b05a40de53cb882610641d953c982d60cea9e3c42b092d3fde78b8ff702fe441a9e2cfd1241211f490253c389621a4a9e0c4b90d254bd638392f4a6c7497442847dd848a0e0c3ee488fa6c6)) (q (ReplayFast.packedGroup 6 0x12ec1e18470abcf14b437195e70b3958ee7d2906503164422b1cc0ef285158de3418648ac6b03ec9e6563382ce0d12b18c74b268958be0af854aac5b19cca2c562b8cb60d8ca7256298cba12f434648718b8e21c2b13c7172c4b509c37e5623a1a6440c1cd90e4ac4305740a3561f80f20502b0ec51f0a2d5116a2292fcac370fb43798512ac33511439b56178cce58562b88732a59b173c9665435a45e50d49285613876a1772b08c4350925583e3a5872cabd7194419881d52bd51f363b987ccac1b213437e48298dfa20a42fd560b86e61d22b04d2fd0c6a0d42181c7d3108221d418184d90e010c061988300ac0f1bcc30356058c3e1a32b01c1af0a7e170242cc6fb09c9203e228880f10b1580611b81f8abff106c1e855fd8ea2500aafdc75128094e9e9d3839cabf3090c1a849ef848627baafbc23d06854d5e2579356abeb10e41e555f3a4e20cfaaf8c6b9064957be1bf87ef25f957b6177928d064a058c09655eb8bbe1bfc426c84d10fd4e660b49398abd3497497e55e7a5061cdaaf2c4cd0d81530e33294c28e33156c38c55e381fa16cc0da55e185fe075aaefd2db0c91045e08b81150d81577604680ed10ce02d4ab380d52bb710acad355d981de06740d945e38bc61d6aaebc4e12bab0414093447788ee18fc237445d88d6117432455d382c204b21a0c15d045e0d02ae8c3cd0792198c96645e38f1e1ecc09b81fd03120a6406a44618bc611841e555cf82ce03bc9aa55cd8cf61922ae5c6590c5157262d385a50d25571e36e85f6ab8b20243cc55c38b5e06da84dc04f0096426a3e7c7690f9e0b6aae0c37d06ea31b2adfc4f7164d56f6041807f0a9156ee569842b15a956e609b95b7802207f2adac167037956ce20a83f4ab6305a4ad195af80fa06f2ad6c38f0e8d56ae2bb9250ab5356a4296852716fd56a65c08521170d569e33594dcab4b2ecc293852117d9568e0b48548ab43067c0db559fa53656763f5839eab371ecc0fe559982d60d0aacbc4cd0a2556560899392ab27042c096559182d206f403e854aab1f1b44977558d8c7e191c147558b8cd21b6c399446788b2119c324558982aa041427c813aab0f10bc23955858f0e1dfaac1c105024956062a886488bcf179c0fa478b862e04ca3bcc22b0415018e031806100ca075c3d8878b0ef255fe091800b015155f6086812caaf7540409255798bd20f32abbc45f079155d62c580c30f0220f2ab9c08f016955c61f7956f87e255b63798516aad706fc10055698112030c055877d8ee61df2062c0890189559e04680ed01ad0d2692e929b069155963f687eb24e249741a455638e16558442a87e311460d22ab0c69f0d4e557e97e955da4e60d42aadc23303e9556611a81f2aaaf1b3caaac55b0e254d560229354aaa717a41e855518726034c1ca554f8a4243daaa6c62b25f9552e953886caa931a8c1a8554782c60c4c1a2554582c60caa727ceb71c9e17e476647f581e20aec441461d8ed21fd430e55438102020c1a155419b3e183c6cd553180f654c2a9fc4cd0a2d54f60ae8342aa77195436792eeaa7354e462b86d71afd54e636486cb18851fa63f48798aa6f134428b55358dd24c5c42f8868aa671ae435f8516aa6301e41a1552f81020d0a935c40f24d554b61278648aa5721044505529837e075aa93c27b03e54abe15d80f105cd1e96022803f08e10e061c08245255e1e941a655258e7a4a0c2cf55238f42209aa90c1650265547e0538186aa3b4bdc389551b8a42048426484e6aa3303d405d5517824654563c28790aa270e840c182cf013e0a4aa88c0ed0175543e33a873eaa1b0484181550b8ec21672a84c22326a5541e3628712a8271b3ca0955058a421672a81c64f0bc154063bb8788a9ff0bac1a554fd8dc61ceaa7dc8470b3953e6329931ea9ef0dec99454f586f6090415654f3914a225c39e873b0c561a5c38b54f18dc6534aa77c6f307da181aa76c1d50daa177aa75c38729d319d439e54e78d9e1c4aa72c6db0e59538e3178716a9c3093414954df849a0b22a6ec24d0c91536e1c587488bc30ee42f054d983de0caaa6bc3552219535698d8648a82b1b74a0a54d38e2e4bdc39d54d18b9e533e37986c0a99b12bc2159466a9971b742f7481f903e20aaa64c6d10e2d531e29184e4a98b05640a054c383de17c2a60c6f30c1152fe3688712855b02fc33b82aca97b1dc444654bb8ed61dfaa5cc08300fe152a2a2c4c90a8952de36293f6a96b191c14954b382be051aa58c22f04214d960bd817906ba4d92983c741260e4b3aa57c1690a9601f40dd54ad8e4643eaa55c541295306dc89754a782ce0d0aa52c4f92475528e3b08886a9430bbc193549f8de21d22a30c58928c1527608e8326a9374a6c42d4287850e1922a4cc15b0281525e321947ea85f1324a17549585d20d2aa49c581252552460f786650bed523e03c854aa91b0d8c399548b90821f82a44c4c909c9521e3758521290b1ceca41d2830b3952061aa8394a4eb0e1493a547f85de1b02a3ec6cf0a4251ee389937d911e167217ec821108221d427382fd0e0112a69be84a8a8f319343668716a8ef025c06e547584a24b9aa39c09110cd515e3719456a8e3078c14753f1885e4fc2a37c3d30a2551b6222946b912e51a63cf8182a8cf0fb424954658d9e1bac2909463a8a61672a30c37f2661) (q (ReplayFast.packedGroup 6 0x384c0df804d0476385470c82210076173c4dd82611bc24edc0a995e10f521eac1cd966b0f661a143a581fd1c4a314c16a953507fa1d9a67bc5cd0b9e174cb2d8fa9037a020403f816103ea18a4b2e8c12989f22f4440966506ce17342e985d10cd218346278e192cb63ea49e681bd2cbe39e4040807f02c21c8c0fa8de71cf60f3426f8e351ae1313e2e685cf1376183c1988c4c93770cc462748bd91020d941b385cd0b9e19a419792e11da63844aa08e2d117a33dc6cc8c4f0bb238844dd868d2c5f105cb3749bb8b9e1d2c6ce8379073e26ec3f648bd8cd20d9c97096652a8238b444083650b9a183c71788bd19e955062e685cf047a18a404083449da717342e9962e917b1d2caa083792ca91f4694d87d0910317342e78ed3117a1074b4188809ad317647104881910235a4b2cc7231c5d35a61b385cd0ba63b4c45e841d0a9601fc0fa816b2a4217441e688811c5a17347108de11c2238a49db85d92cb122f64408ed32cca0d9c2e685d3117a0204041841f082e0d140fa965f02661c8cb3f8e2d0df6386245eced32cca17342e785d1079a35a42968eab117a5a0e342966b0c5122f629683670b9a174cb4181f5117a1a2c76848bd9d9a390c2ec86450b9a19a434782910e463b1c2ae84e3117a3f946fa568386ce19a403f82e302661a3c6fa872309c63b1a6b4c88106ce59946b496852d0638b437d8367067a3862b41d6831da55a164408e26ad071a14b354d699c4e149c2e785cd0c5238b437d8e191ace0d140ae96809acf17342e78d690c1e359a440c66906ce3b4c44096650b9a173c2e985d125c24f340de808100fe056c0b081f50c52597c39183cd2d0259fc293852d1ad230ec6b3860f2cb959feb3f8eccad031ad435d8516acff17347558e431cf237d476385d905fe59662718c3c9da759941b385cd0b9e174c334965925c2596c7d493cd037a020403f816103ea18a476987232cbd3b4e32185cd0ba20f342368ed32cfe3aac7218ebf1bea3b1c22185d909c63462b3fc6fb1cf6166473a4ed39da63b0c2cc8eccacbf3b7476886fb1cfd5966334965f2cb217342e7868d0d260b8cb3ec4210c5159663919658acf7032c24b56798b9e174c10756599c525964712565f9c5e1c8c714965f1c4d59de2e685d3046e07d29fcc64f07724fe2b3aceb309c23b42b39ce2109c2389ab38c2e50d2559be2e685d107992206038807b01f203fc440566d85421f3ab35c07b00fe06f4717566988be599e20b83caaccb3f5439183670b9a174c3348e2f25c2596c7d48e7f037a01fc0b081f51bf23924b31c2ff18315986171823d0d1d597e2cc8e249fcb01047f2565d9c8e37dc17f8e7cacb701c403981bcacb3165471556578e463f5271ace350bb239ca970d2e102ce01c40de56558b9a173c67a8c4d1b32272c98b565381f21312a61c583161126fe0ba94c2936b16246a549ab8d6a190c35d85cf00a6014402b89bf0a3a126c4d589b5131958be11a81f4a98705c498253b79c32384417f8de09d973ae476584f91c194d3e0d5849aa5c33ea4ada52c985ba1a3a7f2c10d011e4c127eac6430d7615527d4c07b01f603d44404f8780f606f24e5c89f137749c4a7f49b58b064eda4d3c4212c5d24b63a5874291531b6439947f18dba530a3b6c41525c1016602580591f2517b63b685348bcb10242cb847b07ae1fc4253450f8c820b221a0c80310710c860e582f880b7057c285938880b3143c0278fd9125a142c7f089bb06423e1c02c8fd5074e270c36e85e50bda3fa202cc3211f0e26ec0278fd9125a142c7f08fe709de143c0268fb109c222a402c892300b626d42ea832d1f520bfc1a08fc080b7014c2cb8fa71fba056c07e8085259208ac7e082ff1f51016627084ef0012001402c805b05f61b6c09389a70f121e343fc883b077614d421e855f0b2215d47f243219376013c7ec892d0a163f84287804d1f624a1c190831b0dba3ea47e089c31faa272c7f492e184624d3a4e5c6fb0bb2272a4e1c3a7079926ee0278fd9125a142c7f08fe709de143c0268fb101060f9420a8411081e4acc1078fe91fba3f547d4802f0b2e17644da84e11f0e4a1cae986dd0b8226ea4dac00900b2016c29a83bf133b1fe441c492d809a3ec40278fd925c23fa4b298fe1125a0204041840f028a3f540858f8709c2268c37d83431f8124b6b298fe1009e3f640268fb125c23fa4496814502b605640ae8f871f821bec4d189b509c2137c2908fd51fca270c1d383c908be1702496c50f0062042c7c385ed0dba0f347ea84e11346267437d85d91f820c647d445ed8a1e01347d883411f821bec4d1892d09c20bfc7ea8fa90bda0f32b29c04f1fb2057c9c4c4130a8d143e0268fb1009e3f646ed850f02be142c20981450062045c30283f2915710d424b450f9f4e056c7f0804d1f62013c7ec80531bb6143c30186051fd2045c0a2814107ca068c7e99653294e3f041cd86fb1f6a22ac9c4450f809a3ec40278fd91bb65954018802f022a083c287808307e559560ad804d1f62013c7ec8ddb028a050428781a303963f4c1079653845a08bc7da839b1f81143e28785110d815946117820eac9f042c0ac8144ac9b070c0f8564b81ee219ab24c2f504b60d7ab23c161025d591630594390c0d590e2fb82370bdd590633183c50bed58fe32e963d897e03d423943c38cba) (ReplayFast.packedGroup 6 0x5dee37894daaa53085ca9443c3885a0f0a438c66f10e1581632c9604818b038406255278466549a2fec6e90bf921ae0a6886a90d31ba443448538082214ab5dc08d2d75016602480589387103c4e153b781da4edabbcc4192cdd5dde3778748a9231b74a485441881e51029f4c41127d14ba620792e8a5bb010c96e577581a60b32bb9c6ef2c895d06179974086031b2c18055a7ab4e116c14857718e964ab29cbc155272d5dbe1ba93a72d69538616e94e0aedb4a6c1a8542b8c4a50aabb5c6ad125953961b394e4aed35b8c30357678c5618bcaaf576588ca1a4abb1c4210a955d862179256a6ef08e49bb575f846607c2baec50d0289043e0b1810eae6b1664b9a431b81f202ea087c31b021d0d061a08534ad3307c4a6581f2a7db03c406c969927d95d6e12c93ecaeb3180c1f855538836554ababc5e903e95d562cb847f094d5d4e32f8690aea303dcb8d574f81e250a2ba6c64709355d2e07e81bcae9303f49e6574781e60362955c23b25555d1604e809b0c915d0e0c4817cadf703e4b7d574185e200d2b9fc03303e51de60e18778ae7b03cc262573b88565ce632e8648ae6f05e401a538582b64e12b9ac40309ba110c4cec99d07755cce32e842b278e0ad615a80f1110552262b29488ae631094226572f8a5a156c38086a109c95cb620883f0ae5705840d95729885e199c2aa86b10e6522a633088a8ae4f229c39e572589aa1552237c46f08e6198c4e1572381de5002b90c1612af95c7e016803102f95c7607a971b811e219a920cf5902fe40f291cc6c52c31345e68b8a670aca292268bc56b0ad2345a7efcfdf248211f491c5719a4ba4c0a417c3d50c1e20bab68c403074a11ecb685583829a560ab8bd353107214e2b8ac4992dc64b6c24b571387925b8c1d48492ae2319642f856dd86725b7409b570f8c120fcab86c44702fe5c260449708ae1716dc0de4f8780fe3e1ab84c0e101555c1e33185f0ae0b09d43244015802a0762b81c07f00f606cab80c1bf03f95bfe23380b4adfb104c04256fb88c602d2b7cc78f02755a2607c9688852f16a40b4854a851b0a343208296adef13bc09d56f582765bceae283daaddb0464b7656f182d25ae2b77c19d2bb926764ce8534addb046c36056eb88360f32b74c41507e55b9e07a846901695b9607a80b4adc70e9c20783c8adc3118c26256df847a0212b6ec7db0f2d5b6e0cd8146adb3022407080c2adaf104c1f756d582260512b69c08d01da02d2b68c4fd07ad5b3eab38389276d5b3611b92bcad970434b4f41c7838e0be218cc01900420212087c10f02590c2618c83090d815b2622580aaad8f08f4314412b862604aa049c09101261922b62c5e9079555e620d9578ad870aa4060564d84565932b60c07b010602dc01683c8ad7f06aca1456bd8112111405656718cbe59c2b5dc0ed10cd5ae601f80f501095ade1fd83a507ae0eec3de8800ad6b0dd443656b38d8a4bbaac5c3672b155ac61d583cead5f19649d6534fa69e1d1ab56c4910c910ad615a8648ad5713e409c56a984ca02b2b53c4150c064a72b52c1bf0f721ec40eb82d103f908063dc8200aa1300ec0a8804b081a5422b51c15509be4e5e09293970a695a862d787230ea55a7e0b2812c8a8701f42a1569daa2a0492b4dc65d08e95a6604b82b501b14aae07f92aaad2f00f42029352aaef105cabb431b863604aab4ac6db0db207d2b46c28f052a03dc05a568b812a4c12b43c14d020a04dab41d6831d62100c7614e51ad0e3944723566581da023406a4881808600fc14a4573acca19a435788810e5a15cc39985a72d1a191435e968b2d260c9caad829501ee4f3470f555b8b9a174caad569382ca152ab45c6690d5e220439985732d161cb2b48c12d064d5a2e2d3968aab5f0204ad74cf7ab2614722b9c66911021abc3998cf70b9a17441e783cd0ae65a2e03e80812d15595e2e685d12cad564e0ac9592ad1f03ec0b081bc9bd70e3c3a44cf7ad1a599433486af11021cb435e85cd0ba61d4434382e305ca387c0de8161064e07d473786bd0d5e0c9c2e68deb19ee390c7668eab0bb2305267bcc190df633dc2968c0e9bd737ac17f8e38ad1b19a435788810e5a1ccc32282932d1a387c2d7816101ea06f2b46c6690c8a220414796650d5e1af42e685d3064e07d403d807f0d5e1cb43a8968b837a387aa97c5cf0b9a08f4a9786288bcb0e942f2568988ca02d2aa2c33d2a8a0d0ab43c223043a38c2b42c03d007638f2b41c40b080e3aa2b3fc4652ce703e4ab9566b82c655f2b32c6691102191435787330e5a599470f557f8ed61d9c3ba87852afd59960b385af037a03ec07a8292acaf11a41e74d6789c2359c6b55655804201a405a4de78d6a1aec2898643092637847128e231c4e59cc6f38e2aabc3058caa0c23906854ede04680d8a5c3389c71585971c493ea60b584130a9537c63ca81389bbf37c427c8dde9cf721543f1834e9cf301ec03c83449c6b020404183449bcf11ec2798d429103220435786692cae50126ccc1a3036535c60b0813298a71e7c3f24c4f82724e6c29a45e589e617924ddc10d026122f6070935291030d9c32185cd0b9e19a444088bd189e33dc71689bb0c52108420f841b1c4e38947108e2f0e4638a4236844309ba345a4ddc36700fe04cc33483672cca220445e8c4f19ee38b4b3b8e110462)))) (q (q (ReplayFast.packedGroup 6 0x61e463f48c78e9e28c2058c74f2ffa1b3c32f9895097a15b4217977d08da0ed497f80b12fae0cc42b48c4b0e261324291889310421392058d7fd0e9e05dc36780b10ad21c4c44c8763310102c6c4a856d0cbe12f4217846d2efa11cc05781770162035424b944127721d3c53d89ed30d2298c463858527894bfec4a856d27721d3ca3a88c706c215b421797fd0ad23a4c97f48c7918e5e8ac4ac74f2ffa197ca8997c3312222643b19894b05b312c090982cb12b05dcc405893867a4682c47c565311d6246367871324ce623e2b48a52aa270944367947506c20dcc14a982b03a2623c2b48713112e22643cf87632a25623e3678a53151615943299479273a1782c46c89310825f4ac18c65528b60b4412098311129622ea2d926716e5216694283b910b14a2632c8691251217c2c44c523113a621ec3084e4b10b1834348588383c60a42c3ec42b0cba124c9e389c330fa11c2c40d7bd073d61fe04f8182b0fb02bc05880d4b0f70cc460347878f0e205ac3cc24105a2600ac3bc0930171532e32c94cab0eb0b3c3485873881a5c5ac38d7410d8161bea488cbab0db178465d586b8c6e1a9c1a844f589ea21d2c34c9ed06f627fac33c5d9077961961ca9106b0c70ee4b9858618c1a0ed42f7585f851a0a4c0e886650bc23152c2ec4af2675616e2128854b0b3615c389530f8ca619dc9875857911a4a6cc1f585580aa015c30558538c8e0a423dbc1fd0f6e1e52106c0830419614619897d2855b0dec156584f8de2565ac26c5650ad228cac25d84b0b5e16ac893584ba48a16dc89958498736441aa8bd517026d611e01c803d09d561161b99776b05b5f0c19e982c802f1ee400b5843adda05f2c20c435267160fe1ba8245069950ae36e942ab07b1384896583b866260e23ddc4e5104a1eea44ec6c911395f4e36497d2a98f1324a63583985d65432c1bc19f036560d621784752f9e11b244ec6e7113960ce79c84431e6d60c63e28268b05f5e5c94f53a7a74e57e23e3c26903061e7c3e3582d9376408ac15c1ef302e00b4b465829849a537ac13c3030fc14cfe9f8817502e24cfabc7c2f12f1d60963778608b047148c2735821847e2152be2c9bb20310c0e3648302a36b10641e4501da36a4074be2578f849e5e3abf5c42b2fd5569e12683a90cd609342e6949103de569a1d4c5cd0cca52441d49816b03f0954c0ec209039d606e021803f05196056ae398150be16066938834cb02f52443f8981588360f22c09c42b08e56046938885aa9b31b74a6c580fa37e111479e52c38cba4b0ac06c79b0305602eb7185f2b01339e495f58078f3e0612c02c37b0741600e053865704d1600603f807905cd5ffe14a81e326164d92bfec74f0ea2331abfdc65710a9417611c82e69f3b3e740c6905caff341840c68fa0afef3e6482c818d21f55fd60bf90f8a36b5f1426f84e323695fce7d19063031a44ca80ed01d09ba4082bf8d0eb20ae06347cb57ef9fd640040c68f7aafdb3c7c76f818d1dfd51d61b09474af6b5ed466157eb895e125a93ec6dd24f95fa62a385baafcf1df406257e5812602d214ad68d011e0a521d4c3a90c915f8e07b80baafc30ea41e7527d8cc617bc93e85f0af73079c01a5643ac865ee41e457df87520f221c4c3892f4d5f7621186489037019c40d84a68beb17c42fa840f074e198c1e457db80fa5f6604081b2afaf286c1988a94afab2a5453d97d38dce148c38057c3af863312be8c05707d600d2be7c0f92e355f3607d81b2af97439c1cd90d4af9308240e796010c115f1e04e808f08e55f168e1902309c246dabe1c3311839537e14996d329bd5f06029805103594d7e162935f05995efe97293930a395ef6572837b177d5ee6b21808308365ee2bddc3c708e6151c43380f50b755ee60f885f0af6f148c8e157b58662306abd9c343065149f60f3927cac8717dcb2181f0af631b8c3758d6aa6830dfc2c39340af5f197421593c709265aec4e18470af5b10ac32e93c72d7611cab48c08f01714a361779691021a4a34aac8326ad230bbcaf681f300fe08d4b4857ab8cbe1a4a155c69105561822af8c6ad2be151c61279470af53317c1bc8c9caf4f095c973410b8216050abd2d621028e056419357a3885e19749b257a1a77e223494d925d0d9a1934a1f834d0d4618d497e579f859e1a522efc64d0d9a177abcec43526c95e6e37186c50fda1fac3ae925d2a9a4bbabccc43b00695e5e26984390aa95e5621792feaf27010c03a804100e60d0c1915545aa8a0c92bc8c03500ae5dcabc7c1e3039d5e3632e842f27e21aec324578b8cbe5e26128828e9cf71c2c73d578783aa57e43e88300af0b0b4412093dcaedb223431a976caf070934bc0c65f0c915dfe32f8435259d5df626693f08e5f15bc398863f0e5d5d76015824f2d194d9e334825126cd4e462609390aeab563c9b4886cabf30bacafc499d880a2672b52c2212d495b760a796dcabd71b54af5547d8ab651f2a43c579290d0ebe02b83aeaac31024baa54898d9e522291cc6e32471531608594c48c6318c4ab0538580a64e12b94c5712e515aa607396a8ad570544b5556bd81ca5af2b30c65f2cc155a60709568abc70584af155cf847a573aaebc1512bad507e372941eaeb3057cbae5757882a5d62b67c2372ead118620f84608bcf08dc2f340ed81da5b3ab62c41b2d89) (q (ReplayFast.packedGroup 6 0x32c42b8958b16aa090c92b8c9f069a1f9c45393032f5a3212124c3790dc610f436498bd0ad25e6c446889724ba4a6c3cf92fd049219d43398adb176a2c8c64258c589621a42355c7090d55630e16d8cb2b1431c2c93898a0a98719d497e4b2389624ce24dac9b50b0e530a4dac9b516456306198839eb17f57a444658bd8ad21c4a576c23f06992aeec5a837f15d918c61bf8aba86070de4371870906620bac318830331771f84c5d46ab8c621aac43a87e731772284b0446318c6e18c2c5cc12120992aee1be8abab16f06b404a80d8b16b0de41bb8b30b16719d41be951d25f962c68fa91e309c240d2c57c655288962b604480e1015962ae2a585170a2a133c1f858a9ae664f0ac52c6732889628e64f8e778e165eec19e86c90992148c37397d31cee21fc43982eb182561f62918c9eb0770db48d25787ae8a610aa4ec6f10e894be68e3902709c246ea53ec52317090b6e16d8a7d27de42de356874294fb29f46584d838db64fba675c4bb079931166228d832f0e2e125d3d83b0fa253fa565d83f29fe2e9a53ec2db268a150453e8acb19d6148c76892c30a8247d41ac8c6299d74d145918ceb184f0e343a34acb85b64d1438692f9144e42dc3a14a7d85b64d142a08189036e327c291913091bb47ec7e6818d21191f36258987c85b71d2c65886c9085e237416d87cd25f229f42b48713112621045658177184d4be63648a270ad21c4c44987d3108260ec62297bb2fa50b6e46e842f0e9619743648189036e0b6ca4e8a7d0ad21c4c4498841184e0cf4bdd90df1c324b3c1b84a7d942a29c451d83312fa621fc3ae9277277e27e497c8a7ca93b15040c481b70d920d1c1b6949d0ad21c4c87b88930a461f4cc52549d8d922854538833109921b9cbe998a310fd237646e949d18c661460bb8adaa93b1b243e688dd144e15a4389888d25361d2c56d90b70e920e3cc1f8bb4a16f0d1c36485690e26225c3cf888d25361ab435c86b5307e61445da832f258a06041b7949c91bb1f343a5843d0d9206240db8a270ad21c4c449888d112e2264410884125361e7c3b1824911ba42dc4a6894b2f4542de2a087490d6a4b0c1ac8c9f11bf148c87b48dd8a821b2467584c90a46227471390f709ca4b0c1b783b5292209cc67a85d9216d09261bb8183073e0e8419a82488f9b10bc36492570de2155c3a482db0e26223494d87cd11ba627463148dd91ba237cbd18aec8f9b60fc56d983517690b6e21786f10e920dcc92b85570cba10f436481892b86289c389888d112e226494d879f0ec6060c1cf83a1066a092463193df06aa387a124c0e7313660fc42d824905b61f3405658a786b21922bd6c4b12f596296c1d8c44b14749c438582eb06ee6286c358872b13f187c348585191262104be98c9e95972b2cc288b22b13b1bc49904c2799d66144613589b86ee0d32c4cc65d0962604a99dc4b12675625e258842b08e1625620b83d0af8b0d9419e97c4aa2f04140a69516a817502c09c5893aa6256d2c48c8470b45622e0b481baa8330e2ca0c54dd8cd215cca6e5881a3a24754c36c41907a14a8e9519730b0bf0dd4198959f2d694e0e3ab814d270560d63788deab05b1b6433085f6affb011402185f6af735ee4c0a57d78de2144abddc33118255086364882110821c14380860d0d424e042f745fb9c6a5082058c0b10e9e3312058c74f2ffa02c42fd977d0ada197425e842f08da11ccbeb97972f8e5d44b8d869100f25eecb7557d78ada197425e842f08da5e5cbeb82dd258a5d4cc11c5cd2dd55f5e25e856d0cba10bc23683b50d9e5f5c449888d10424a6c5188569298e5df4c1f8bf8afaf1b3c3898569146117ee3a785fb18fd5f562649822aa270744191550d9e2a43d422290f2a8df1bec87e45fbaffa17ec3a79891112e1e7cbfe874f311e544c51845fb8bf65434bfe80b10e9e624444a8857305917eebea950d05ba197cbfe86530e9e02c4c48888d2536224c4208821112a218442b988f0d9e0d34a1f86350d521a8c42c97d70b4e16ac2a8854f0d225e0c30685cf0b9a1ad444e8da31b1a51bc2fd57d7affa1b3c3a7988f0162624444a885711262084bea86a910b20cc4a86824d05ba194c44b879f068e1c34bcb97d7306a569c65d583586da61fcc2f57d79516605cbeb57d5aa1a5ff4058874f3122225442b97d5305b0b74126865f0ca60d1c367870d06e64dd4a6f96d306da0a44ad381d130d95f5644c8763073d5436bfe874f01626244446929b307e2efa058c74f18da02c412b950d2faa12f432e856d085e60d496184730ba21734b7597510d215f56a86874f2ffa623c46386cf3116225c3cf8c7f2a2749645af550d8162197c16e950d097a15b421792c52ea611b497c85d12dd5543605882dd0cbe1d3cbfe86cf311e544cc4888930fa62104bea97c3305a16acba9860d0dfe3074351950cb05b5f4cc40982cafab5ff43a7865f2a2662444498841311e02c412b82dd27ca4ec436797d72faa62040bd81790aa24c14bc1588184ae0b749f293b10cbe49ec92b989302ee05ec985835526ea4d7cb6981c3052161a625e865d277315b4ac340b18e9e31b43a797fd0d9e02c49dc84bd0cba15b4217977d306a11cc1da809f30d215a438988931042531c5c5983117f161a64ff983113f94ee63a780b12ffa1b3cc4588950f8a231c97fcb5f177e) (ReplayFast.packedGroup 6 0x29fc2ba80b92f2e605c64f84c90a46311251dc2490aea02e4bcb981718ea32c412486f10e920dcc53f86c90e26194ca1f889511262264354885710421d8c6558859073d27e61bc8cb292e734c46948d2f199e342c371864d06f262924a5c37924dd23c68fa91fd0df646922f0c64f0bc1163632384390876220401a40b996aa23c42c697bb067a02e41b4817711e706dc87748f18b1a5eec19e80b906e209243918a2718ea029c2b396911e791fa6b188cb28e430c6cbf186928b1b02e4124858d06c615d439087350ea61fa42a08a71193e148c9278d170ace34ba3f4c58d0e426144371824901720d8c2ba86c924f61fa45b68b8f16ee194cc5247e98b1a092405c83630aea1b2439086e324f66144658951319091c8612480b90b1a0d8c2ba87210fd205dc5c247e9944e1504124857518ea29fc3f44721849202e42c683630aea05dc39088f10ea65ee2390c72116a923c626686f1292e495a390c249017216341b186c90d5a32cc63a94db3041163605c836f0db6163439088f10e521c8c5138c6316aa0de42a08249048631d4c3e8657014e39dc7b880bb2fc64f0464248f196aa15041248a2718ea159c3f4c0a730fa5a447b64721949202e41b787210e462d545138541049232cc63a8c9f2b5a029c2918bb51ee20b44bf1918e8e4302e41b7824918ea289c64f8b550a82159c291924f014e02e439085410492327c2918ec730ee3db22c6c0b906de1b6c524858d0e521c8c63182490fd22d541bc8c750486195c73b8a27014e1cd44a5894d190a10d4b48817102ea26fc7ad86490726554412a92972e991fa69a28cb28b1b02e41b786db1492092493d92572f2e5a440b881750c7e163447887e912e6333c5b28cfb0ace029c67a83cf07723d7a3f4c2492d222d541bc84ef031209241218c750ace195c0538e771ee629f42c5c7e90b1523c651d837913f1163605c836f0db6292492b864302ea5e5c266824918ea289c631858d11e223cc5c8974115771bc4360458d8ace0924b4884ef0312029c7b98abb0fd2163255dc2492d2202e41b78a7d15b632ca53ec1891eae216c0d487e51e161e7c4358184949302e41b78abb14fa1c8c5244a7db19206dc51385410492296489880a714f92966b488f20949363240db80b906de289c2b397b729bd27e651d89f9149233f452c4abb836e02e41b798430e464d1455d83952219610e0db8249144e31d42b38a8329bf2aecc324a838de2495c321843b308529c62a08575150629c468b94de970b15040db824917095ee60db85751b42345c89a569fa516030a5c2cb6d13f25a7c5c257b78cb61d2c395569f8a46159c896561da6d2216aa89c673315d21de19886e310ed33f612186571ced2aeec5a8abb19f949b62a08c9f14fe5eda67dd7fd2f71311612486c918ea32ac1dc84e51962208444993f489af105c24940b989ae09240bd80b902ee2d541248a27036e496c63a42ad8f960ab253fcd171a5e159c54149ab814e148c7a444d798c62d5462283790e6a090c12484d718ea195c73b854130fa47545138c85014e55447a484db863622aa26bcc450606304c67d8c450e6a1b6c1bc82430d92092463a86571cee1b8c32d84d7072a26ac26d83929357133426c8a7f2f261b044d589be94ff147c12183790dc60ba417998bb06a25a7c42087e30e021f141978a272a2649b226dc735072a1ad4bc98c852aa210d49a4849b2c3a5d140b88255252d136626681a90a2d135e26683791d06136437997690d82135c17482f30a3e5a7c355988109b640a226cc3792d22216c7a187e7014e229c98b8a7e89af475474186c105d21aac26b84d923a240a4b7195930a31633605398cb9d1e633abb8c04300820caab0ec0570936263273bc673084a558a67dcc450e6a1d4c73b8249199e33ec2b298ca9cef31141bc82492c3a31d2622d8cd196631146318adb86ee0dd456d8bb5189b1d2cad64c4598c6092463a874b2ee231349a282fb0a8239dc62258cfb0ee3d22626c74b18994e9e19893a6b19b6324c678373319a527c65958cd8a8209246588c9f0aca6332c68d85727e9633ec648c632c3b633c6584135826a5872c67c6c90aca4fd4446949b16a96336291857523e1178619783b90d9220fc41085e1250a074437d8323023a13b2c65c57523f1042e0ac810ab193092463a58c386fa530ac1dc33d2f76472aa7ac2d129e960866588bb5144e029cc1855ff8cb61cca9f9c80d10ae1714327982127e53136956865b2bfe1cb48f186db07723132bb4c61f2ed217bab0ac0d30595203e32783b90cb60b74a6e824d0846563414981d1013e203c2f055ffabfe0f4420b868ca9bf148c927504da09a493c270922c85b7093432f82dd29bd0926c6186e32c2a60ec217866704925eec19e82db31920d94c28894b129a2d5443b8bb5267a4d9473858c9885e199c7378177267a61441cc9198b077630c1248c130606318ab0ac249067a5eec16d8753234a630cb0a8249067a5eec16d875302ee2b6c1bf835523615856124833d2f760b6c3a9983a964715048e3424984922c8c12498c32c2a61461bf9850ac2b0b6c3a9842f049258545aa866b06c251d474e8177318f4cf41cc5615944e10bcc6186e304921b2432e8cb10ad21954c57870f0cea32b45da85cf26792c8e33386db06c65852124cc6331860de42178a270492))) (q (ReplayFast.packedGroup 6 0x5582c4fc659313d631e37598c6aa071b4ca8149738d9e25cac4bc65d312d4a163699284a9db1944a76536786ca4d9aae7c5b52c694db602895ce8e9b1d349b645e3809a178a17ec6cb05f9649e5fb8c0307aa2f92c92c3b91eb9648e32799049e3f44cc800817f1e3d4db62b7936d216e1caa9b6c63f26da1d0aad3c2dd2b4d07fe10a81feb243107426249ef848a27bac8fc6ef0c0d602e21786673015647625e8692b2375aec9359896b23312c42495917846e0c8a2fac7790be964560e4821290e71de430447718a5a1b244398770b207013c0258504affb640ca3c46618cc25ff2c82c3b93209644ea4592a8b223270c303590f8c3e17cac86c4dd208d642e03c84c4909b183c937884d2551640e3079902b213133421a927b2c361694a33548f80fa523ac83c0d309354a8e21292a2b20b127cb985903a84e4aa2c43c52d0d9220844209886b2031d3c9a247718ee221fc40e9887b10e4aa2c7fd76b0e5950f6a1e8712b19f1bccc6758dbb1b649b2c7ec2dd2ea563ee32d98f98ea21cc2c7bc3a707954b2632f92c8b1eb127434852978ce64a5ac79c5cf258963c62bc9454b1df15f494956138d2211b43069612959721fc43e875d24ba2b2a627c151189d63b6b698496ad9f070cb67585b8ca6616ac75c5c50c9e63a63858675048a2152c73c1e32eb9639642098bab1c715f499858e187d24a7aaf3c6730afa579ac6fc547084258a2c6ec053027a4e42a72c66929c9636e1f694e2b1b34bf498b86731abd635e12682dd0589032620f937501921312c6ac52d017149a62be9268abf7196cafd58d3868e0da2c67c3ed0a39632624e9730b18f19cc2c1873eb16b12dc2df58778cea61dac55c6f3099a0fb4c51c1a90a3962262b69864b1030934163587d8c7e1a3aa34d4690fc909f6136827d0c9161de3398be4b0cb12f42df5861a61a3f423ddc5c507721eeac28c55724f629842b38d10a893581ca248512b077198c984983b00695da626686f3299e5da428958438dba3d7a7e8c0bf0b123f42c1dc3c508d93d7e3648f5eb0574e7cc5e582984a20b9a67dc6590dba33ea7a2c0a71e896086bb39444a99f173ca67580b8ae24d1e9a3872aaff71bcc30f8606829317143278854822b04540a457d58cbe1a3abe2c35126d21c5abded7d10c155ee636497d4abdb0bbc195810d2bd95ebe2e294bd28f15e7e1f383b2af331de4c05576985e25d561f5929ea99f1334a67568d88221312b04c02f02f9557e32d86d92ed149b6266926caa9b4fd4a89d2f72605538e37984cd0a3a144c30394df827a5d8aa4bd2710eba538c1a84c518cb23142a26c41f098950fe33998bea82f09146225413a5660b129f9c2432a764da41a853c58e16090c94b53c1885e15c492b5297884a5fea937c6c9282d49b637983ed2c36565428e5009846208427b6c4b12f5d3d7e26498889eaf023cb724d319082208436484ed30c21bf2697c42527e51f46175824303aa0d3c3e883049a53029c1dc865110ae20343e2928508a6600c306849d2f3d345e0ea90089a170e0c67ac675048a557a667d74502f932169e3857498a3187c3474c458cee10944324b91ac3a504a5c7c0d303592e1693d87cd0ae92dde2b494be96db19642f74b658cbe0a4256dc8931042139a565d54d0e2d29fe291921094930f141d94a3baf2e5e642aa49f9a4ba4a6cb0448798ce6162439b47e9a9de5124b0d46318cbe0a4a2f3c60f29d914069cf871287531b9c29184c9105a2104280944d1139092617594bd2b1d02e61d497bb067a1fa44fc85e701720d942b98669049221e40bb83650732466431897bc90f35dfc128933d05ba292421d978b052603b443c82c701f24acc196861f2ea527e63f48753075209242ba8a7f30751fa61d485e7017227e4bdd87e9144e0484be249f993f20ea4bdd833d049215d493649f98bce0ea412486f10e920cf4bdd857514fe0d548d045e798c6179c2a083a93145179e2f38c6292e715949fa45e78bce1fa41818cb28fd30ea460945e78de224b42f3897307521b24c6487e91962194cbaa8bb48fd331442b287e88bcf1bc449680b9306a1bc41d497bb067a09241b682dd0cbe09347378293051e4d24ab382c72566070c19697690bce181cba984112ca51fa662893f5111a4a6c56543a981720ea436d86690ae6562c1b3872d0fd251d40bb854f0aa251fc3a098c68fd3318c51d89f9075202e41b3866914761fa42a0958b0aae09243648c75193e148c8ea8393049a203cc158caa94770ea436d80b906ce19a4b0747e998c61fa41d480b904921b2451d4a7dadc61452524c2dd305128ee4fc86db06ce19a4396958b0aae32cc63a8a3b149232ac1dc864f101e0e4c5da988123a2091428f96e307a239dc28a8417190a29c60d38498949332cca4887f1302e07bcc1596e30c1a1a14343861f08720934249828d190a32b41c996d3278a54d42418fc2947706dc1ca90f092e70dcca4f47e987521cd43f443a9817209241d483610aea29fc4b98541193e148c8f849738aea0d84bc989730ea647e24b9d27b02f20d84177817b04a2506437892572f2e18fcb4681e326165e44037805300d662aa1d4c2490aea29fc51d875307521504c3e924e8753318c124857524f628ec3a98a7f01721b244fc921507260934bcb83a9079e25cc91683b9195528ee6318a3b0492) (q (ReplayFast.packedGroup 6 0x1ebc3ec54cd86f25e82987c0a71ec92ff61c28ae097ab05dc65e8a2d18d21ce41a78bbb048663cc5ad4b41877248aa55ec6db1985292e2b18a6a94134fc454049fb8ad64c3a4f3c6db0d6224324a7c5650ad2293a486c57524f124262b29285273a1c5a30bd857277d18563ae93be85af1b7416b8cb6867f60fc9b496b285af1b7464a82d70c2a185a16bc33f32f60b5c05c894f28c51856cbd833f05ae02e433a86e333060df419f42d7b0b2223492e833f0dc6630c4f3833f0dba0b5c1bf8379157a05dc5e442d7b2f61b744f38a4b168219545048569121a2424c2c888d24ba224c42088950f8a20342c8833f0dc6185497e86350c6619cc4fd8f6d0fd22f545f980a730062274be9844f05b20b5c19b840b2741292e36e8a4b14511fa636186b10fd1292ec2c888d253649744f3833f0dc665ec36e8bfd0cea1ce497e8a4b06e651d25fec6e30dba1abc5fe8bc928ea0dcc97e86732efe2f825fec37925fa2aa631a834c9497630c5e449fbb1862f824f3d97b0dba2ff44f389730d861abc4fd98bd2f2a292a4f3c6dd0c2a0cfc5fe889313ce1ab4c848aa91942161c1d44aa982ee2b724f3c6dd32f60cfc5fe888d24ba1b8ccc7867325fa0dcc4f38aa897fb0cfc37186dd299a321c3399859111a49745fe92fcb0b365ec36e86b112e64fc463b5555a606160c1d488a0a99b65ec19f86150dba53346509555112622844b9934118ee617456e55558a461ab4c2a86e30d8621041d486fd0b0e25443068add0c12181c10498e0a99b0cfc371997b0c2a1b7436186b1299a586ca778c770a3e1834b128972867f1854aaa833f2fff02e4058945c867f1b0c36e997b2ffe0cfc296855b0e26225c3b08add190e60162bf859c95f753bc3429466867f5ffc57d95550c2a65ec36e8c6515ba5ddc1b986ad24da32842bd83a90fc2224c19f57ff8c2a5554bbb838f300a65ec2ad86c30dba5ffac02cafb0dba3192bffd859176d34cea77961b29be633a57dd5550d5a536c296997b0ab61b7457d8d3329ee2eda6d1c35d2ffd2e4eb0e953a96cf19f432446158c2a65ec36e86b11b4602e45b386e3300a630c44f875d12e62e4ac02c61516ce1b8ccbd86c30ad262ca39cc675048a0e0c39c992c96cf1b745b38cba9b472d9c6d195558dba32ea6d1c6dd32f618545b38da30ce20df4372998332f5368e2ad86c31b461b8cc59551d807200f42764cd187ce14725c9d3f114952d9e39a90b7016202e4cbd861516ce0dd4122939f2aad2d9e39a90b7016202e4296997b0ab6185436e86c319a20dec9948d3318ce2d9c372865f0a5a156c3898893112e226442087610ec64aa42d18b93300934cecbd86dd0d861abc38988970ec216742bf8c872efe2d5a67fd42712e5334636e8afb18c92e4e306849d30e92bee36e86ad26422b72543c41f0c51254e32e933c8c2b1b7430a80b912a61ab465d8a3d81621d0a4a9c95306e665ec36e8a290d8615a465a951d262d254e30b997b0c2a02e436e86c315f655544a9947513f6223444b925d0f3e4c5c5438b930ad2095cbc692591a6527ee389953b0ad227ea4a9c6c30d5e33fc51e85690e1e194c32a895319a15556cbd86dd2aaa227c3ae953b325a25cc3578a4b258a27eaaaac6e30d864c5c97e863530562a1a57dcafb13cf65ec2b486dd13ce0de451e49e786fe05dc4f34afbb2f6185405c86dd33165554554d47502ee1b8c3618713111a497443c88970f3e1ac44f38aa927e2496457d598bb316663e36e8c86b3170dfc30b8615331602e2cc6c4b73081662e21a86dd096e4ce456e55558dba2ff61bc8c648c2f1b745db4615b2f61b7430a861717fa3004372866d330a2f24a31858102ee2af230bc6152aaa185acc4c5412421661e2c09484b30b0de4cc1d2fd33034bdcaab55558d8665ec2ad86e50dba32ec336894f2a3a1cda4a9d2c516cd253e2be85810af2164436e86db15ba321c650927b01a6321230bc6dd1969185636e8cb50d8665ec29686e50dba1ab4aaa8893111a225c44c884125361d843b192a90e02185430b8bb70a5a156c19b94db18ca1d244a7895306e6168c1d080eb10b61f3aaaac6c32aaa65ea5c2d27b0aea2e147b6597faf4615d2cbed8c324e660fa3a2c38d0e8965ee36d86dd1971098e1318450a877127c212943aa90b0dfca4254638ab61b3c29686e328c565e604a93feb2ef124ccbac41307e554162bd9504a52715fc9495973836e15fc8995971866265b2cb7c6cd0e2e223c2cf596d86fe497ca7e5501aa02560ab6fc41f2dbd65ae19886cb0dfd65a621a9906a823159ca0859678a4e498acb2c7430d6e4fc2cb1c75d28f165863718736b2bf196c395595d84aa4d22cadd2f712e5656692e98c2b2af034c21a929f07ce126aca9d95318b9655634886950cb61d4a158c22d03920ac41055953a9de3182ca8c49708665ba2520c37f148156e63c987b52b71653e04480c0b29b09fcba8594b8a9e1b02ca4c9c32401651e21e96e2b28b1064022805101e24ddaca1d18f202e13848c359418cba1a44347993f897a1d4ac9ecf1302fe3fca3e1c0a70cae1f0ac9dc0b1017164e60588752b26f10ac258846cb26b165c8ce593387324b9ac98c3e90de94d36258934cb25f177c9ce9478ac2711ccba89612b23b1974c8e45e78ca2179ac96c6cf317964ae2039866b25312dc24b556181ca) (ReplayFast.packedGroup 6 0x5e4c5ea835d2586261c5b48b7097ab51d45ae4a81826a1f7437182d717aa15a4540873b17f70dfc4ed4bd58d860b5c09a87dd0dc6193441f86af28f2534c44a888d06e60dfc1be880d24ba2ac4568873704ae51d431992c313b62a749ad8ad2971b5df44ef4b8587ce124a5b4c65f1b4520fe09a86e305ae20fc577d3bf111a49741bc873a907f04d41a381970fba02e439a82d70dba1b6c356837915de20fc420839516d2329c44e860f16f30ea465f4b69aefa31f41dc928524de48043069911197d2cb635886ad0a252bbe1bc88a129f92afe02593a0957b10d4c944a4b884a63aa3eec6db0fba326a4e0c2d12bdd1f763ee89c115ad1f762ab813505ae193437186c30d621f74b0c92790ce62c123eec2d71502515c09a4197826a1b8c16b81970fba0dfc540873a8fbb1f743ac49c1826a1b8c16b86c30c9a25ee1bf94d28fbb065c09a86e30a5a52142ae855b0db628ba3acc6db1935066636d8ae2832f1b6c571813528c62b5a09ac2d7157a06640cb8a2d0ac651e4446925d253604d43ac89c1033228b455e8197026a49d436182d70c9a1f743ac8abf0b221b7436d86af0afa15e45878b27332249ea3acc97b157a0b5c3268199145a158c0cb9479111a4a6c92e8c99191619cc2be87590e6e4d843518bd492f71b0c09a8abd05ae19340cc81970db616443ee86b10c722eea09ac1970332164436e86db0d621abc3568a4b0b0215f42bc813515de25ec4bc8cdf19de6174486851d25863db404d8171138b0f9c9b5413582ee06640cb8a4b0af215f42c08abd145a158c2c881350db61abc4e28b0f32f62c9a525ca4b18d205dc57049c58b222712525cc69157a06640cb8a2d0ac60b5ca3c888d24ba53ac0c48591026a1b6c3578bbb138b095c3a981b7226a4b0c2ba49c197fa263a3acc895101a641463d463981a66162265c37d29d1114e2c094ea84d3193438c411f88a609a420580eb09564e8440b87590996047c27542638c72098a4a7c0f72ae5092e4a78a6b0ad6346a0cccabd138a066416b864d0b8a0bec36186b11382339467c8a3f0ad262f444a888d1132215c92e876314960ee4a819285165a2bbc1258cdf086a12dc5bc933919de2f2c37598c28497088c0e8880d0e0e19cc212985b08a208fc0e0808b013e029c0eb8b690f52197c148824b059e0df41d04b79896e6424c208c6717960df43874b2d86fe51849a0931719be33bcc848c6694974fc466949c1945a292c55e89c505ae1934361856b277e223492e89c11ae62cb40bb8b1c965b0dfca3093410e1e35146b599091af1270655e82d7277e22544068857149615ac21e81350c9a1b6c36183b92a06074414a8b2d0ea627045c64b2d949610f455e82d7138a4efc44a88572a06074414a86c30c9a225c3cf888d24ba15ac0bb925915560dfca3093410e1e2de45c399091729292e63d8abd05ae292c540c615113d292e32e86af085e4cf435889c50dba1b6c9f88bfb06fa630c3758d8502ee63849ef8b2d30c2355a504c37d06fe2afa4e2c199026a0b5c55e864d0d8635fc6cf80b11a0a2a542b48717112e1e7c4e28d3f0cba12f4217856d30fe11ca4e2c2d7157a193409a8d7f0ad21b0c38b8895101a215c21e83b92a06074414a8b9b138334a405392a4852b094414a499381d24e824c7c73d0e7618d4aa442ad89c240a20cccabd05ae53340cbccc5026b66746578c99026a065c1bb8abd05ae4efc44c876307420b3c2ad888d2536225440686c30d5e626c42d823f16b64b0c32f864918f6108c31f864d07722424226860d31e9065e35681971bd62b820cbc2d7157a04d430b8bba826b667416b8abd0c9a1b7436d86b10d5e1ab409a81970332337c672874924f210d42ad8719332e225c57787612a0a33bccc786b10db6665c36e8b848333667416b8abd0c9a1b7436d86b10d5a4c840db8199055a1d2493c838b33350ab66a28993131e2c3c2ad8719112e1d84a828d51293e65fc92b4199886a154452f874906aa21ba0cbd99d0db61ac435689c51382355c67c874932fe49e209ad99d05ae2af432685c50d86292c09a8cf9032e34b42b283b9084a066438b889510ae2034a81845103a20a545c680a715010a5632f836105290666383823f04ae2fec622888d0e2d065e3569321165a1b0c35886af0cba282421792c32f2a4cf42b4823f171a2fec38b82d1055a225209aca4b18d20b5c55e864d0ab651e444a880d320a22643b188970ec222343d1999f026a065c35786ad26425e54555960b2521065e2bf837b032d04d635886ad26422bfc2bf950506f602fc2ce8d23026a0662ccfcabd05ae156ca3c88970ec21ab4ccf8bd726420e2c57f949f2a0a348accfc6af0d5a1974ccf9321085e4cf455f599f8cba2af416b855b28f2225c3b095050d5e10bc99e8bf527be527a525d99d05ae2af432686af0d5a35cc6729321163a15fc525996f333e127c5f68d1b04ae4b0accfc57f0c9a53dccb78b81093e5e5468d599d8d5a664accdc7cd0ae966669868fa4a5470ee4327855925451f363e68f6cb32f2434ccac1ab278d664e3a78742b32310d4cc7c5752f063db2cc5d13321f615d4962836eb3071ab4a6d597b8dba1b6c5c258f38c521a52c70d77d1709600e2649802b0eb1ac4356851cb0bb10d40d3992930b34f1c48658038a421392951c49f25451e76406879c8f5f))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c09a8247063e1b8c411876f0172156c95497fd0c1a2a023b7c6b127e21dba4c9cc61134e317231ac31f026a091c37182d7132625cc44a888d10ae497494d926f250a183456592fd0c6a05dc1a68a809597091c16b8135132625cc44a8857250a1834937831f06f205dc540d95318cd264e18f86db1502264c0bb938c93271b6c4c9817719c1264e12382d7077210f436e86db0d621ab4c2e899302ee147c28b8cf09503091c16b83b9087a0c7c36e86db0d621ab41bc891530ba264c28f8517194d264e21a9279121a64a425b81ab0926270c90185a723fd208e1bc97a105ad0c7e3588135048e065c2bc80b927e2148c37182d70db60c7c41187e90db605dc63548238ede05dc66a476f8ede05dc664476f8d621b0c93c84b702ee155cc2098b317810c7e16b83792f420de409a81970d62091c2bc80b927e21b6c63e86b1026a091c0cb85790992148c37182d70db61b0c32783b9063e4fe427286190c36208c40e882510ae203492e8819110e540c97e99032fa600ec319833708a2264c226431f8aae159c93c8a6083830c7c98b408b901a215c32685c507721094c2d92852a0611440e082630c36022c0eb87ad0edd2946134897328f202e42b493f1146521a63078868934f53bcb0d9909134e633a506c13505ae183c37186c30d621ab450649878a461fa2414c37928891fa61dc8973288652223eec60f105118e636186b30d621ab4c0e97d1289112869ce8972848f091c4c38c92848f04d40cb86e305ae1b0c35885810afa15e43ac864d094218e412392790aae05dca3c888d24ba630c5774639960a2adc58a98c324f6227c2ab996289430b5c3ac864d032e15e42be8581026a1b8c361863909422c1458a927b0aae2b2c38787e9163518e63ac81970afa05dc31c8cd906f21f7231cc9870db61ac431c498794a2261c16b87590c9a04d40cb86e30d861ac493c855728f2223492e98c315022adc0bb8aefa99a2f12540c58706fe2fa498c990917d529464c382d70eb2193409a86e30d86091c4c382d70eb2193409a86e30d8619cca2289c586fa2ec24c3c9c50eb2261c25082d70c9a04d437186c314a262945824a51938a065c2c48c80941b54d498b83d31142144c4209446938b1d644c384a105ae193436186b124f2155c38784b7192e10d4a33819715ae161c6484987b31a1d6439a81772f521f7616b864d026a1b8c36194450ce63202250c37f15ad091e5ee867506fa51120cbc2d7026a065c21487dd18be04d40cb8a0d28c602e20cbc759026a091c37186db0d5e1ab44c38bbd138a32fc32e8197194e1284aaa88a1191a1cec215933d2719065e36d8197048e261c5de89c5197e25844af86af141a4b0ca7182552ea9283635893f1048d27163ac81350dc60b5c36d86c30d621ab43079361114622844308841138a21a24c3c759026a1b8c16b86db0d861ac435698c306fa22844208987197e183ca9a89c58dfa22741e9851f0a26329a4c3c1350dc6630c45088410db61d6412387350d861ac435786ad138a1bf43068986938b4fc4c6a49878c12650415892c28f4b10bc0ba81710cba1b7436d86b10d5e1ab4c2e84b12e7622ac7b6851d0f4a01444e249158db63232250ccbf0752329a18fd36324dd091e0cb8177130e1b6c5288c9b06f22a041238435032e0b5c36e831f077264a425b81ab3292124a18fc987084d091e4c386db18fa2bbc4c386db191a04d416b86e30e76228c42b92850c361834a8183b90c9e20344c387090b8a1b6c17d8673084a4f14c748855048e1ec418f8b5d145e197c16e856731921a4218fc2d70c9e1714451842510aa08fc42b9503007604d4942861b0c320ee440686dd0db61abc5068b43122a159c32f8d2f2e62192418a831f09425f84822876902a646e2577c9870eb12a064c386db19361b6c09a86e306f21cec4528761130e02e4c6a81d30b39294636d8c6b130f0b5c9df87dd05ae04d421481970dc61b6c35886ad1126223492e93610e6e630c633882f121a6424cc68bc507522f1a417c67318b91f760bb819688531b8c57741d38aba15645284197832e2a0409a86e30e761b6c1bf8ae2832f261c5408135032e1f7405c82d70db61b0c45188a110ae208442081d3085220bc578860f113a329a578cd391b22197425e856d085e148c264938108d920be1dc926f298e3642214c1d31146215c09a81970fba02e454082d70db65df4214926f197d074e09a81970fba02e454081d31146215c35688a1075220bc358898705ae1b7421483b9250a1834304860713862bc4915922f0b4e489428b86fb237208bca9e4af18d5a04d43ee88a107522a0441fc6db194d20be16b86db0d861abc32e84bd0ada5df421797952c2619445c444299502109e36d8c7c83a72a0441f81350fba1b8c39a82d70dba1b6c3568af103a60dfc66a873b0772228c42b926f250a340c306860713860e5490041d3826a065c3ee80b90ada20ba08fc429084e074c08f482f950220fc36d8af1026a065c3ee80b90dc60b5c35886ad24f25df46708cf10ce621e429184c9105e22841d48d02930f1b6c3ee8a81130e159c5174987950220fc36d8c6b15021b6c4c38c7d0aae04d40cb87dd017212f432e82d70ca2098454086e30db61b0c35886af24f210bc99e98770e6e228c42b9612930f2a0436d898706c22d724c3c6db0d5e) (ReplayFast.packedGroup 6 0x324c35788b71282288c4a181770ac62b5ca7b8b510cbe0d84bca8638916f024435694db176118d6a2d884b252102460488634910b49645c148238cbe53823d6c70b282d1e963b085a28f3b157444e94a32a091dbe372855b2ff912869428857110a14b42ac92a90d424fe2213c1c504bd0c5632e84bd04c710bc2b6846c8123128409a80b931aa109c2ad82d70c9a1c6444b876104c6225442b86c31126208442087050bbe17741da86fd0d42139c0e8832f023a0c8c18a80910d5e4b0a048c65d0c8e024430d846c8123191c36d87530cba024430d84708123197404880b32ec9128600386db198e1ac49f88314889b1284942431585ae193413180070d86242463f4263889a0b5c213864d026a183c00386db0ede34ec6bd856504c63674c6a87190fd222546c9880d320a4e946b04263884e0b5c09a860f000e11343b78d3b1af61b7436186b104c6358493c8435096e124c54889c3317a225442b831484c7109c16b81350c1e001c226876f1a76098c6bd476f8c6a109c22681d305ae1834003813504c6261c64794ef195118e66d194748c6b001c64e46338d1a1a3c07f84c48c3712742d145338cba1abc258973b312e1a440e4809304e2097a226c13505ae001c307844d198113b6373942e889b1b6c30686ad0c1210bc32e92df05626502213c0070db6331a18fc19d2e45098e2b282d7077210f43268007026a1b7436d86b1327251e44c3889510ae2034942926f30c6641430680b904c60c544e197e1079e0f449e5831e862b0b5c09a9285000e1b6cc9c83b923c60c548dd86fb245216a488b431f8d5a2cb43038d9284c7127491697e1079e0f449e585b883a7001c63f819783a60b5c213864d032e04d43568ad318b637ac19f8bac83a71ab4003813503a6098c63841d398e2062418f857b0afe074a18fc4270ab604d429682d7048f4df413441d398e649b46374197826a1b6c0cb8d1d0d5a001c6a0824701724c8458081d30d6215d493c99731a21091e51e8d4083a7001c36d81971a82347409a86ad03a6098a0cbc197000e091c09a86ad18e2156c131ca3d0171091ec478d1e83330d545b44197800e31fc6389777071a065c6398135000e0b5c356947911260ea456987430af664ea0cbc13518e25ddc1c680070db6022c9a2411f817206dc2bf9998811702c405c8575036e0d544378a1e800f022c1bf8007026a047c16b864d032e1ac4123808b0b0202e49f886c30332098c93c85570e1e31e2131c199000e04d40cb86b1048e022c2c080b927e216242c38d09141a34320ccc199000e04d40cb86b1048e022c2c080b927e216246374199800e04d40cb86b1048e022c2c080b927e2161c4d38c72800f04d408f82d70c9a091c0cb808b0b0216242c386e305f61b0c35883b90aca25cc44a8893111a215c406882110824974942950324de186430d803b04c6066418f92fd0c66114422680e909564e8440b80070f5a075c9ad88bf134e22ea18fc37f0115066636181350dc6091c08f82d7077215944b9889310422104131889510ae540c942861b0c32223492e880d0c9a065c04585810b120bec0cc803b08a2113407484ab102e1eb49d0800703ae029c45b42638a661c040a984ec833318cc1bf92fc823f0c7c08f824705ae06641dc81970d6204d4045858101724fc42c481890dc61cd436e86db06fe18d431c8435286e64a41e882628c730dfc670987717ca4bf4122889f24e2626a31ac08b032e162436d8c8d05ae04d4123808b06fe06640e0831f023e0ee40cb86b10b0202e49f881890dba1b6c3578435134e50dcc949783151e0f44aee836f1e8a2e5a18fc1970116161c41f4263872e50a40779100823f065c04585890db6323409a86e301160dfc08f92fd0c661ac436d819705ae091c0cc81c10b0e193c35792792efe155c18f89a7151e2e5c131879d26b50c7e3278a7917124d6c14ac79d24b1047e35886db032e022c2c482d7026a091c0cc837f0382161c361858101724fc40c488a31142227c42b880d0f8a20843cd92852a06186c0e88295023e49e42ab8263134e29e492c8b8884c72a3c92c8b96823f00ec1dc864f27c629844ca8b7b30a2029c9ad8263023d06660cb86b1026a091c045858101724fc4213408b81160c7c0cc408b85ae533416b8135048e0c7c0cb86e30e6a1b6c35886af011618d431c93f101721d4c2bc97fd0ede62a45864639826a0b5c3588247063e022c31a9479112a215c31c926f130e2b7c3b7c31f0d622b644d38ad48c730c7c56946358aae1594add855481170c7c1238197026a1ac42be858301724fc404585690aca2e3457b408b832e1ac409a82470afa02e49f88673063e1b8c38482d705f651e444a888d24ba630c0458ad2863f04d412381970dc61c2416b82fb0d861ac418f86730afa02e49f886350c9a20a431c8895111a4974c61876f011605dc62d476f82ee613231cc17714a118d636d817718d6065c2c186db194e04d4371867306f24bf445088411146215c3588247032e15f405c93f10e120b5c2e286db141a109c32784252a0663a442a81d1047e32fc0ba8171026a1b8c36d895f0c722ef218fc6db0d620c7c31a876f02ee1e946928d1119aa269c1bc8a0d1a711e960bb87350db61ac49f88753122a4e3409a82470d624fc4c6a86db0f4a665ccc4476f82ee0b5c9df88931082)) (q (ReplayFast.packedGroup 6 0x1822045d36924fd001e1db81350eb2024400386db0d621ab412381970e8649e42ab808b2ffe16442ba408b826a1d6404585230992047c04882d70db61b0c356826903320ee49fc84e50c1e208459b9993108e541405c4199826a1d6404585230dce047c00382d70db61b0c0cc8b010c1e02c437e80b9110e15eca8542698a461b9c32687e90e2e224c44b88410ec21bf4307999315fa54146954197848e04d43ac808b0a461b9c16b86db0d86065c13487e91a1a1dbc48a80b884d3357c688860f2c1a49ba0cbc1350eb2022c29186e7023e024416b86db0d5a065c3f48b11332602e42ac857b289d091e09a87590116047c16b86dd0db61ac435786ad27e20f9405c824704d22c442bd83a9108e1202134d3f1017209a444983a90af62b52123c1350eb21ac49f880b90d5e1b6c36e811f07ca022c29182d7116e15ec123808b026a1d6435893f101721b6c16b86af0dba047c1f288b71abe183c3ce8a608903074c53043e58f9a4b147b643b7826a1d64045809105ae1ab41db83e5332602e21f2c5230aee091a1dbc1350eb2022c291811f05ae1b6c36186ad117e245405c8577076e2cdc1d4884707c90fae81784e323b90f9608f86db026a1d6405c808b13d61574a2a43b7811604d43ac80b90aee1b0c16b8523117e1b6c3568b79108e04d43ac80b901161b6c51781d38aba54120ccc6db03a634e208fc17701221ab46f581350eb2022c29184ef05ae1b7436d86c30d62664c3a480b90a82665c1db8577117e0664a1d808b0eb21b6c08f947d197d047e04886af0d5a5914305811f032d06661e989c303310ede5d78c5d191a0aae326833e83331b9c291922525da20ac40c875d10fa09a444e860d0bb2453c4398cbe823f0724961408b81220aac1db82d7026a1d6424080b9023e1ab40cc87430db61d2414c8533000e1b0c357835d06aa4b0c2f0808a85570aac0cc890907d612043588d330d5a024416b81350eb20edc08f98550e920dcc99080b904d222643b18895101a156c3b786af07ca24cc62e992315024b0c94f824f25222d2a1f2c48101221ab408f874906e62a3a155c0910d5a0b5c09a87590902047c3a48373264202e43b78a8f18cd047e08f8347076e0a6404886ad05560e443a442ab8db604d43ac811f05ae120405c870b076e09143e58c8d0cee0f9463e80910d5a0aac3a443e58b8a4a8a155c6db107e32fc0d481990122251c3e4890907ca0fac36e89c30cba4d141db86db023e1f2c646867712c2257c24086b10d5a145ca47854b00fe0aac342876d085e4a7c0ba84712f1e219a155c65d06ea091414c86af0d5a182415581fb0ef2082c0e4868b08ce4bcc14882d116b9251e1db811f06ea1abc9388a3c9213066404884810d621ab4c8f851d29be5f5a41fc199076e1b6c3ac81350f96323433b848131aa0b5c36186b10d5a1b943ee83d331451f2e3ac8135023e0d1c24098d5017206641db829901220b5c36d86c30d62527c1c88d33055e32fc338884d0fba31f41e986198856646208fc6db0d5a02442408c6b26422b8c09a8759076e0a6430c8c8d017e047a30cc6ad012206642409321076e0a64cbd45338722527a240c09132020662157c6e5197d066615780910d5a4c8441f8759055e12044a28949076e1abc56c94f716a62944bca8198890315a451242af85ae20fc3ac81350d5a171404883b70c9a664c05c8269111a4a6c4498841104222543e58c61048a1dbc651855b0a82635438382990d860dd41a886a90d46139495483b5077217643068c730c1214cc0fd8779190619dc42a82af0902453a1dbc091216e1d6400380b105ae24243268759012204d436186ad01726354134855b112a224c44b889910ae20843b08763076e54744c989e71766251c6f58ad928f60ddc2d1839f074215fc19a833701d618624f3c99301221ab45d994db18c1264e48480910d5a279cc1a94db293e0dcc16b8759026a02e413488970ec2156c3b798d50d622a3c5688c67300a264a547c2d70eb204d405c8269111a4a6c44988210ab61dbcc6a86c30d5e28f454083b909ca1aa4a1e4a8183a631e251ecaed2585279e04882d70eb204d405c8269111a4a6c44a880d0ab61dbc32686af120624045dc98db2eee2ebc1b99905032e5e8c9618aed1755242636d8bbd0eb20244003813505ae1b6c35780b1017263544848ca7306a31ac57189e7191a15fc51e859d10922034c918c7d085e495cae1998a947b155c2ac8a0da4ae10bc63e49e7812260d436d8ae306ee1d6409a82d70d621abc4d38435197e5e0c372860f16ba644c42d4909b3060242123c55b048d186625487cf10b21aa49f943b7876e18642ee45e184d2224c42088210ab60ee42f0972e916f2c443b78b0c8eb322dc16b875913ce2a044848ad7190231c42bf8a3c916f2a0445b89e712120b5c3ac864d012204d42e286ad1bd62ec46408a0d18e12a065288373116e1d6416b86b10d5e4b0c11f842f0aaa155c9cf947894a302443568748947b19342af849f32dd2836a5b87ad1119265630788709213265445b875901220b5c35786ad0e9210d41b9978312122d424cac91501221b7436d86b10d5a1d24ccb87cd1329279e48a8c92932b279c48ac6ad3326024245bc8b718bd242642d9369277d22fe37383d50cde1f7245bc6db193602443569993116d22ee3a7945c916f) (q (ReplayFast.packedGroup 6 0x37dc2b98b5f1d0618342e78cc10b9a32ec1688bbf198a1b94af58c1d06c61b0a741cdf70b9a32ec09586bd0ba61abc7418edd198e15cc5af879d1c8b0c947224edd8c1a173465d992f03a21a1c76e4e838c7a155c4b289690c86174c741982f26ca0e526fbc5cf1982173465d8df71d47183c6624df78b9a32ec751935d198e15cc5af8e991bee391c0ea8c1d06c60e540cf8e2c9bef15cc2e685d323ba07dc1b18df707254d7638692a3a54616443a952a3996647fe0588c9c9dbb173465d812b0c8a1af431e86af051e0c945af8e45a75e3072721c32906e1383e2e785d31bf308b41074df78c8a173c95982c7058a06ac1ca4df58c7a1a3a6d4c0410ba6174404a810d006936861aa836c9b3b090cbe246c3859e19142e685d30f3a366c16282c7072a5aec0d286c29b37173c2e98231041d2a466fe8e0f0bf238124e6c5cd0ba21abca0183ce86270c4c711412b8256550cb37461d8b9a1744b34452f82ce0442189ce130bf238b2188d37d1db904ae9ae812b06223b4a095d35d025654bc6fc831302d64f2c9ce43139bf2173418989cd1aea54bc728968526ba37dc6bb80b11b362a14548852f1bea138c7638723327114be270852d0a5e187406f95b51bc12a465428def1d5614b40aa861d01be56d47104a85880e10347554313a6ba0c4caa38df90b9e37dc6ba8e3126ba0c4caa38a851c7e17e4acc8d7b0162390c6ce8eab0a5a2a442e78da9065e4a8a189cdf71aea38c42e783131c7e17e466043138c7a54bc11c868f01064d742e785d127022a141f98313250e5a026bac5cf0ba65942542d52f1bf24e046fb85cf1aea35ec72180b11d5636742968a849aeb37e46fb832f0c1e2a446ba92a31ce135d66fc8df70c1e2a165488df70b9e17445428e450aea35d420884b107e135d6a97935d0c8618f4348994d08e12a166ba8a6f152e156c5424d75a3fe35d42b48da0a3ff158c2ae8d8095234d746fb85cd0b9e1d4439191ff195e39142ae8a90a7034f2c7d44df9a74a4e046fc4e3f9d4e176471f53a5a3fe37da721c5d91bc7390c2708de2a6bb4d74a9895b51c3d4d766fb935d0ea264e48ff535da6ba37dca97863d0d1e55040b18df923ff17342e791ff1aed4d76a9786430d7618f49d293cb26ba1a329e5c16b0c7a16c4aa08690a74b05ac9cec3430106152a9c0c16b2a5e18f4aa0868ea6fb39542fc8ebc9bef54bc31e8edd1bee05ac1a1954101061a449bdc5b10a9537dea978e992a5e3ac4766812b1bee138464e416f82de05cc982536b858e0e626f2cde51ccd4da607e95b486330c64433536388424d62250c6d309414d6611d8872a5eb17342e991b8a5e70cc4bb752a5822238ba951c5cd0b9e64e46bb8d7b1afe4a8c9df4df9acea37e2951d427283d49b60f9831105251b0e3618e10a4c301d403882e6a493066c0d94e718162360271dc7df07ad37b671d8e7105fe37b291dc29106dd48be23183ca8a17173c2e8850b07e538c671885d91c993a3e74786fb1cdd48a60ad81b2a3ff35ec3078d7e9ad335a47084de59bca138473051df9c9239ac1328dc68347068c0dd51dd8b9a174c13c91b9846607ca8c6c645072e0b1c07781b2a29f16a40db4e459c8a176475651018c86173431e85d1082e11cc1e750b982265a2a85bc60f1db9410e54a8c57024235fa548ca951516183c54850298c821a3a6c2cd8520053f7607d905c9e8b10749c8854a9b4710749bd4d9f8d8a62ca6c9d0b91e42099486e4d91817232ba6c2c17f1e411f2632a96b28f831f043e4499b8172266a6b9c41b2e253586cac887c9abf63543804d57a20e1c8c8784d3b8d5a1ac45ea4d33a48a3f8c23e923a9a5f3f7424192349a5b492491e847d1fcd34ae035806f0a9134a637884cd17a9347621a849a9a1b01ac037854a9a07015c028842b26b133e6372926099c319cccb04cdf8dde615266ac413083a124a622d339117e641a5fec0432d991db61be876c909b1b944264beb8cca0794bae4bd580a6015c28e4b8d8d9e62ca5bcc6b92f7d2dc6a0780c28beb04842fa88970f3e06025b4c66b26ad2d0ea6e8392966f13cc27c90aa965b02d405d865f01252bf6223847f2ad12bc602b96fc95df029ca34885a95db1564c914acb83525652547c4cd134d2a0673c95b494a3477c81884e123e128f61bc95f88ecb5ad43b2978493cf4ba428a499384860e0c388c6750e21251e1b197a6922b0484821485f904262422fed31710be17f2484c3050fa662ea45fc41107e522de34e92ee9117001c321843b30e11a9e26486eb0d551a9645098c2886f10dc067849a8d3f4bd41a746998d4a1a6434f86a7111521ce2e785cd0c5120fe4b9939d2a0520661bc87118e22206434e955c90334bf434b87108fd70ddca7f463b8b8a193c212863a8f9b0de44c747cb800e1de4105822f06491e7611b81f28edb19d494886350fd61a5caf44759814e3c5a36dc00706560c9c11a94a68d8709946d8469b88720eca31cc6d702420c122fac56b0ca653222f0c3550e8d12ce1b082ef29b259aca0a4481811e00d209ac36102690f9633a837d0e7d0ede0e8950285af1aa4350869b04d30de4bb398212eda4bba123d8d51b3e14846cb4199896659ea0cbc00700ea010c02080732f65043e0038325021e0caa09ac00705de5dc431c40918dde0244c8f411fa2f61c8c8c640918bea) (ReplayFast.packedGroup 6 0xfe420483fd0a163aaa0fec1a51ce604742e685d31c4203f40fe82fb05fe38f442981f52cee01fcb858df483fb069408e86bd0d5e07f41948a0e83fb388450a8db91432069473981530ed2373c2eb819f1d3e1b0c0fe45d78ed2373c7108df71c06175ca8b4df781fa48a23b4c1a5008639cc0a98051012a42e49828eaf1c06040c3b481232df21e0a50ace2101fa069408e86bd0d5e285419492bb064d28660d28e7302a6039c0708e611b9e09fc0ce8e4d057258e250ace2101fa59fc756971b142615cc26f8a191d56156c2d98a14834b06947104ded85220da20d2c1a501fa059c0de8d9b8b6e3aca6bac073034e05020d2c1a51c41280e391836e834b06940b386430d7606f43d78554912305fcab98db88f5f16bc75941a58f5e39846ba8e4d034a3a7c14f8645058a01c403480ef137e373c75486431d5e125c0c8847f156906960b387af1aea1ad40d28d9901ea067c6dc81b702fe3ab474385af06aa1d0c8c641a582ce1ebc73088911aea1ed43b98d9b1b7203d47308e4d1d52190c32281b3034a373c1638eaf092e0a8423f8a029b37366c05480891b9e067c6edc0ef257d366e2e685d304c20994aac8e3c8f5f388407d87af1b33059cc1b47af9c4203ec0b38d991b9e366c6dc8089112235d43da87730c8a18f41668fdd04c202a40bf81bd1d5a16bc3d7868c9b3765347434d999c4206740b397cc8f6b3aa407580e501d21ed473048919aea22424b3c239294d22464488e030f22259c542c105029a04ea4b3c7691d5d22464b388911d3e05746cc8e2092cf057403d834291230dcc31e889112ce1ebc34849679d6638842db936891233acc11c815d1c9a013401c868711223ac4acc821d1d5605543b389670d163aa24b3c0e901ca38846dc8dcf03424ada3d7ceaf1d3e1ad47598e4d0c861aec32285cd0b9e1a14b6386871d5210542108e61058a3a9c24985131d560a7c279847b17bd1da627785cf0ba213dc27e8eab32ea3a9a308c0f105765afa2ebc18d1d5d07f66e7818903fa653cac2812284ff09fc3d48eb11d661bec3b4427f9d66259c3d48d9b1d6209fc10d804d0f5e5a1471e80fb0b9a173c65e8cb70c22175c34582e31d522d6c0ea83390fb24d4c0749831037a1d4466147af92ce366c71e81bf01f609fc14c821b05ce09843d782fb02662a123d7c3390f5e075a542ce3d065e1af43578a849b3738f419786bd0d5e0584542cdef0652598a4b3c21b009a17342e995272ab636e417d83390fb23acc01b86870d163aa4b4180e926a509fe759827f02ae38843b4d5cf1d5509fe13f896704361da40268e3d2d0a06fca0e49679d661a1c345968292c7183c758489191221a1c758489187f22a14200850b8a163a9a429c6bd0d5e4774193955a8faf04149f547a98d0e3aca16cc3f926b25a0a13fc21b10a638f40df82d91cc2566c13f42d981c60e6c0758e211b9e3a7c7548eb3034a16dc0db427f8f520b643eb88531c7a017410d8e211122373c0708db904fe592c014833905f60bfcb238dee84ff09fc743489180a21ea416c87d710a638f402e821b06720bfc6d48dee85b30b64429c7691cc2038c0738dcf1b723a1c14296ba85b30cc471e952904c20b6473088531d5203a46dc889101ca373a448c08d2c95214e3458eb28f6b3a1c6e78db9011a02ca3b4d1dd1d0d07f60fe819f1c4107f632281fd059a383c16441fd9b9e3a7c361808901c206243b4877f0f6a00442e785d3042639344488e03020a37bc0fe821b042e39cc4298e3c9123373c74f86c300a63a7c35a8749025624040b7837917551b0e2e785d305320aa436147698b9e174c06096c305321b0e1098e4c8bbf1fbc98b412b9122177c1b986450ed2383c3618bbf059a25a409582dd16be4bd44b185cd197604ac35e86af1c89258e97a86bd0d5e36a472148918ed2224434386af0ed215cc97a8b5f0bbe0dcc3228e0f0d862efc16685cd197604ac35e8e491c5e075460e8a312d760ca46e38161014e0444a018c7e912322443b4857325ea2d7c2ef83730c8a383c3618bbf059a25a42e68cbb02561af43578e4703aa30746d483289123173c66085cd1d4632ea3b4c5cf1982173465d85df02561da47518e7d073639a23b4c5df06e619146cd82c5177e1b0e4b289690bbe57041bd816f15c9177e2ef85730b9a174c31e86c30d5e1cac6f6879d112238bc5af869323be1194a8c45df82561b0c4488e2f0b9e33044b189670b9a32ec35e863d0d5e331c6fa864d0d9a18346cd8ea51cfe39549df8e6b044a225444988571082177c2ee81d1198a5f0c372833706621bf434983292d4a101407e81610ed206cc07181a51bb522463618891198e37b46fb935901024a926fbc63d0d861abca024ded8d86173c66085cd197642dc66248918b9a32ec1679327277d1b0e6fb86871cbe173465d86c3198e37dc30693bf112a215c2ef81d112d2191431e82911fca173465d86c3198e37dc3068e83277e225442b85df03a204ac35e86af112230741b683551bd9397e4b485cd19761b0c6638df70c1a4efc44a88570bbe074409586bd0d5e2d7ca768c1d065219143438d9b1cbe0b4476e8bbe9cbf1b0c6fb8e830d0e397c9aec35506dd1b0e7418df71b3625a42e68cbb0256191435e85d30d5e15cc5af879d0d0e1b0c72f8e3303aa30741b1832907263b766d482c68d87)))) (q (q (ReplayFast.packedGroup 6 0x145a3bec6b50d7a173c3579333075d18766d7808d074a22c46d681051b8613f430e8d4d1b560634241877c9a9b13f404683a500ba018406f940108f20f5c40487990275187627e808d074a0f4c6d881890efa18740ce8daa916336bc6f788b11b7a03942858daa9163142c6d580e31b66370c3448dc51b560f4c35a86430d7617342e784830a3a126c6a688b11a9d37be27e8dc29bc35bcc4354dcf8bb232d26dcc1bf00be08023bec05d00c21df26d4c48f1431366eb3f8fd49aeb02341da8e3f0bf238c250cc5cf0ba25cb23bec77d027122fe1d283d68f6f1edc09b477d8f2a200c1eb4613842a089c11482231cb219142e6863d0ba638cc9368ed28bc74a2cb4345dd847a4d52256c409094e4dfc29a4103842a4c44728408d811a177408186430d7615542d78a188207184c04685cd0ba23724b75962f0a1638b4712840b1bc212b46d880e90efa040c0a981551c3265147134103917e38443618e13037e38b4111803b008a1b0c70980f100a2174c2e88095217200d46fd81030bc512b66f084ad02aa35d2256ce25095a258e0758e15329a387a256d6d31c5a22fc70882230076389420589630ed6205c21e84692ef238a42058e270b3212b24b1c5cd009e258a6bad7791c4d22feb17877d23ba387a3bec63d0d211776717808d0efa22fcbbc86b50c861aec2e689c30a26124c75e8ec51da23b6c23d85dc917f5de42dc88bf0b9a17446ba841b079606f4321863d2c7935d631e868c8efb58bc0464613811a173c309847925d259bc20b877c943356bcb374a159d8611f475d461d9b76120c6e14311862226c2309c613011a285430e8a1894bb190c24b4a198b9a258e4e18e228c3b02342e685d112c6105c07e861d079610f452e8dbb2ad2062425e8a1894bb17342e884170796173c25892e892c717342e8808d2dd602f43218963092a3aec2e685cf14b92c263bb80a8942b184c05e808d0c8617342e783d3142a2c24b1784951d86297652e8a5b0c1e297a6a5c0fd0365068e0ad81a296131744c114a19917e06d250ac3d30c2602f4321849d092a285404683d30b9a1744b7585cf14ba18f41898e0f0d21285604686130c860f4c05e849d092a5de435a86bb0a261ed450a4a17899213aa50ac7d914ad273603581bc92c7190c2e7849725d1177627985970bb922fe040966e8c3b17342e88417245d184e309861d0d76023432196570aa91876046861d220259ba448c5b32e91187605e808d0c86173c30e849725d222443bec77d1d8211f475c4891811a5de42e792e90d761ad428987b50fb217346a68d4f0bba2244458c60f1aa1224604697790b9a18742e896eb1db23b0c2cb8ecc8bbb023430e85571a9616bc4e685dc8fb33b2c3ec84f309ee38123ecceb709fa38223dac15b2db517762e6863d1a9a354c32686cd0e2e225442b85dd0c1a1a32309c7b5009202f404686b50c861aec2e685cf1c56378401c87d9092e389497480e508fe388c96b8fd50aae5de471392e10a2605542798d4b1a9a353c2e08e1f0e46354c32686cd28f2225442b85dd0c264e82240c053022612023ecc5cd0ba2105c30e83cb1c52118c0bf8db08f6b0234086966f010204b23bec47f09063ad2046c6430d7602342aa427f8efa02a2046c27f01191ebe35a86bb00a6015c28c47a988ca15d23b4c165063710742a441db88ca0c6a046c08d1bde076c71085d782c25d2a285c0511b5107f62e785d1117d076e71081fd1d523abc0468def0d6a190c35d85cf0ba205840db81bd031201f40778dcf092e11fc1f881db1d4e147470184fd1a9507f67548eaf011a37bc2cb96cb1d55076e7548eaf011a37bc020864300a642e40cd8dcf092e11fc58441a58a6a635429c408d9c4206940fe8db901ea076c04686430c7a1ebc6cd8ead08da22420fece210a160696ad081a503fa3984739839b1d3d142e0ed808d02fe3ab413fc7af1c4107f60d28e7302a6173c2e98e2104fe37e472641db834a39cc08e8225044239844298e3c811b07f40d28e7302a6023470181050a1636e42eb81230f6a076a2ebc1a51ce617342e982fb05fe38f4743828503ed142e0468e03020a07f475481a51ce6054c08e863d01d2076c09182fb05fe38f442996770d21076e082804b1d52069473981530072173c2e887830f121e3c9a983f907fa3a9cb7b83f2811b07f475481a51ce6054c08e80390d7a173c35780530a16175c3ec8789011a1da46e780490ece1eac4588e3d06520bfc09181030022075c0ed84811b7209947308a1706721ea44b144818ba6174401f8480916307f4754808d0072142c0d28e7302a61da46e780490ece1dcc2eb878900a604742e6863d0ba61744021885311620bec0918103001600d40478db9015209843ce86909163069408e88531cc201247398153007217342e9832d03ee3934130966c8ed3014c3b48e3d008642e23b4c5d70f121da473081fd1d5202342858053034a39cc0a9803905fe048c002801121721d9c01f87ab1b7209940eb476980a606947398153023a214c71e82ff0246040c6ba90b8811b0694739815301be03ac07280e91cc2373c6dc8e2104fe02340d08e4d057203522ebc1fd0f6a175a361c22d05724c422ebc03903fa3aa428581a51ce6054c9a9804d1c9a069473985cd0bae0cb471e82ff1161175e08e86bd0b9e1abc95983288a17) (q (ReplayFast.packedGroup 6 0x571c30688d10dfd1a0e9d888e684c7325c4af8d4d192e1a0c4af88e904c623ac23a895e91d31a0c67f8d671ad24ec44744d698cf60c0c4a04d67a762239267fc95f0d065e4c45cc36711cd1a0e4af8c970d06353403a807319fe0bec1a281d5008622e419891409173010401f8043008a0cc48a49143200e3c8c391914709c605fc45c4cff99fe35364c284758cce00fc022847499ff33fcbc9891899ff24dc67f891906c624ca67fc2610486634c33d8197000e00fc02282e906f20d443f398972bfa229c49d8967133511d6217857108e9325e4af82b912a225649d888e70c9e25041dc86d30cf61cd401f8045192e26040cb82e9126622cc1bc8243014e07043538e771ea2255c4a2893b31560e5264bc3b900ea01cc1a18919008601140ea88d122852f36025940c95233de4918844524952606177819692eb49a49418ce092cf15f467049638cb217da49ec36f2f2523de1bb90f091db2564468c331123122f6a6e836890cb01040228864916315ec8974865a22660f47ff47dd8aba3ffa33dc67b12c91b0e198901c8cf7250433d801b00325d0c468807700e660d42a389590cf61f74058899b0d86148c03a807306860e3cc1a8071003e01dc6f597770d724ac41f9819710ca246449d8331115b15dc8e2486581a65d34bba48538de254fa3eec01b003256b40be477d87aa4bb2361c8d1306a2512357c975057225f2341c9510572257a33dc96507161d1ca6d93370d72065c3a593b106e1098e1b282628cc319546ce427f8112038413f994e8c3b1b1c3ee46038b8a21943df93dc890f509c38243ad87e2147215fccff11390ae636c866084c70934334888084234bdca73420d80aa014432382cc840f03c446d858311a903c62c38589131500562ec801532550336066865d019a426c32c80f10422427c026906d041a033432c92dd20d6081c786844511da260413285d920e219f48544211809a41b410680cd0cb24b7483582071e1a426c20886830cf663dc83890a9212e09942ec88f6841b197c0664207819a197c02496bb1f2103c684b80d9881e63da066c0491f220134836909b1c1a036407880f3040e0afc06686492d4e1a42103c0491f22036407980f100f60134836909b0422180c34840d980923e44026906d2136383410380d92d5a0724105909b009a41b4106860300923e4410380d9091e08b4348420da1360134836820700923e4406c8e0d322a5ab206cc0d9005a00ac04b809925be08341f8420780923e44026906d2136011c70682bf05720b0cbad96ad0c92108cb5383ad0d22127420893e907de181410382092eee098c45680852a6e05a48324263927a012402784871022228c670895a83fb00dc02488bc815f0dfc1bb8bcc80bf09c4a39405d8c861aec02f80af00ba16b42aa405d80be037c9e6805d015e187406f88670052098c02f85cd0ba65a04ae981fd037a020403f81f32cf221cc357461d9faa15cc02e87a9015d098e057805f01be3f542d695b4840316a40de40af80ba037cab9808d076a18f4131805f01be06f402e805f01be5c6c035803f015e4c140b881b680bf017402f8d9b1c49017e4b1805d8c3a039c45888532d0207f402e8e631bfe039c73384f901c2372c28580e701c2372c70a80df011a0ed46f28a65014a5adc0ce84792801017664b877d0c3a038406f805d0d8656d46e4405d992e214c34488b12d0207f402e806100be023454889671c4e384c1898e23074a13e41ed96f5100e00441004a9190a61a24458968103fa173c54887d91945325e42988b10d125a040fe868b2cbe1f6465246af811a17342e786af1bc635347278dcf1d991abe35e86af065217342e78c95192e303c6ba965c9a9b023427098d51bbe3292429c8b10efa187407380e101d2037c04686bd0d5e38946e98e651d7e353473a8d2102c237cc429832909c2390417f8c0e9a9b059c690c19d037522c630e80e911623b140748e2501ce573c73248b181be1df49e6861d01ce03846e48e151b521a2436183131c5a388c0288dfb083a037c04683b50d6a1aec2e685cf1c56147427e8d89135e35a49bb823310a605946d1477d8c3a039c07080e9011a0ed4321863d0b9e1df46a688b10b6607f42d28dfb1b9238547118e291c561a2436184fd08960c4c23a8d20916303a44584d4d91621ad435d85b31b9236a428e48b19c4a16d4762477d8d6a1aec28b861d01ce0384046877d116236b46d78d671bf616b43ec8d4d1c1536be04685cf1c4e375473385ad0d121b0c3ec8ec71c9e112c6904dad811a0ed4321863d08ea36ae2d685ab1c5d359e2c880e701c20174030808d0b9a173c6b38dc91c2a388c34486c3074a13e418983db1a4236243ef83b9106614d26b3c08d0b6e16b43ec8d4d1dad22c63be861d01c203a43218e251ba6067424988b09a9b112c26e8d149163037ca00477d8c3a0384074808d0b9e17440fe96e91c0e374c75f8ec31d8213dc2858d671be5187604683b50d6a190c35d863d1b6236bc30e8dbb0efa370c45884711b7a03ac6d98dc72b9e16bc6df85171b8213dc2218c72916316ccb4081fc8efb1df430e8dbb1b5e36c435a86bb1162145c6a68dab01c636ccae78dc69a9b06746d848b19b861ad435e85cf0d5e07f41d78dbd082636fc27b8597193d06d60b081b48efb18746dd8db101be1ad435d877d3116) (ReplayFast.packedGroup 6 0x6447d3449598ae410c5cd8d171b4902ce258865d085e15c493d989908da0ed404695dd0126125493589c3313e02cc45448ed8eba49c4175958f0c5e0d42134c6eb04d123ae36b951a91cf18fc24a48e58316417a468cf1d224a111488941bb80d601a40dd88c2918b15ac9fa48c380ae01448938fa508fa447a45dc599224d22e69f8842f2efa51049b9841108264b4423b85bb0cd65c72459c01904b65cda20ad34d278608ec258842b092662a420a8872915f044cb0f942891030dbc1b883570653001c194487790ee63546578521164d21de58b8b150a4e2c72311c6230d1d025e24680d7098a025cb9c486580325b7a428c2652d5200340ec483f8b4e1d4a3f7cf411ef21f7637d8f708d871e0440180c3001e0f5a357c03701c21d6a243c48f01ad10de0a885930bd904fe00c86f307da182cc83843704124c6c268813f0a39098e36286d1262907d601c80371dd9069607e972a832f0a94150916680ef3ecc7d7829f1f9d01d6afc83312b3d01ce886839b21dd01c620283ba808b06a4a114043800e0bcc1954041aefa55ca01fc1510271007e334828d052607140fa401d82aa13dc0c681a5273621aa00cc2631202006400e893280331b0c00c804506ea007ca48819705d249fc3f38899277e254200fc01d003200fc49e401d9302006200dcf7d201a0aa480840199232006c00c8964803701d403983450d86256403a80770662006c2ea93bf11321d8c00e8629308a0e7a00ec01b0662010c022801d0e9e4eaa00ec33100364efc4498841283e223494d807300e200740dd93a8803b0cc4131807300ee00744de890f2d6a319cc4e8549135e596c29390e68037010c022801b11ce254200dc33100ea01dc243874f3202006c45d8628803701048138045237601cc00d801f00ee23442a383f3238e13840a291bd132d121e35786d1066218344a098d5090e555a00ec6ef04c6007403a820b0c111b0e4af803f8cb600fc36198ff0e961b0a01fc6c30e9600fc36181970d721d0a357c99b195d0ae6395866906d100fe361803f0dde24b201fc03f00ea01cc1a286c3057201dc314865b0e961a3c16788ed0d5e24cc476976f12311abe03b82b900ea18a4131890b1226243c30791ce807f1b0c3a586af00e601c40de826306ca498403a834505721c3401f8043008a01dc3f7862911da473c86690b11e26438c13285d90fb91fbea2e86c28f7f04842ae852d20911b0e3df80190d5e23140398071037a1b0c1318917008200fc47f926105a23fc478890cf02fe1c8c86b47bf80321efc49883672f251efe00c88c505f61abc0398071037a1b0c020803f00ea27641a283311fe63c4c86f817f0ecb1c8c87446c380321abc039807100ea27643618931068a0cc40de90ee8d870064a7288ff0d5e098c0398071007e010c93081bd1b251abe00c874d12c91a0e32d868e8ca312dcb0846038772245221fc43f10a9176e17f8f3288830bac685435386921efa00cc8eb06fa110400c86e30483630c16887ee80330d4c475844106fa22cc00c98c3113e49c44ea892b2f260d8c42d8978803322cc4af86e90cb60ae41a988eb06fa110412082610cea098c00c801d1392273c49586510b9e5e4c1b1897904be5f74ab1435388820984131926111d60b441be82410cea22cc384804310ee176c37489d50572196c4e489cf0ca21d940ea85cf0c0625e489e913f08460d4c32445db91d6110443b88b33186228c3e2978513aa0ae44e4444191d622cc22086830cb65e4c35786c33036220416782510bb51b0e22088b311d61a0cbc9865b04c61f7447288fb0d8e1b8c93083313186228442092630dfe1834347875131aa23ba357c44111d65e4c35788e511f60bac3718d0a8d5f1104c0d979312320b3c47584412f2623b4bb7468391fa2754c0d865f059e2204bc98251125e4bcc4be44419166110447e89d50cbe23ac459803f00861b8c341897d04a20d84148892f06fa630c167833126f11a0e371997d11d511d612294c33032227a220c07300e201dc45c891d06ca11043a88723037a152c23a8683115e2494490855d10c91a0e0398071037a23ac02082eb1a161b8c4618caf0d06268223ac07500e60d14020804512f2246c361896c88830d944758441059e11d42edc97912361b8c198837d26f2530a23ac2cf11d6091433a83832aca0e82220c65b057223ac33a803f00860a44347823f0c1a1abc1c1834910a211044938475107e2482220c8eb0cea0e0c020803f008601141758d0b0dc6230c4e4893720163bf482390030bb6596cab1991d0882261249bc12113411abe47588b312f21abc48d86e30d8e0cc46b086fe923b23ec475837d11722394371833111eb497cc6148eb84c62402388c383048a1c42459c8b31281234632c88d091671b3c131890106fa256437194c3113e1d74c5e88b291d30e0c43648d180860114c87483fa50a24723eec8fd057223d2341c1210fb919ee32b935a8bcf15842ce42639282234413186830cf625642f38933048654ec44a888d24ba23a441f893691d3215c2e28709130e11349379297128a18344ab94ef127520fe01f8045312e24ec4b383151335179e468868304c6256412b8981123249dc0ea8895107e215c49b85e712ae173c96148e78cb217ca468c67b04c6256434186c528b6224c42086e3008601144a886590be6))) (q (ReplayFast.packedGroup 6 0x5348304e4583524c92721c65d326d390633496e5052138fe43595152b0538f601e94309c6718f43218470861f001c18786c09c63456410c91749c53087411490bc9c4b432410d90ec87bb13e4b5595c507b924f6116820a85ef0bdc49e4d37951e34da1c3cad3070e2eb2710c9e9014e2aaa28cc6f30a311ede15087b691df120c4774e0b854a1eda57dc3ff15f533d61fe847b11dd02a6a8080a895f7120c7054a27944e2bec7ba84431ec92bee22284472459289e9108f6b0896491a4d3cd2d08fe11ec7ec4945928a46021a8c35129ca0d9c3a58a31145a1b8c45a8e211c4a0bc417986bd05d21634bc18cf513fd0d461a886b32bf50d4657d86b906a224b451843518cb6388471286b30e561afc17489f1144e28b412185710dc60d44bb38a1f0fce39dc4538a21262e1cec5158579134e289257dce211c4a0bc417982e90e9628c445a89f1144e28b412186e306a21f9c4538967262e1cec5108a2b0af225b457d8a249c4b0bbc50e8e250d7238a46f5837513fd38a61bc8a309c4f1bac5124e259c420ddc4ed4e2185de287234dc69b006922de1218655116e0d4270ccdc512cd21960b380fd10c9384e12686658b9a199432449938caa264a706c74b29c9382e07088ee9c13110c20180e9094e205c40a87f70ee64b2cb644e07838a07c2702c15502ae3fca04dc09501360b224afc0392afd106e07c84172dc109f60e18055083617a496e827d12be57d2124c707049109a617586d104d1380e003948c9bff00bc014825e9bf345348d682ff2075202e37585871015072e0e5820e9bef443c2258f1a9be73e7c86082a121a537c60a98fea9bdf171c6604de59dda03a47fd4de3839a097c01482f884630154118808489af036426b83d08da71b4c36b8c549bbf478481984e123e537562ec8b569ba715fc2bd8d549b9f26d45898b310aee2caa4dac9b50b0215f42bc8b069b971694c904b499426029c5a44dc7858212343244dc5914a1d84c774dc385e207ca6e0c4cd157536fe1228383069936f600383632bfd36ee2c09138911710e44454db38b3e223c98f4dafb17e64b26afc6c91abd36b60e8832f064936a641094fa9b471b5c17586a69033090c40c4d93a5ba275c95948e791ce1a4a50bc66d04d5275e30f8b6c93970de44e592fc8757106c1d583cc93a708e411a828c84eb03e413a89c781265bfa4cfc1510a724e6c01f49758afa25d24c1c55d1b211ede10c95b90efe0304005800d0f6d25de23f80c6925f10d493d967f31d924a61c1950e922308cc192451381b25ac4c3685129213270c9fe44e789ce1c0408e832f064d23e632d8648918312e4b3d4889a5165b6200bc04d002e24ba300c60125651f0e21683b28e7f00dc01e8f631e6e1bec7ae4353811e05f2182c56b04d70de497e889f24e21d74389869d111106161358037007a00e4460830513065df44d9899f0d9e15a40c29523142d0c164cf856b0ca600dc01c86cf0e2e601c44b426b933e25544e9865b0e9a275c336856f121223e4182898331f2195c01b803b0e7e25dc121837906a609aa39fc03b007a00e41b1892911821b5c2b38d930f850c163a689d70cda1ba42b7803d011a5df4217972913660c144bb836302ee24a4470837f0b0e1cfc3a8933d114650b448887c52f0a271a182c3051252001cafe49098e9a275c374874d13ae15bcc7c958b12521b5c01d803906ca25dc1bc82eb121136760d781b10109010603c80409b375c6440e430584860bac01b803b007228f41bc87e30fc21f143e9826b060a1a5cbb34d9390421f4cc2386a906093626335842f0ada54b44ea40038016000c07294bb0185006600c90b882df00640b74d7580323d12445c01911152bc600c8af09ad30064cab4d67803265fa6b0c01929a9353600c98dc9a2f0064bde4cff80325da264bc01930752e6e00c929e9477006451d4b7980325f4258bc01924f9276600c933e93ab0064c1749cf80325e8a4e4c0192f3926fe00c9790937b00649c849af80324e124d0c0192e81266e00c9736932f00649554985803226fa4c0c0192a6d134600c84d092fb006498343b180320ec24bcc0192715218e00c886292db006498d496580324c2a4afc0192611256600c92bc806b006401a4085803202124abc9ff05a227ca4a8c29304a609440be49459e9e09948a547d197760e0c63440db8532062406d87d0827f12dc09f933901a6191c16482cd276a0b7c17083e1256206bc09e81ac9283006420e92f090a3020c23196c103d60f4200ec4090039088e10f8850802b088c00a493d8d7e2de249dc64f30c524de05c8c9292371b3448d48eb8aba23aa459c09b116524ce36494c6833310ac0cc49318dae60e247ec57911f9048e0a68122890f03cc24348bf87f622fa497c2172e011a0e3a58682899f133cbcf492b81c2653a493c00729412496003947e864b001c192432b800e0caa193c007064d1b7e00386de819b012c0664921833a58e23ddc6d30f75203e369880e90b31b1c42c491d800e4a3248dc7072f5d246612a97c8922f001cbd249158d925cba489d66f2ba1243e383985a92171c2494b4901800e57b23e8c3871fa11b5636a87d08b1b18fc2c646dd8dba605247fd84921ad23f62ad946491f70064210823b2715048e082812291df06340a6810509fa1b0c6f8401d8b2e0072454d10d2272) (q (ReplayFast.packedGroup 6 0x27b61be837b13d949b6c618bc4a4d30bacc5052618ab214b44ba524b86ee31b290ed21d21f1491e13290b2a48b091c6b785270a4235fa8f0d1e122693cde21a8f372f01206632a8818a47f095496152358ea647ea45bd2710eba22da919d2b3038a0b2c12f5221a25a44cc2cb91249177488445d5231897e12ec042522f8102642a915c24f0069487690e90fa917722ec89751e1a3c244e2910c5930b2a448a90ec59321ed47862c99130a3bf03ccc904aaf96264a645574e5f800e133472f51c58c7e1a4a26dd6bb09b546f62be948312cd43167fb8fa3055243128d9c32d2ff64aca47ac37d11e923fe47f90e8a31b4564c79407586ee01d28bac6e306f20bacc729262812f03cc04b51678cfe192206cc0d9313e4ba28b1c421083a1a42101c2cb0412080ca0d51598842107434a515384060b1a75dc08d080e0fec75d515186623032365c6cb0d9231028a6c89f0e79451e3f397268933014402b8498942f1ba450b514385ca0dc2170c37f22110b7e16f82e101090b9617182e5010945062b194bea27f15fc6d9c6530abe127c6d94faf9f5e434289ec569171944760909000a22f194ca22511386aa06b2881c6530e21440632e98c4a1c70dd493f50d7893e5492869c121209d24a69398928a19b19345ab50cb805658227bad5191ee943262ad8b90875b18241d650c1a26a44ac2ca9138a17b4f4414f82a51f613e4e0c781911f2537861fe8de09cbf397ca6742bd857a3e7a85cc189036d1b0e43586c30f29374e56a857d15c9299ea6290428dcb364453340db88f2036a30ec6e50c3919ee2b3867a842752c41094a498b02374a4bbc0e512ed22e62b688b88d5f0124357497d842e55aa47cc14d2ba922be2e788f8885b10b452444cf834e22ba00cc051003110ce21984ce86b70d6c4be4437809610da68bc6f31a2d33fe0038cfea16f3ddc1329150a16b0dd456840af86f602ba854c093215129061bb8a4095b74c7c3678adaa16308dc0e74f7b926e32ba444c88910d501ce03990dc8a1b14340d64eff9dfe05fc7f5432186420e4a76fcedf02fe3dea7d7cf1704ca42d27d3d0dd1f4e038c7d750a9837e219a7edcfdb1602159c58f509fa42e47341cd9194a137413c0bf8f769ed33da49228f73088a48aa3e8c7d11989425eb87974d039d41c676b90ea9bef17442e7864332ed23466fb88d096d35b4c5b496baa0db60cc223844b23653da68368f6108863da2836c447089648726fbcf191bed084e3bc821305e20c9217cc1c705f20734147506b86b60e5282fc1bf2f9d41566e181f89fab3f5489a505381e650a27eacf210896445a7e8cfd1246534be7ea91329a5b023cb92817c934f269c6978d2ca0a30dbc1b682850651411e07280eb1f69410e6c29134a08341a489c818d1f4d40466e38882a0173c4ca00500781ce03a48c54ffb8e861adc93c4ff39fe605ac1934ff3864e50941954ff182ee0db215cc2b906d939a603489d89c9b39347344fddafe65fb40bf97ee9fb715ac2b48af49fab44742418fa29fa3120c7ed4f19888e110c78c4fb393420caa7d7d0dd1f4e41a43db90ca9f5b0bd401a4f9f8392082a0dfc66b04ee192200bc1bf002d3e460718f5c9f17086c8b1432186420be40e682c69e8b02d41458092832f464c80b84e3230d01de0cb80771e8a460a7bcc09502fa046c93c4f6ba0c6062c7d14f63835622aa7aec14f0f6d040611882c30201072e95981cb06513d461cd90ce9b870c9c6e183229e8b0aa48a94f37849e2752715c9a1064d388e19383230d7a0a226fdc5cf1c56388c6fd831309fa328a791c0b115ad3c7620c97de9ddb020c7764f1b85e20ca2789c07d00f2151a776c07f0a8d375e019820e942b024c776428185024eca0ebca151bad00463c287ab024e004408281d720a1065e0cb80769db3435c76c8ff085070c74148422d845a072a138c27105061922788c63d0c8a0a4a786c63f29693be678a97f51fe93bbe1c681ac9ddb10bc05a4edd88260fd2143c273050d0f2e20c83ca8e0b5ddca0947038e061a5c3824edbadaa06b276cc17f1e2139d673a87829daf43641cd91089da72b441bc8ae485130a24b824ed18c7e614a757ceaf1fe93b36027804d00923eb2765c039007a00dc77c4e299c523fac0a78ff29d8f0fcc2494ec5809a012c8294e6b9cd603ac0738f1a9d8700e401d80371ddd3b0686890d9031e415275fc35b0d813af6bdd8cae9d67012c7594eb9892e126421983f29d6f02542434eb58d5e1dec0624eb3809a01247c54ea980963aa2758c055045a0212757d0df05fe42ca756c0491f1d3aae3208255049a5a62754c0491f113a9e0a98155238d3a961f497729d475a640214e9f81d23c82714c153029a415a712ce291c493a1e20183be81533e9c790808901513a0e06f8e6700a2021273fc21b217539f602a80849cef39dc9258401246939de20583fd247d39d63c796869ce708cc11c83229cd73c4407490d29cd33e540708f109ccf39a473348e591ca3e7a734c0e901ca3b7a733cf1b01c23e7a472c8e5220539961c781ac9cc708cc11c83289cc30d0c19440a99e42400c05490689cbf0bc417989a116f20eca6f8c14f1be126feba289be9cb3118cb624e5580ae103c0424e518de64aca727c40d080e41026eac2651ba9393607180e71dbd09fe152827e9c930574b6a4e4782aa) (ReplayFast.packedGroup 6 0x15ac9338895101a21844ca88710c1a319432c8b6d0d1a0ed4c644665b3261adc9f8874f0e8e0dcc356945d2b5a301471a86c51cd2171c33783d51d422f9c933889510c24f14487899510e22cf411f8bb70c1a1994bea971124aa09e48f54ea186e64fc45d682451d4247962b48c709d431b142804e6997724c6c63c4e358e9e56b4a2e99930e8e0dcc35b93f1180a32f42e3866f18f62eec5f3c2452636243c34e8be6980b4fc4637865323d10c161828f7a97b347ac8d28e3507e90ea633a826a860b0c146358305198e0c146538305075210a43758c8d18fa19cc9c698c71146228444f882124e261ac9e28c9b0ace49a460d8bc12b4e2d725e0cc9b198632e41dc893287530c146358393060a331c6538bbd17824e3437598c70b06228c450886d1d42208442083a9084a63acc74864b1936330c60d8cb90ace610a31dc3b90c76209449943a987522fdc6ca8bc38dc665f21d4cbc10b064c0c450889f105a49c45e193f10d6e36fc5f78c0509da0ea4c934bc3a606227c938983f17b12f066b18d5317ca1b9ccbe43158e160bac36b954a860b0c1418a8429178233cc6748cd70d9e15a43298717112620844208d050dce148c931898718520eac6804bc18852318462d856b26b231724b7c5831af50c56182831518da25bc6304315860a31b456d856b18c21bac18a4adb999a1bac56d4b61b2b64c0a4b7c65d27e210bc2b688b9097a1aec23993b7178215a45e2896f0eda36245b04bc18dd62f042c18d3297832f0c5c68cd895b72f0489e8cca862b53e4446925d2606630c5e14305860a0c542148ca918e6194c6418ca50ce61b143718828860b0c542148305193a31fc36785690ca6331438b889315b6261c4108841000e4dcc65d4d19b1ae08249b44305862a0c14214c65d27e210bc2b684bd2f1a1aecbc1847304aa39a4a3943058dd64c7c33983050b0619cc37591e50dd6346c1bc82690d8a10a4c578c2d1a32569c5b5531f98de194c2b594f9112a224c42b882119024c7c64591510992216415f8933000e321c30683b516d94dce32c8f5ea63f32043678717311a322a6bdcce117c74bdca8349fb8dd61f9e339826a862b0c545d982450fce365c1ba86c5305635ba3f3c3831b7e1f9c45389fb0e7235aa4fdc6e32985264e88187391a290c5618a937c87571964c21431593264c7c9c58315075637bc2b684bd311216e40d798de875727ec6bd4315a7162f8c18a93f1097a58a4b0283aa97c737bc9b986c517c54dce6bf86cf17c537be1228d3f1bde347a98fc245270235946a48def8d8a0dd4c154d7b9afe4c7c6bd49fb8d9e27ea5f3c7e321c52f8e1ba931a93f737bc4fd499393262f8c9c2938b26f232725f1cbe326e664e45f84be397ce2f8c37583790cda36bc5ee538b8b064a3a9c2d38126f235229c0c2450dd619d41c194c30692227c44695f29327173c4c9937d975e4dcc5df4993a6f2264c9b98c9c9327323c38889930ca62d3c49f8d8918dd4c6e2b5931aa6f31ce405851e9975e0cfc64551e586f236ba841d1e923ca13dc84153779ae240ca3d6d29b06ea61ac3d6460b8412182a9b9c58312952b6e6628c1d193a15a426481210a462b6a9b4c2dd26ea635cbc196d325663b4284cc4f709e642629b2d89724d618629adc9852589413e8198723209d4d66a8994f8a6ab3ddc7b987231e99083621d8439041a00d299fd1f5211a13dc8fd5269899249a299cc60d26994cde32e93c73236186237ec6eb277e193444a88932c32218442086fca6674efc977865516ad1bf6307886909e61bf2124c6d104914c9e38386cf099252f4c9647058cbe0b74126870505214c7e36285c713f54c6e34c89faa62b1b14b129506a623095cc1443af8dea0eba22bc45722cd49a636b926892530b74bd5486d870624a4436530b86da0dbc17881e3065145fea568f1ea2c310bcb4d4eb580923ad27a2cfcb2346422c8bf8f9122c13cbe797817f232111ae31f868c817711ac7a280ba88d711ac8544a158c7e2852984cd430a5a35423fac65b0fe94c1e7238ffca60b086c11291549c6702341da8e32a16b42d45584f5186622b82788d055061207e2187d17923a60e6c8ce428d9e220c3c1464ef5807200dc77a4f259a8a149c6a14d7d987615642af8d6d0a4e35f261dcf511875176e77a85db1e494bd6672852719c530ee68a852d1a45274e4e9852d0a42311a4e9cc3b0a4e30fa1a2c9d3051a0c5c1a2502ba05644c2979c6270c4a0212978c41728bd4bb620b97dea5bf18fc34840af815e3b4a969c65b0e6135669698d589fdf05440aa8feea20f5f2c88250978c821a42815d1390b2e44aa7a8c5270a42346a6c3d0f11ea2437a6acc25f084e00cc84b4a51820a313a1f5c3eb14a12cc64da8d87166216146ac4f6b9ed6441a1f5c3eb09ba137c81552d78a4229da965d2cb14d54ac60a892b0a5a314b4965c52714c94ac60ab90569ebb4ac486a8fa121ce41847ae90c2a57b09c4b5d4e07ac9a381cbba52aba556442295dc6672b0d27b64f689fea56343540718fa0a55744142c99106a54b329c2908c9a987b053c83046cd8d9e1b343688c3c839b109c12f81cd06494a7e36f96ec89d314b436484e8a19b195486652978c92024c2134d7d9a7a15646be528d845e3e7a942c6c529e1454e12a9152a507190416352219176488293ec0072bfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221c92e8761260651542b08cc8999715ccbc1843518f615846348bed191530b660f8c2d0a4e45d46658cd918ab158470c4c2d9a3633946a2856117db0de45e3c67321ad1efe0bb8cdd178e15e43df4bc799ba2fb43dfcc550f7d19be677866f178d1efe2b885910a8226ec2208c2d0f7e0de46774bc7866223d45e3444199c62fa4bd8844097db2fb466ec3692e512fb662a886d983e1bac5f6886d11ea0cc46724bed978a56948ba8bec98ab15cc962424186fa0902620c6732a4930b62b8855d024226ec616477d8dda1df22cfc5710af21bac39d889f114a1e6c3b0859f093a61fc95d4c1f8aba307a616cfff033e40ea42fc8eb0a42217a60fc8eb0a4236a2603c1890af243eca8c8d711e9a40cc0ce87b51f96422c2f196d8980b15842ae8d06980315842ae8d1497ff14847924bf38e6e2fba40fc383228e49fa1eac3d511d6207c9504be799be10d4324824f1d4a2e6a5f0c435178226140ba838f0e8206ac68e88ab0822459c3428de31ab12f7668185730ae23cda5ecccef1b2a348c8818bf497a333bc2208bf4979f15742b08c2c937315742b08d1e8cd731245fb89b919e2110433593d4979715742b18c410882339a39bc6eb0af219d439b889f0eba2284410844111d652fc6734bc989e613f48434bc180a2015c24d466b8cd605d40b88435259a093c4ea8b9b0a9e0fa434d845f09252ea6920921290cf409479f817f239111b6797901488635104236843125b601f44334ba1b27a43a25c6c9bb1df12dbe1aa8ff696d75aec9e384da8c2b630c3b6889f0c2a2d5a5a0c03307e52b6e36286d1188d292e0588d6e93b302c45f849cb897a197423949938e2a541ca7c8b6e913705dc065485981461d52414c0b11a3d20960588d488fd303a440d4665904a221cbe940cb8262032c7bd86038ade49e4358860a885315bc93c872f0d620ae20a4d521208504c60658f7b0e9a05240658f7b08521d44674856f2f2e602c305942d079e335c0b880071a02159c0988603185110a60a480cb1ef610a467187510ade5e5cc05860b285a0f3c6668171000e33b42b381310c063092214c66508521d44c0585830ea215bc3058171000e04c4929856721a6307a214c66f19ca15bc3058007184610a45e2833111e91eeeb488f1e8ccb33643a8856f2f2e602c305942d079e05c4664800719ba04c42b38603184105260658f7b0e9a032c7bd81490c77001cafd460b8cb61d4439543a98dd60de41d498c682930524214c56f2f2e196c3a8842925a64d1c395942d06d2191c35682dd25925eac9f2841f2ce627541f782910c16077431444999aa20c0c61a43a9a4d2227a0a4c14904f31d44c0541498ade1c2c0a4827917f22f6c5f8865b0ea213242b3872b285a301c0038c010dce148c5d482eb0f7509e60a4856f0ea25e5ca1683cf04f219cc1d484990c76159c929922d0b060ee45f9463b8cb60c0c3958007174112665eb8bf517fe159c2c18b4087535ec432d89cb0e56001c5d14279979e2f74a088be0829309e4122856f0e161d44397942d0932199433b83a906ea60fc3f187e10f8a20843f4842530f218ec0a48d8c8c77159c31d97b916ae04841b38c548fd350b469a8d270cb6171437384c90e560c540038c30875319dc122870b1a7e0ea46d246659aaa35946898d5d307e159c1dc87e1104224ca24cc2450e16352468f8d770cee0ea6212864f0b8a226cc1f4279870615bc3a882790dc611d213ccdbf0fc650b432d9347084609e49c58d231496362a13ccd0f31d6356a125c6e31395032e1258c6b1ef6032c1d48278819709e47bd998d1ef609e425b80ca87c73d6c90a817f207d032e7bd8279049620a49c3843501962af433285c11bee06ac878836f05025eaa065c4350932173c4558493019e032c1f483e3173600bc42c8cc7193631f42b38bbd0cea09149c383930fd20d2467d8ca7103a2f0242cc56d1b125c6c2374829833a2af23f4c36d21e119969c38e71279e4f5497e92731b7e2ef21d5d2b33101092e7bd827904960ea63a7874703562af2125cf7b04f20ea41258cf319d202c426485691a0a64b444a889310ae208442083ab2fa6227466b88590c1a5abc680424b875209e47bd84b71952610412543abb2724ce444e424b93b2092c36283ab0ad64fd444988410cca2fc429199390fd22274600860d2d5d1996329833e875737bc5ed424b9afe092c6038d3f0d9e63421d4c2791ef612dc1d498410755135ebf084d68757199433784b7093227645b58adb27ea224c44688211082497493683ab171a2f1a1d5cb8d17965f4c4c3833117920eac5cf43a984f23dec25b9841096e27641d4899310510ea61bc84990dd62dac1d48bad29f22aa61358aa9111920a65f48bd317ea1b3cc96865306f21b8c446882915534a6c55449d9896e12642b6978d13b2093cbd64b6b8aae15a42b58bd1130a1db479b8b6a90e30df45d5466f8dc61bac67746658d9e1b14672430586f24bf213ccf7b060a1d3ccc995ad28ba1ab435b866518d6329c65f8bbd27e231f413c87e3307d09e664683d5198619c42e38861278a21c44ca8b5d0c1a32e4bea97110fe209e4bda8bd88ccb1d3c3a3837333261adca2e95ad0cca318464193f10cde2ecc362931b18e519be5fa8d8f1a4619dc2e38be68ccb1d3ccc986b70d5a51749f8866518ce31746348c5b0ca6) (ReplayFast.packedGroup 6 0x14e2095c59721e9027e095809f05aa05dc06585910cca274c254c54122610f5612886691e1a192216ac12b0e963fc416a889b013e04ac0c4833d02ee13c470f90fb21be30442bb83d5086a230459684a9071e06ac0d48be11f3222ac82c865f2f022f9c3459915219e3e4485f44a99e2a00dc21a90df2eee361c3458687308243d4455849321fa1ffc07481a724d608a42058ec520b254340a784a889e3027c44d82d50b2256c42c88bcf0aea274c8f8445da3e613e484542d59fe2226c2c8809f05aa226c2c8809f033a56c44e993c723e630442bb8c0c85ab274c16a43d5a2a230da02fc0f700be117204fc12b013e13c419e859f07aa3dec06594030d5a1d121ead45d0b2219941ea459f825613c444d86650e8e368433544f1913616442cf866f0a8213c419e8705066209a464c855d10bd116622c905e8e0b43ac23a859321cd1a8619e90de8cdf167c44d8ff10cd70cf42c890df066209a42a0954f1931167e095874b1fe21ed444d8591150256c40ce809f278e35c42cf90192346467c83a812109ee32421eac54120561d0c25883d48b3f0cc42cf82690aee322a1eac6e121de0cc41ea459f866209a460f8c988b1f476c8d2839b2301027e095809f0b1e1d347bd43d584d2322c64c8cbd0aee0f522c7c12b0b1e0cf42cf82690cca43ba2cfc5910a82167a332c19f0e8d167e3a381a9033e41a489c84f72261163e095874b013d140e1988c9889eb13c445d84ea89e31274910872321f6165c87b44eba24a1c8c87a44a3a34664d48cf44758eca437a220c4f109e9027e23a889b0b22027c0bb836d067a5ed486f91a3088234946a9849f233a113e917974a888315dc646409f825611d444d8563297e2254449888d101a210494d81770882158c6418c6118e64a6421296b50ca6127c5a9844f1766027c1c7870488834994645844118f511d644d8591067a11d4bda8177086a0db446091a321be4f343da919f20ea13dc653447582560cf423c889b0e6a06242b194bf1126225c420879f02ee0db40c081830242326419892652346437c2c7819d107a3edc3c096d884d30cc4652412b84d204ac60e44418aee36ca095c2691952226c09582690ac652fc449882111d63272095c2690256331a134c2691136128c0bb812b11360db4220426982ee04ac44d84eb0af211d41348503297e223444b929b0f3e512c6718a3d16fd140e275812b113615e4678886d1b2913ae095889b0b221d4c095826906e247ea134c17702560db444d85910ea63a7487f826909d610d49eb91fb2f0656d42bc91a506622f62275c4410afa15e46a8886d19b511062c8923484d304ac44d844109d6155c99d82690cd652fc446889725361e7ca258ce311d22fa2134c579183e1cdc5f98269178913ae095889b0882155c27585030242167c2be8c828b3f0db466545039a86338c6b6857d0ce60bac1bc86d1292e4532275c579183e13ac981889f0eba52fc64d44eb99b209a46a3444182560db444d89bb088211d474990f920624b140cf812123ae0df45f444758ac615746b6444186da1bac2bc8c1f23ee158c5e589a926b62fba095c12b11350f964209264825705dc09542d380d22732123d801022104ae1698c1d05a632a4169812b0b2249141238ce91a0a23ac1988664848f54e41238d7f17e20cc4373870129165ad2123c8eb103a209c94d87d52d6a61ec498412b82560b4c32d8591248a15041238369319643dc6b8902f0242347c0538b82848f537421a97c3067a22b4647412b85a616442b8812b1896315cb94852706d22f7461c8577188615040dfc55d249904ae2b882d302565ca41b492c5048e06fc6798d9730be2fe2123c5910aba04841238541137641220dfc12b0ae25ca41b48bdd085e331429386e732ce221c3b081bf257612742d085771a910b562a090f685a705dc22082d307ca0b542758c25174a11d43718c4689d70b545e786eb0af21cec4528761290e515461f43e585a611041f284a38af230421f2cc110b222f3c1f2843513a6150445e91f287cb0f942939455237a21144218c2124e249743e643e5985e301c61b42d389d61104169857d0af25ca461a8bdd06d10b4e1698c25251e2e92169c2d50b3e15741698cdc85ab0df41bc8b9e85a72f74375818917460df447a83e51142227c45288a7105a49c43b0876307420b541698c3f0a4e0cdc2d08c231246247c61990e309461aa417693530a061e5409b44eb885e537466e444182ee110224cc3310dc623d2220c7bf093215e44fc8c010cde0de44368bf51a462f4433a82450d421a5c37086e90692363c220881d2abe048427583b91b1527e62bc857d0cb6164460089f9199a33bc66d84350a82338ca6e98d506d263345b149f990da348c6a884351ad653740908b872a3e314c51e486d8dc60cc4175837913f2567224cc7bf093221b45ef8441024230b41b48ccba6ee43ea616c435178215cc79b89bb209d2f7e61683310dc6332c47a85611c322f7a603cdc5260512662c88c0719be0da4600854109322dac9aa91f319cb30ec05395a899bf301c2b99783086a30b41988ccb0ac238646414ccb999a34241bc925f12cd30b66918561185912666008c2d09323864af38d148933336c24c8d42985b348c6778bed1aa1301e6658369185a11e46034ccb8dd615ccbc184351996149ccb3917510fa)) (q (ReplayFast.packedGroup 6 0x2e41fc840f013e05cc1af801f0b2213bc0c482b1233e41d480c919b020a138462740b9813e05cc1a585a9033e145402b81e1035e007c9a28d9d05be08ec0bb80b886bf35c41a5416f86da05ba0b9cff106960784b1a8f8701f6027c1af931102e50d7e0f0834b06be027c00f934509de062481a91a5211a21ac0cf819d0f2a476c7e687812f86071c1be82dd12565c747a7435f83c25a3c1a5cff102dd0c868e5902702fe3d020f0cff103c107ee8fc8f4f02fe40d20f0c1fb003e078217cc4632dc50ac68fa903523c613842814173833e05ccb24835f0d7218820fdc16f1b42007c03941e1833e163a0b7c01f21fd053e0a78bcc82db42f48c2915505523ed207bd34b0866093c5cd40b9a3b623c43e8405f8c821a4a00fc33d003e027c02f80fb2b9e066c6b8851500ae02e4266927b24ae5e5cbb08177130a145c50a96e30de60fc4ad7875106da0faa05cc09f003e017cae7819b0a2a06746b8868b0cca16bcb508753143222ac7bd96e309465f0c47485030afa377a02fc05f003e1a2c04f80f7171a02e43a885bb1b4214f429f97c1228502e604f866500be03dc05c95211e3e2e84be18ebd0afa49ec47440b980be03dc00f868b244232bc05c89bb0a062e8207bc05f003e027c07b97612ae5017e00f86810d0e1a2c04f84ef00be07842c887510b4e05b40299287034e19bc73381770aa226141b686491dea43dc86f90fd05621bec0fd87d530e505b60f085a7013e145402b87510b22017c00f86810d0e1a2c27789bb1c5205b40b790df21fa08a42a8977d130a1924b7185031dea43dc49882b1108643cc29c90bf09c220e40268de526a505be02b836d22860dc4889816f07c20b749f641fb84523e2a0f2d3a12245078602f86650ea61c8c0f0952121be19943a98723003e1a2c0bb8a3d16fe610459641e18cca1d4c391801f0d0e1a2c27a90fd126232ba02fc01f0d02199407b97512ae6017c2b6875280bf15cc07b805e838f1d14be1405f80be5f9200fc01f0cca027c0f0865b0ea24f0493d925702ee191c21d817103f60b4c7c395af0336113c4ea89c732aa1c741b48e41038e0794a67862883f707ec04f801f03c226ec92b864302ee4f0419e86652f82275417c8b8d17423fdc1b497c31a321d1217cc09f003e07843a8925708764f0405a9673291e0be20fdc09f003e05c492b864702ee07849e0865b0cca0dcc0cf81ab03520e4c19082c727ca07ec4ea820903860d2c6f68b8c86970cf43a8843b0c865e5c93d9691016a59ccac6807d32aa1c741f8860d2bca1454370851f13f20d2c875858d195e304c65985fd22ea319a1a5d7c311d217f43398c6725fa227c938834b195a0bac5e749f9867a43a469788e8939b406c0bf8f34938f1cccac885088b1b165487242f9a4423dea0f0c01f0cca027c93d925702ee10ec0b8836d05f22e346b8819b0ea616d42db81af03620cf428a850903c20fae14b83eb0a050be61b686430c7e5d84b488a152caa59cc2c682f900fa01ec96f8beb0c52125636f94ce852f4064799817f2341047ea1c975281b303e44e3401f93f2199404f818902ee154406c8a8f178224bc4c2811f0cb615bc3918649067a26ec5b18393139a64547c395af033a066c14b849709361a14b719409003e41543b2883d0e8a12525b1c98532ba35a208fc66502ee0db406c87530b5e2af40d589cc81b3027c26689f90aae19940c480d90ade1c8c19e89bb1ef62d8c5bf8f872b5e06740cd844f052e145428b86f307e200cc107811e96ff0cf48bf90df16d35f0c2be88e896c703642b78f7b0e4627e4b3f95731eae523c09540d9813e19944dd89f902ee0db43a9883f067a16bc2d590df0a06361c87b81a90a2a036487984e11fe92cb61c997c30e8a43c2540c445095928f619e8d910a06437a50cd3c1013d27e604f977d013e19949e08752939b0cf46c34765a3321d948bb412ba1ee04ac87d49a980ae0e9c5cd4981aade145210bd0ad2176085c8574931a1ee1bec86f4923881a101c888491f8c862852145c2770516192247ac03509a23342310c51500ae260223bc47716d25faa284c6ad0d62145a281c503181d08165ce8331177507760ee8205039d0f3637186e91979078602b96e3081e0e9c72a92e9079a325c31081e12e0d13c62788ed88a0f1424283447b88f63f42474d151191511ee23d847f1fad22f683290d921d6431c7c88fa490df391c98381511fd5210e43788432486101c90d48bb820a2f32456c039007a3fe2443c8712246101488748718812100c888486f881221ba3dfd1230df644a2337ce0510e1125624a98d51939047e3378f450b2e1efc08f4871a1ce054c7fe486f8806102c913485fa5f61de2421c405081a487a16ac409094e4dfc16a483d8f7e45ea413c039007a411240ec22730e51f5602680491f5519be8ce908522f219bc7e247bfa33e421c7e38f9122bd1ede78a9247219d1d967e190811f22456a1eac57307a91d161bc88708e6f2864719466f9f224572335cf9920b242fc3db90ce8ccb027c3789901313a1d2c3a4836d067a19940cf866e8ccb027c3a58d29130a1334c4e86f132021d241b9833d06da155c3328575033e4b0c11f90df0cd65ed41318501181119ae1b6866a8cdf437cbda886f1d7919ae28181211fe9199694395210a2d167e20485ec89e30e6c5d042d58812) (q (ReplayFast.packedGroup 6 0x7de2c082e0822b045448b41d78ae24aea0dac6c50d95040e2d9939882031154976408d856e040202ec4f7086d013e2b585f4800b191c7204003800a000a026c3ff07b900660bf8e08802f00ec00b40158c861aec2aa801500d600640348201009a00641698014809b006400a85af0099006600a8019009d01363d78b7f00ae015402985cf0099013e5bf805700aa014c35a86bb0b9e2f5469587d9062626c200cc01516fe015c02a80530d6a1aec2e78bd5003216942d5804d8fb20c4200cc01500a2190c02b849b0d761ad45ea8b7f00a617342e780190b4e1f644db89ad1362262c30781d68033005435d86b517aa01ac03785470b81005602e801500325a3c027805d0d160134081808d00ba005400c92e1195e57847478e98809f3a74026c05d002a0064b47805d009a017400a8bef0206023400c86b525c232bcb2f87230ea61d249ae805d002a2fbc08186b5011a00649708caf2cbe1c8c3a98749009e0b741b089850721040e046805d002a00643448f7b25c226140da405d802a006402e85d70c7a1a4402e80190a15023600a80190d6a1aec2a09693082633da02ece1f2cb2017470f80150032040c6fa86b50ea61d24046831d1b41023635a8749011a18f4322829126b9040e04680191c5e1a145f4408d9fca005600a805d80322f6200ace1f002a59643d5836e809f15cc00c86b50c7a17443464015809e0054026c68b1c5d00562b9801500322fa200ac04f2ea2013c2e685d32a4e07dc35e832b07e20a4c16e833d0206173c322887b011a0ed416c8261007a39bc4a784811be210f402e804d1c5a384400a876685271a1c74e41f7b29a013e322863d0f3a013c25f829303ee2f9a25fc79d0c7a0fc4348404f9c5e1c8c00c86b50ea61d249ae87a91c5e1e74439826103d21c8c31e80190d220fc42ba843d220212fc918898528021cdc0a58ebb009e2f84046803d1c5a184c3b387731b6262b46e448739c5e1c8c31e879d00321a441f8864505221ad43a9836f06aa1d223cece1f1c5e1c8c342801917d221cc2e685d30f3921ce35e952f06521ea600c86b51c5e1c8c2e8c7531b421d221f8c0190f5107de35e85cd0ba60fc40fb450bab5e3e1c43940199b5600642d3863d0a164d8c346450b8c7a57221f8cbdf064d00662b780192e4200642d789850f563a7435e836d17d603ec8ee92bf0651006670f80192b26170435d86b50a2e00645f885cf0ba2142c52e83f707e21a1c7078dfa87e3191431e89bb0f560c7491d401997e21ad42e785d1130a1eac5f9801914ba4c94acb83f101024ae25f9cbf506de2fcc16e974e97eb1aec35a85170c8a18f41b7836d052207a45f986910c8617342e785d12dd218a4249807d28012fce35d86b50a2e02341da85cf0ba229741fb8de697e33f945f886bd0f5641425f8c56d2a6255ca5f7c2392a8d2fae31e869297d338cc2ba4be79cba02342e68db71c72375474c4be19c2a039c6d84bdf811a0ed431e85d3046a5a62027c04f009237423cec2850f392f7611b832497b326140db4bd18af215f44c54bcf89c2049a3d4c7a90ae6076a3d5c5d30ba205ec4cd40158f561ef400a404d809a012c6fe4bcb85124a5a5e2c2251cfd2e96011806b02592e8e32d960e973f635497a4b7f80de01b44394b43a98a0ca2105c7791e36082a319c0ff0c66020c1734b2f86fe4a12596d51511f12be6114821b044244ea51ec4271e36097a50ccbff261128560b595bd068527e69828e30938f5b1c03949318dc6367a478cf5115812226570852715b120e65dd8bb30a4e2ed23eacae10dc62b923e8c7292639188631085610ac62c02332c9bb2085188657c856b165d17f633c98a68b1f14e47fb818b1dfe3daa29ccedf1f4500a601580210052094c6b044a3882210a224ac65f2fca03e4b3844658a423292214c4652ca50fae34a95cb0d250f8621a922e86bf1974ac3434b99d64582158d89f092907869588c3d21cd06d607d81b482df388457f401f867a007a05cc0e31c15027e86f8b6921f5007e05c801f02de027c0bb81c786d21cba04fc1e12b5e007c04f81c708f205bc05c84ef0312066c6b8819d2e3a0fac0bb980b06d2564428192ad07a262c20f0c01f02de43fc0bb836883bb0d541b441c7869605bc05c801f013e13bc0c48d7103360674b8e95910a2a602c0bb844f2dc60da415891cd204e41fc7e08f41238221ac23f808901ca5a7a0b7c0b9003e0d7c9b3816f085205bc0e381b1035e007c05c8669013e066c2b7872b268e5e5c3598d3b30ea14243238b9b08262bc40ee83f0838f0f840b7c0b9013e15cc0e382d32b22066c28a816f07ce10d45cd824f2f0105be04f801f0172071cac8819b0a2a0d7c6b8949d26ce3dec0b7980b2dc650d45b492f8838f027c00f80b90cd20d7ca4e93672f8207845b1910d038e43ba1f5d0271e8241fc4448fc086bf067c1af83e18172007cc05856f137616fcb39904286bf05dc04f801f01720d2c9a2843516850d2e04f801f268a07867bd913916d243ba0b7d7a90a0646c205cc1770172066c0b74173a3da11fc7e440b99fe2027c05c927b003e46940b9834b035e078407d809f07c214f40ce889101720d7c00f88e9134e015c172971b03f50f8605c835f03c20d2c0b981af013e007c28a85b900ae130425e82e52a325b8c1f540b9813e05cc1a585a90a2a) (ReplayFast.packedGroup 6 0x295443c92f727e9142e52b89e10dd625ea22ac0b10b8110de36293f5111a497467093610c250e8632a865313e5013e02785911136170400f8cff02ee4a8c1d08c7d271a10dca488cc3193632fc0e08cb8886f4e3463e801f19fe5a441b7929509b20e4c370984131b2228c65f8b5d18d632342e3866d27890e8600a855703020f3407b8187111a4974c6182d903ca0dcc9b44187aa0e539ca7c8d1a81ef005407b4181802a155c4c98895111a215c92e83cd31860794c2082d906f25ea46338c6918b62d2c0c085c724de242c0c38c6485b34c5c97e8673191107963a293171771061e11f86592b0106066338c5d262e0dcc09f40a58cbe04d2027c0a515c6029402785c105c213342ab8ae10dc61b14a838895111a218492e98b3030e0794379851703020b163718ed325fa19cc56a4181802a564c37984cd124a005419e88f115ae2b0409090190aa206020f2c5570d8a1b8cc599507112a215c0ca81e518ce1f9c58641e5aa0e223492e8ed3262d065656f855115a6064e00a8ad7156249bc99e865915b9061e00a8abd151e10cc32883d3030e2ac4aa88ed326d20dbc8784187802a2a3c21a88b30c92196456f886915b906063e898a6814b013c2ab8187014a0794371888706fe13bc2ab8193058a227c45288a70f361e9c3b1818103060e7c1d0803902a6039c19a8c8d0b1222ec0ca42c586fe5184c618be5002a34442a8978316f65a4436541938dc60dfc2778435157a2a3c49780bd058a227c45288a70f361e9c3b181810306064c1cf83a10072054c0738105066a2f32162c015262e630c69c8c032a1a5e0c9ae8759172d079669e837f03ca358c2c49461222a0b6489341e5951e19446d383d30bbe4c5ca9a82cf113e1834ba9879b24b22e62052c187009e13bc2c8855706fe221c05286e30d8a541cbcd98b3111a225c1cf83a124ba1e8c3cf8337066a51840c08183058a00e407388ba814b02941bf8d1b325a223492e9461262e34dc68740a586fe13bca7c888d112e226492e879f0ec6518498b8181030649641cf83a1007202941128153086e2644b8b81e4886f00545478d79172a2744bbf87cf0e72319a16cc445301a227a162c1831d6a064a0c3d1ff0b8105bea3694f8809f155c2e0804f02de061c1708ad907e21c2410882c516222c0458f93030b06132429188a11d92489417e83b9159a524459942c58cbe1b14a8398b3111a49749818b0515e62ad415f82dd3109084659c8b1d0422174a0c3c04f02de0b142e085910aae061c22a80150aa25e0c1bf86b521f644242fe8396830f061c6a88d6b1b2a0844a304187910e0dfc2c386eb225e4454893873b007a227c453875d0f361d8c1d0839f044a03ac0ab853b09c2539c0c384451a790b162e0882505b2161400a88250aa25e0c98682c485b364e46b742c5a65627620b7c04f0b820b1417080150aae1544b48816f05b22c1c5538af716522c5433994f9084a1db440c889515722bac406933d0cf6196459242d9802a0b6421b8583160a2c445798523130e029c7a48b0b0e6e0dba16cc2d91af62ab458086bb163d0b665518b050d762bca0b7cb27161e160c0b742c5809e17042ab814382860dfc31e850b0b0e16244c98b750c8a34220a1ce711052173c4c9404f802a10d455e86510c86050c2e082e1157a194421a85570a9e0254027836f02fa044c87d90f720b213dc5758aa7162a0de45c98b28809f00541f896d30d7a013c9ae837106b2629c49286810cb20b1416c8aad16022ca459980a70a46649216cc9931126225c420879f05b22a9c92c8af685b3148cbe9832f220d0b161e98b1f16320b6430a8895156e218416288690c0a2c6a027d6d3009e2ab45808b2913562c7a027c3f10d8a264cc5988970f3e1cfc32c879d11be013c5538af7164a24040e8875e8f3b2a9492c8af48e7f005499e82b515662adc55c86910c1a0afa39bc659314d1af659c8aab15fe19144c946bb814e148c7b7416f967205bc58e89931ede3d8444b84e1300d050e00a8651157a10d42e0859123fe050c321c65f2efe0ad466786912e3e5ba430f85ff253d050e04a96d302860dbc0be810d21f643cc87b85872a1a3fd42708d14828700542ab86432da602f421a84790286161c1bf86bb267a1a0433c8e6b0d7a34945c486cbaa1a029c9ae8f168d7b221c1bf89932f3622341cf87a3065e0cdc19a87bf03261cfc55f46bb8dc61aec5fb8b890cea270235dc6e313261b14c598897167e2f4c3cf9258828700540bc85570c8610d423c8143267a19e435ad12f32da1bec89b46438d6a161c32146b59ad62e1c6ca8d23325a1916053946a8c870dfc31ed0fb26ba44222e7c8970f3e64e44424143802a50a4ba7807901be55f40a1882721f621bc89380cd26ba17f488488430b9e4e841138ec08a77268c29d42838cbe093416e82831045184e510961b145517d6bfc912e8ba72c9c9818b0e8ba3194c597447788ee43ea2e7d067031e44da2e6c36f2fed15ce1bc8a1c809f2b2457b804f1629142e2c493e0897f541c57f448194ae298452f8a55057e290a23bc1911f3111562c48587190510de553858315450fc637186eb164d0f763a291fe862727ac13589dc862316242c38a56816302c453742e181622c8216ccb1928f22c7a134c2691821047e49e811e852712bc23b42918cea207a100c5912489)))) (q (q (ReplayFast.packedGroup 6 0x142ea118873064d0bd602785ab05ea0e545728c6d06ee443217ac305009e12f425b85ab05ea5f0c19e90ee85eb03dc26685570bbe1bcc05282f50e2e22543e28551104e4bfc12b86bb0ba2143c163935d25662402240cd0f0b122bfa182c04f097a12dc2d585910aae20c444d887910f605dc2858883060a291c2c18a42860b142c43d86c527ea120444683b524ba0c12441d2510a46252c51c487b94ee293c5358b6114bd21e63838a7b14de2a5452986e70a4613244c389731d9e2a2c44986591042210417e8f5f000e286a439c35510f121a698885d09063013c25b85ab10d220c4439913890f30d642e8807290e72b642c18ad490d3013c25b85ab15ca20c69928827208120a6014948121fd1416878850521f500a689c802920d1209e07994008053063c8864015802a00a2412c0152b99207e00a8b6681b3005406c4495802a125222bc01508ad1fd600a98a68a0f0054283428b802a0a2a05dc01501751f9e00a93688fb300543fa47d1802a3c423e7c01532b91efe00a923e84e3005413847af802a459a3d5c01526951ea600a92bc8f4f00545e547a3802a333a3cec01521511e6e00a97e48edb00548084281802a0a023afc0152f0d116600a8458851300541444287802a0a1a3acc015137d1cfe00a8dc68e6f00546e0427d802a09f213ac01504e91c3e00a96ee8e1300544a94097802a025a37ec01515750ad600a82b48d970054af2410f802a043a360c01532951af600a8d608d77005499e46b5802a5d12340c015258919ee00a95da8c9300549a44643802a4b0a31ec0152f05189e00a977e8c2b0054bca4613802a5d6a302c0152e7517f600a97328bbf00544924093802a024a2e9c0152dd90c2600a83088ba30054b1b4117802a045a2e7c0152bb9170600a95de88cf0054233435b802a0d6a276c0151105115600a92ce886f00543244313802a1b0217ac6550ca62dca027c56d009d0b8600381e712c5050e5f1945681ef1b143678d7e809f03dc0a1804f0aae5b8c170845505ea1334acb86e1145e19445108a1f145a19cc21b83dd0b120c4a17ac557009e050c17084552dc60ed432882f514f22a4c5368a611b3624ca17ac2f509da0c14450889f10421d744b98a471266293a182ce270b8228e452b86730609170698185c114be208444995068b8324cc9818a5e8a770df44ff450b94ca29544fd8a3685c3013cb71814305c214ecacb86e10de605dc51796e30aae19445fd850b29ce223492e82d88a7705dc17081430a7629e45498a6d13d6148c2c3912e8a77050c170855705e90b860a1845484231b8c516414381ee050a0c9c18f20ad060600a87411d7d050e02785910b825b8c0c08143003e226c67f95970a2a4b943709593027a29c4738817718fa4e34c6c88a3198632fc2e3866d193631ac64681c1278a32e45ae87f103de189c730414382862b8c0c0c015009e5b8c2c885570326084400f889b19fe565c37082e1030e22340c0925d31861544bc181e485c34a8c2e042118326013cb7185c10286155c1708651097e223492e82c515c1064e0bb804f2dc617040a185570faa0b8410895970de612fc44a885715c22b4c56b8adf227a15440c942118aae013c0a185c105c25b8c328821115aa25bc56c44bfa9f212fa28bc01f067a23c486f42f78d8a1bf2158d0ff06c20cf447890ee8287005402796e30ca206242a881432e3e0f241e7807d0102500495c85cd2f06605c1cb836d08ed050e00a804f0aa2050c32f92ce828700542a896e30ca217040c485570a2e095c99e86810cb20f3c1e8803300fa020ca008143058e0bdc158820e8a2f00540bc85c10aa25b8c32881890aae4c340a185150732050423b80810e6e0f42282c18f20b111de23b90f0809f013c07bc74f0b81013e2ab804f0a0a17040588517145e02c407b83dd945a1b8c510867304d605dc50e40f7957a610449780f702ee55441b78a1f07ba4a5228bc557145e0e8628583a10a2e293c4ef8a430b1235ea28bc973111a497428b86e30a7627843398bfb25f914eea308a208a2f27a4a308a5e8743005428586cf086a2a3c28b8a4f13be2934371837f0cda1c3c135864b07424b3c519451788f213345fd86530d9e1c3c309450b93c62914535837f0ca61b8c362870f0a2e2a3c5344505809e155c22a8a2f05ea13b42828481149e291c4b78a428903389c2408a570ce609ac0bb8a38890325cc446925d11262104713930314be1204291898724c6183452d94cb1421141600a86cf1c4e610432883d30a0a280433a837d315e09ac4f9977f146514167138973111a497428585053186281a282c97311262104416882103121324282450bb186282a276ce27148a299453586530d8a1c5c446925d2606630c52a984114090bd629d82f509da142c44f875d12e6277c2c48a428a17142c4f2946114ad142e2c3930313c113b671384ed149e35ec52144ed8d9e194c4b9962d0a150bd655e865107a613b417a89df0b0e291a17ac3d3086a1b3c713865312e62254449888d10ae49742e789e506fe630c3878a0714ea0fa400a978313ee02545c88a39267a266c32c82f5303e0edc53945cf908220b441084c90b0e27a4282c5232f72498ca8b850489db389c2e78a4f13be291c1bf94f3106213b22e7c6cf0ca62feca69453b93c629145328a6b0b0e174228bc9e3148a) (q (ReplayFast.packedGroup 6 0x4e61bc885a8173062c05c40ab862e5932007d0dd0462003c86e401d861a0c4a007d19511be06747da80ab231611fc823801d231e05a41dd907308c20624007814d020a33d48c4805708262bc4b788f312db21dfc3c9813909de150a055c19f230a06747da801d231e05a423080fd083a39f4042915505960aa4481401d877641cc0c4800f09ee06740cf8fb508b605840b3901710d600743c8879523161dcc3c080ab1e62221cb3f890f032d02ae80b918520e611840c4800f01120384b6c892b0bc611e414c9155245e10f4055820b003d116eb90819f230a06747da83bb20e613dc28f8461001e405c082801d231603f422d80851cfa1eb48aa82cb0552241a230d0dd001e3e1a22dd01707f2107420b8411231e461cca1918902aa0e9424184f307ae20043c28125179e112e17d801e8777066c118c1b7001f003c86e40c3883e08c2007c00f20e6004e089819b2931003e86e801323160eec2258fb5208e030c8c9800f08b6405c0a6810508c23cc47ab919519ea22e48c4445b8186004cb6585b8801f237c06191930026462c2258fb50776003c8c3814d020a11847988f5708b6125a225c013063e112cb08446f888e05fc25387870249112e387831f0922003c8c3840f0026030c23796e28777003c8c380132e42405c061919309be463c20c83bb0e1e0c7cb89842b08de4ff21ddd721202e4654009918b1f6a411c67a9189001e461cb9090170186464c26f918f0832004c1d383bb09de5c54b6b43bbae42405c8ca8fb5031a004c8c5847f0b22162c43540c3ae42405c00791870026462c2c885a9232a463c27b840901863ed4823818d11de21ac8c487952dc6201421e956081874654b909017231603bc0ce870f063e3cc423c9007018610f4bec97128187102427b8105029a129c40b87930275003e1da9721001e650c2d48196801f5c8480b814d0026462c225859109ba003c3878f31200e00648c985a9232a22148c7400f8026462c26e844b080616447da9047094e205c40987f70ef60eec00780c3031a465226ec479063e3ed423f919488c305fcabd970c889710f4222850a8027164407e85b30b5a46548c7919302a213dc230918709ba101445390171176313c009899d087a112c285cf571e6111868ca85b3231e13dc2d691930b22242c1d39721202e229c206890f232e3cc4230817f0d6a142c0c4818d090e3ed2487c4631ead242e8ca85b3231e16b48c9859123120ffc45388dfae42405a45dc1892e55229e27b84df020a229c9cb818d02fe3ed43878f30914f137c5284887810210a4443919288535a240ed8429002b197c00a4887a32a164c649488589ee12b2441c23d12b121ee9a28541205521e632d86ba90e7130cb3846cd8d9a1c5a434c37f1b5d024e32e842b2786024c138964a907f137c29a45e38316178cb6148318842021411e99168b7b013c2de48298b0e5f4ca959456904b10749bd481d965a21aa3d6c05327b51ea6bb58ba28dbb0d9435046999c0e593411996148cef013c2dd439d86f618d206ecd5722190266a3b809901b9099e44c8763112a1f141338dad0739173637194fd2a564aa228bc0310db9143eae0850e830b1c8c41f81850ea51446257842b092e19743a787a925d5143e3a28bbe84a7094c915450b82a2041443584df2d3912fe3629626892b10842358cd48563013c15884bf28ba3bb4acc8f130b4a1c34cc984950d725b2c4ed87470a160e44494836f064e145a25fd45d1dda3c4c2d294b30e1a1d1c24a84bf0a174d4417384558cbe154422a44bf872224a415d85cc8563142c4ed850b0aae15b428782b1097e225c3cf8a9d24b22b4a287c3951da64432285c04f296620a224ad15907d511765ed8c311a6a5e145b943dd800e55121d0c65f08a90c164b68b8500690bd6570838518d10b66907920109c240f2162c9290c7a12349ba42838f5a223204cc099086d07961a18926809f15bc0274195892a1c82027c5910aae013c2d58185032a56b40f29901096e12f43a380cb06e627fc5178a2d143a0914a838a1f14421a6444a8677121d07962d58c26839741044ed4195832a013c2d5818528ba154441381cb2e3e5cb4c2787471c8a0e4431e836f0b9a2b648418bc908b9072e3a3835521fd061e1b6828306dd06160c38185145d061e2b68187030a013c2d58cc72cfe15440bb8c7d271a072c31e836f1e9e029c5ae41cb872644320cac4b7009d061e0c28ae3009e16ac0c390ff06fe52048864187998e06160278557096e06140c383dd1461061e0c28305009e12f425b849d0aae007c0ca8cff079a05dc2a88187112a2234406925d3186079416c863d06f22d2c62e81cb18b506560278185003e12f425b849d0aae327463f8c8f0ca64c4c44a880d26025cc449d8b5f076a61ba0c2c305009e12f40c28557074228c20c2c04f097a12dc2d582f5030a155c1ca8195104e22a425f92f7058906561ca882711522b820c2c04f05ea12dc2d58185067a43bc89c88f10b1223a20c2c04f097a0c1417a80a503b613342ef86f30dc20bbc25b85ab0aa2209c0c281952b26142a0cac6c50aae4104a83889510ae62cc0ca41cb8ca64c020c2c4b7104e13342ef86f305de13bc2618591030a143cac992b90a22508c193807f029652041ac886903960b244128e4d1d9a282488590d1103a4412287d04115c1) (ReplayFast.packedGroup 6 0x15fc0dd431580d601bc2a587ac855f0a244d2852713310a26c6a8521136d09c603580690365090e33988188477195438889fe846305ec0bc84350cb210dc35d88b304b60f9c18290530935075608c8fad02f9066623d8d32819723fc83885952c4502de013802d006200cc12f8230813703e405b4093945a31a44a3801e8123024cad6809101361d2c3a78cb08137024cad680cb0e96164404995ad1bd61bbc35c80d3071e60d40bb84350136230472495b51cc9032e048801f145e3134049c0910126032c9e381d50e961d3c0bb8cb1033206aca4f4199977a32fc33885c719860abc635861907a61974215936524d6329c3d385270c3a32e4ae38199193507569e3842b269a1d1c9e1934504764abc13893648197075435680cb2f6e15bc7bd81d50de2032c3a587a90e8e0e3432d8093048610d400f8437269e067c0ba836710f6097c25a8b408487075437086f101961ab4bdb874b0e8e0dcc1c685410aae196c0498189144a288c50e8a2b143e28b44ff85270992171c1228315035221341a690a514521f84a8b8d30819702445de8093197e19c42e3817703aa1bc412182890b22032c51742898e8e02446538cc302ee31ac65885271ff660fc2ab81ab0fca22ac3b0861a8487024463e874f0e82024466186f1194e32c4293817718d60914385983f0fc61f943b0879f26e2155c51785a30306112421f41d5812602449909993125a32c466182af197e31f40ea8cb9109a326a0eacbbd0b8e31ac32c870b18fa330c6588c9b0ab20664003824303aa1dc2121c4c7121907560038c7d1936156435498870fc260fa0ccc70b1986306cbda938f304e5ad2049c6ef0126066432c861f0c0e5e643044199a8ba1d2c04880930e9e330c65c8c7d1962135c64d98d5094215641dc860d29de15042ba922281276654bbb40918e1a024c1218441012266545d6409185121c340498243033251743a78839176a2eec5d986e703aa001c32992670abe224c25f88210c1a02445d881b9176d06663868093048605dc0ea828917720dac0cc8591019627fa0cccbbb176620e40cc436b84861c340498bb917760a245d986e703aa001c0bb842b0cba18649b2926b0f4e14442fb8e4310720daa220c70d0126090c5dd828917661b9c0bb81d5000e1d1cbbb874f177220e40cc842b0cba18649b2926b0f4e17dc721836b976e155c3c34199976a1b9c0038bad0ca6157c25f860d0c1e10d45db81750331090e0ea870d02ee37ac1c795ad01a64cec35c86ef0e9e4dd41218c7b16b628b41b784db086a026c92d88c12b69090ead6874f1ef61b14386838f01a64dd4ad68deb0dde1b8435c933b03aa001c144817708ca31846398b530916195c121889511261f14420836b08821bfa1b5d37516a6328c306860f06d63282232c5270d8a034c9ba870d0916224c420870108830cbc04d436bae224a24959868b0595026e0699375086a610434587af06de026c919832483ab0a243868177003e0cf42328deb071e56b4069933b0d5a1b843a7937506d61a64516848b03aa224c6308c0907ca318a0eac7070d8a122c449884109b20754bdd8c9f1826498c73691a305d611020eac89310821f4c0ea8301803e283a0eac30132d60754932860d2e22328226ccb4516aa659c5a9448b8d8a516c9338b4c88cb007c386809313fd0cfe19882ab91da1fb41cf42898e1a05dc049949f306a64041b98bab17762ed45d8955731aa224c44688210fa6210494d8289173a57e41988301167a245438181d10bb2197c1da860d0be62eda144c70d012660d448186f1293e001c26c86cb02e205d456582f111e90666b8886590fe2109c21b4093812605dc62f8c9903320aac64a4199812605dc0cc85910512196464c8c5f128610d421b888716a2195419f42898b220a220ccc09305320664a2e8747268a3dec44288a283331d3c6494093853218d42ea80930e9e36440cc949f0de20a6431a85d501261d3c3268719112620842458685096253bc23284e4891706647b1949e88cb147c26c4199853218d42ea80930dbe0664bbb8f630dde1a1433f8609323e0fa424587af0392174c3ac4199853218d42ea80930c9a1d3c3728719112620842328199096213920ccc2990c6a1754049864d0e9e1b9438c8893104211942a088a709ca10ac0cc93650cba1e7409544e58ab61b3c48684c709ca0ee463d876f18f1229e3a782992b5e248475c40938126228e9a2874728ba12dc45193d31579228e25b8f131dda463424a862905ce197c9d64093a68a517404946358c6a51749a288a30127150423286e50ab6493c2ba809326c91196c6a8465195d228e9a2874728ba164444d8a29110b12dcb57862503563ae231ac1770e9e2214632865902ee24d43678435051210dc1b988870c6a2d2a443c24f035632144ea48858e9e615c2c546e591361b922c5d92d2aae1b92144c4350e925ddca4f93710d5a1adc4869365266e162c1448962900b001c4d083128fd3007c50e47878c9a183c25f46bd803e28b22f1d8d525ad162e935845f27f5150e12788232ace142e32f82dd3102070c14744dd886a2af415a92ea89731f8c451898e892311143f4446186fe0ddc66b43ed81de03ec25c807b00fa0fac1f688e688b70bd466243bb86fe31b2154c7f50f4508c632d86bc822f1bc408b408b81164bba0cbc2570c85))) (q (ReplayFast.packedGroup 6 0xbec00f87710e1e5c746e692b702ce39b417f8e3704f6396c11280e300cd1ece74887ad8b5e3a6a3cec0131c391e260278f7a877f10142e485c509c20efa3c3c219043a396c18c8e968ee338740098e01029a1dbeb908de88edb4764840818d1f851d9e8d7818d1f710ab615691d08bc7178c3e44759afce62b239cc3792a491226339857d09111c6e2ef83948e3305dc4ed424b8496283a388ca8f14411c2e657857d14bd1c0e26f817f2b05018e0ad9248801b012c11082ff12be048c0318789001a2c22380c591031215ec94046ff89aa00d2372c37919f904d630a81348d9716b4027469b85ba09345b24699ac7e06f233bca2d0662283a326c433326118d6c3285bf2ce63c7a30dd8012f991866a908d71009d182e93d871b0e3e1d7a304c65b0fb2165434946078d8a149c2bb93948be716a415845e3a5ee515a0ddc17b03750a3e7bd85e3259508b610992b3049a0a3c96c822d07b9177687390e50b2e43aa2ecc6e329fa54ac6af45bd803e4cb22cac0f30ed90aae1bb82aa81db5e9c177800704ae197c1d082dd10465e24a38806d016a03b41898e51058d0a0e329828324cd163e32080f309d914462d585af0b4e1342149c909052513ae02380a4846315049104011802208c20eac01103a91396008880489b7004441844d9802216f2268c0110ced0616008818484a70044129430580220c12052c01101490ac600882b0809f004402744c78022219225fc01116c5128600892f28917004472f447b802248c216fc01105bd0b9600882e488cb0044715445980223eca220c0110d3510b600885dc827f004409f442b802222ca1d8c01112810d6e00896f08633004447d4315802235d2186c01111150b4e00889d4826b004409a42cd8022359a165c01119fd0abe0088c96851300445cd4287802228ea138c011162d081e00889c883e300444de41e5802226820ddc011133504c600896b8825f00444cb40f18022134205dc01106b502d600883b0810b00444bc406f8022218a036c01112d901ae008896480d300449714035802200d202bc0110109011e023874900ab0d7432140478c86004402386f10e8251d437786b704b64cdc1ac88b3123a50ac1fa842c80a70bbc028c0070e6d011e00889cf0e8d009e2b48ad68047164444d4021885e10da00dc56322690046008806b00d206cc00d8591002222d402b805100a6226c28a93b5112216d44d3893e80370b4c008c01b116a008400885570ac615a42b58023192625fc05d89ca804722d400d8021002215ac2b4842f12fd008602b80511a39004645a806900ae014c02a806d00420044bbe8515174a3c7c49f8dcb11850046010806d0b22011c008801b116a226c01388d4804301b42c88011116a008444d820680432574008804700da015c26680530a3a24fc33986e12efa006c010817711a500863628023004205f4be08373222e24e2036c0470022006c02b8053062a34ac036912f1296447c83284f912e205dc46d406d97a23dea02ac0470022006c035806900da01bc18c842b0176015405a857d1ef502ee034891f2caa01ac037856d24ae12f4bf440b580d201bc035806d063210acb2a80470022006c02b805100aa02d40cc845923ed02d6b3f88c280ab22d446a8989120a05dc39c896a808f004402880532fe615445e08055008e16042c4898c80ab015c0288053008e03c428a85a72081011e0118021031205f4028805321f60d54b1d40279af6238a008c969116a015c028805300221644c80874f276a1d1c01380472082234a023c8b500221644c80805700a24ed43a7874704e2009e1c68130802301ac03481bd1a1a1eb402b80511a3a009c7bd801111c6236c46a85270aee44ba008c0531a1a1eb402b801122422522008cd0d0f5a01440298e65120601b40358343004e00447bd805500a2014c34582af1eb90046be08373116a006c68687ad004e3dec2b193290e8201b40358343003e001c17d805300a23bbc386806900ae0154023806f02564464910836f0aa21b0405d828705020c347418ec3042e3d746f9886f0ece0a242cb80112001009e02b80511a3a01a4011802100a601bc0c4817d2fee0d6432184c5129a062402b80511a3a06ec49f401b80362582012c74f0e8d006e011801b004205f4012856f05a615bc18a8d2b116a3dec013806f0ae20f245d2802100d202d42ab806b00ae0144029806d055e3e842a88bc1098a3a0c815917f09d621c47fe906111de446a012c8b5003e001c035805700a601bc30580250a961452012c8b5003e001c30582d30cb61cac0c4806b00aa0144029806d00de15247bd92210d160abc1a18f5c803705dc00d836300d601b45d281e4803701ac034806d00de110400d9655063215c41b2932e803711040358023025e01a40d9801b11a622d402880530b1e1c8c23b401b916a11040358023025e01a40d98025004e0144029806d00de4d9c0f882cd0036163c2a8856f0ae22f041e48477098a60b41ac8695115e18a200dc05100aa0b2c0358023116a04bc46788c911ae232c09082d10035112620493a0888301ac03481b30cb622d4034802106ba0d543218437016a15445c6443fa4a22cdc91e442b849a0b749f242cd80d201b498882cd05cd0dae3c787b32b6e04ea166c05500a20b320ddc05700a206ec69488db0aee343443b8fde8377) (q (ReplayFast.packedGroup 6 0x16cc0b480eb206a138c8f1841900ae01bc00f84db1ce61a52037c16901ea08740d880eb206a16a48fc84e323c6106402b821523f616cc8f78591015642340a680390096048c0ce8fcd01ca11fc57e8cf51e9e47ac7ab971d138610f40f5881b00de4eea10ec9db01ea16a40b480eb256e07ea0ecc1250896049a07ad0ff21720764055908d01d640d407a8419082647ac10e886b09fa47ea10ed1e323de02ac846879510065b448fd41ff831202ac846892123f61cfc0c791da83b3107407ac54b02d243fa075d72121fd02b62cb91fa8157004c87f40a3891e47aa050d8b10202105c22f84c52dc6126a043c78923f100c68d282210062452a038d0350b2216b48fc81fb2d4500c68d2821b044a08a48b29181006247f2037c23d23fa102c20091ef23d616cc7d44001a3de3d3c074816701f600048fe8883085a0c648f591e323ea11142f291fa80031fe48f78f4f01d201bc11c80012296021c8fa95092a7a4232000cf4f23de01bc11c807101420002038c07123d5028618b833a80e31e048f78f4f02ce0024be68189033a5b647e6400988f211f418f8fcc80031fe43bb80e9206a0fe4209840f23ea478cc588155088a00041e08071015a175400482612d2e4b7410e9164810f0fe4209841923d6478c1d2844530cd01a6179832480cf0ffc20291eb074e478a026c2370bd25cfcabc403b8076387402681b6807703ac74680a10f3a38040518de9020a00ec05580671d0a012c2e585c900d200fc3c8875701ea021cb7d8db480d3164402680eb1d1a02840518de901561e7470087711c3a16b474a8e91031a137c6e68069012a121c74440f581d63a343ce8e01014637a4055878501e901360758e8d01421e7470080a31bd2041401d80ab00ce3a1402585cb0b92062401f87910f0a1d5c043804d2df636d407ac7030d963a42026c79d1c02028c6f4810501d63a34050803f0f22019c74280ab0b8e03d423c804d1d123a540ec82f91b6903d62e485cb0f3a38040518de9020a00ec02587570f0a03ac74680671d0a02ac20b841b1b6a1c0c0448e911b9a117cb9e40eb9c3a03d4075835a81eb02ac0758dcd01e6088c744879d1c02028c6f480671d0a105c2e585c90b8e11e474a84fd07be201c40487b90f3221ac0c4818f1c3a414c740816905320b0c02b81ff1c9503ae3ce8e010076028c6f4810501d636d41118e891d2a038424180f4844703ac6da879d1c02028c6f481050076019c742804b0b9617241d38e9503b25b5c27782231b9a02240c69382844703ac6da8e9503b20c7c70e40f5809603d20ecc79d1c02028c6f48105007602ac0258479091e373407080f58112063407a40eb8156019c74284632ce500c6abc803104f9028eb908e1c80d30ffc1a080a28077019c74280ab007237a401d8e37006e36d40758e8d01f2118c2e38955082e1e7470082f910a24bc4aa98e8900d2146474b84f91cda1bec4d940eb81f2105c0b2885100ad02ae70e80671d0a02ac74684190f3a380407584ef2b4616a474a84fd1d12270cb7194410cc65c54387981281d71e7470080671d0a02ac74697211bd2041401c8e8b0096172c2e482d510d61e443ca875701d60bfc74489c32dc6198c0ec82231b6a604c044835b863e3732111c0671d0a02ac74697211bd200e420c8e8b0f3a3804025877106b61c3c10a8dcd01ca4d4a0ecc0671d0a1e747008e8b01563a34b908de905aa0bfc74496e3087a0e9c43587910ee61e5c3d885cb0b8a01942058e97063255e472d8e3703b2088c130971d1b690bfe2e485c71bc103ae0b485a901d637340778d2085ab019c74280ab1d1a10643ce8e011d2a06340c78dcd1d020c7c49082c112265c4c1d393fa81571e747008e1d015604143b740ab81561e7470082d51b9a063474a42d59c3a02ac0c482d50b2206da16ace8b1c3a02843b897211bd21c3c6da831f08f20efc74880e905fe019c742879d1c02012c1ed83fb05aa1eb4c6a43fb887a5b8cb0843db81d210242e585c90a6a4e5c256885910650efe07484090b32137c23742ff80721dba055ce8b01563872050c79d01423802055c76f01563a5207ac5cb0b922dc2075c0671d0a021c04496e71b6902ae3ce8e01020a102427b8597189e267c26f87b331a9028e2e485c709f20f6a033c06701463a341df8de90156058470e40ab81463a3403383bf2afa37a2051c0a31d16107470e816905fd028e2e485c500ce100c1de84451b6a5b2c6f48e8709c63a4421e9573291e169c74d406780ce3872050c4f71d29019e3fd87b9014602840338e8d09c21dba033c7fb0f72028c3fb87750ffa1fcc01e879d1c02012c3b885cb0b92224474580eb01be03ec07780f500ce396c6e68db50f0e089410f96bd0112392c7368e3704c21d5405581051bd103ae4488e8b02d21fec3dc80a30fe61f7c01e879d1c0203ac74496d11d2903ae3fe87fb0f3a380402587710b8e104c578821500ce03ac72d8eb10466392c6dc8e3685ff16cc2a540a38b8e1014201840707f63a347458e971d1205a407e80c317fa392c4be8e3681431ff43c687bd102a1fcc3ef803d0f3a380402585cb0b92171cb908de9020a560c47c875505f6021c00f82ff1b6a022405180a11b9a0c7c077847907b23a242438e951d16129c2c8859731163a3217fd7210ffa1e343ce8e011bd2560c01e804b11f2) (ReplayFast.packedGroup 6 0x161c566434584a218c21a0c74100010cee0b4854680fb50a4986905300fa3b1a19cd59906450ccea3790f686331974238406796da019a15ac319056a413218cd24f209605fcb8e8f7085ff1d440ec8c0a85f31d9c83b42d580963ab215ac4df32190a2ec478a9684fb3f6c4ed427ba36a0f2420b85b884eb15ac8f24237809e170a111c2b10b7d08761b7804706e107fe1f3828883fb1d3cc8e41eb838e602c63841c7887a071c7ab81eb03fa43047bd41fd8b7e07ae0e3843d2ce5071e0f581c70cd21cac3988365087a076400f942d2e3e432c1e781fd0ace07e4b8197db2d2a07fc042904c83ff19a4768934683fb076400f81eb20866024281832083f72b1c1988b1c83f3410c0f5c1d91375076e32d8720838f071c21e81db014e29640ec8d71014e159c21e9519285a076400f81fb2fb60f44b81856103ba289c1f18efd1eca040c4d78f7121363c3c20284f7031e29420edc1c70ace10f40ec801f2d22076c0db8d71154a1d345c1837f000207741f141db83b226ec21e96911b0a071e89a81db014e076400f8d71038e2a94c5c8a9a838f44d40ed81c703b2007c05381eb06aa10f4a1697db07a25c0c0fc81b71ae22d5cc049411169237e43a6837f170507ae0ec801f0e5e06da0e3d13503b2007c0e381b683b710f47ba913483b3001ccaf41b1a3c23dea0d0c54123c105560ce81b6829f12c4c4a413b89a60eca093c155107d04965b78ef8822f1b1c67c40f5834e65e2075c5a50d9503961a5835e81c313d481540ad82c60d12055c28b1c45028e13a97ce81433dac4ed90c51561025e05387ee810f4ab4a728dc2804f009c5714071863204bc2dc406fa362484437d921880d33d64773818d1e09019e6e1812d005e46e403440658282045c0a340618cb20ad4c4f40318dc60e0c5f194c280331d4c3a486f10289003607781a12451002673c81b2800343fc00080091f9a038c8c080e11e9e03948f7806101be00348fa80ab211a03ac81a8105029a47ec99f88dd007e1e6441d801923f2076c2d6827b0a5e02849dd881c8033164c41f40098e1e06740008f4f00c203a48f7800d23ea03ac055908d206a041499f8071036d000600691f50002002405691ee801300247e680010b2200348fa80ab211a03ac81a8105029a006403291eb23f64cfc46e8593007e43fc8fc87910f2a1e6407e80a109461e1441d8e3f103a3d3c018853705f607f4199801f256a4692032c0091f9a00348fa80ab211a03ac81a83ff11de47ea00cc0091f9a00348fa80ab211a03ac81a8479003201948f584f911ba1b0a032c47900123f340008591001a47d4055908d01d640d4082841123f64cfc46e8593007e47e43ca87812db210a47a740198012000400691f501d640d4055908d0a4a14ac00c88dd1c7d00260008591001a47d48fd859723de019400483f907fe028c04b400980ca00348fa800123f6165c8f780f30b2647e487f80ab267e164484680eb206a053401c804b00ce62c420b845f2aee002404b96e307461d6c23c8e3b23d5019e00691f5000247ec2cb91ef01e6164c8fc90ff01564cfc84680eb206a04140a6803900960c7c23c848f23d6019c1eb88bf0746478c22f80092cce1d6c32c878f03fe00fa033c00d01564cfc8fa908d01d640d4082814d0072012c40087df10121e144198799024e14dc01f8067234a0ccc3ad4065801a47d400091fb0b2e47bc07990ff01564cfc84680eb206a04140a680390096062401f87910f2a1e1401893530012478cc5895d708960492004c417001100c600691f5015642340759035020a053429580190249002610a803102ce015a000c00d01564cfc004800d23ea02ac84680eb206a04140a6801900ca01bc10a80010a6a20d43c2812705f658cc87f400180de019400480190362205c00691f5015642340759035020a62c426f91f900ce00fc4cf879531aa013c2d691fb23de021c7e6819d0001021e00691f501d640d4055908d11de5584ca391ea80034db42e791fd0002089c0074067a1fe02ac033908c80df01940048019001a47d4055908d01d640d4082814d0072012c2f697170eb6137cc6a878f23f200fc0278067a3f623740c780ef1b32476a032c009003202ac84680eb206a041401c91a5029e00348fa80ab211a03ac81a814d006262c429a806f1065006600691f5015642340759035020a05340328409080a103403391ef23c647f487f84c7234a04ec3cb87910fb61e1400c93bb11f214c419c4019ad8a396422f81fa801300348fa80ab211a03ac81a808723d600243c995888013205c87f800d23ea03ac81a801901ea137c8fc800923de16b47bd4009801a47d404391eb07fe00242554087801a47d40759035003203d426f91f931625b8c21e845f08d247bc7a78409010e06c43ba88172e12129c7e68479063d06c6055908d01d640d43c98a84810f03ac00680f523ea40d426f808681eb02ac84680eb206a04140a681250f0601be3c78a8480330034055933e801b43fc07a8591015642340759035029a00e402581690b6616a48f791fb23f201bc46e818f01de476c490870f063e18441618f4f03f611e4007916501d2111c00c82191036478c1fe840b23d647f49b68bfd234a452c4a2800c80df01bc055908d01d639d481a406f815642340759035020a053410e81d901ea08740d885a923f2))))) (q (q (q (ReplayFast.packedGroup 6 0x6a40ac81e30ef2345c54340a3acc20d0a033c06d05de04a40bb80a300ce0c941ee9541047a61f2033c12902ee028c0b9808300da4ae407892e707320bbc00381011b260b1c09781572a82019a051c0830ba20bbc973806d02e60e6495c843701e24a0c0fd80a307b904a604192e702e61a143d78129071206a40ac89008253020c33f868b05de4b9c0368595025207c40fd936a825319fc3d7800726461d4a041c0ff02ee095c1cc81770c8e01b40b982ef1a96053c0418043009e01ec094404f809e495a094c25d04b600d4036812902a5053e6a583431b0d04a6003961702522402021c10d008608d419340ff85de03fc0ab93108253015c26281ed029e10ca036c06d000103c604a84870a29028e9738007056e070c9598c510de607cc2e980ec80db01e40b982ef000e1a2c342867f0146058c0ae832b00da04a43d786b502b20e2406b82c703864acc07894d082b31de4a6082208253057403f825104b6095c94696992982279a036c0a305de058c195815d096219fc0b9820702f2592403640a38cfe1a1403f817305de001c493832502b204a4051820d043e53bc03681c50f5e08869f4851480db19fc342807f00da0e8453e9698841b19fc05186850d16001cc9f873307aa083210fc67f0d0a1a2c03f83450a2a5b8cb4c8d9300665304b96420d88ae117c12d969882e70bbc7f98165062a0bbc0b28173041a2094814823d17b908360b28177083a578c106821f0a9216c487f420d82ee0834c99421fb202152a106c2ef03f605940b98177083a095c1638827096e152a0fdc22f04560c920b9c3b102af08e448841538ea60002099c36f000104c62b98a30824f14ec5184039809600e43eb411985ca5eaa06fc5df2e3e1392067d77d00b9023e44988a128a1017621a856d0cc64fc49ab93fd095e11cc047811b078e1704157971504aa599202cc327124e370c08c86590f4501261548649041a070c9af403f81a6033c12f4037903a112c71f400984b2184c16440038012000c00f81b301fa5f6cb8181b72f9a471434a805f115e501c31440098266000c00f81b32fb65c0c09880092f9a03f4077801f001e00dc1909027000247047e08f41229e3a9c1b88da1239a471c13091b108fe102415287591d6a11144fc8227043e46ec8e796cf229100de01b80011b42427a01bc0ef007e003c0008da1006e0e6c7e94037801e03f400f80370736482a01bc00f044a03bc02c81b70b2211fc1cd903f02a600dc1f18409229e484201bc03701be4e8201fc00f000236841cd8f5a800704cc0b9803f003e0f7c0d980fd01de5f6cb8181310012000c0248f391dd20f6ca4083fb1ea5012600f817f205a3e1480f948107f640da001c173007e007c0db85af0b6a0f7c0d980ef01be5f6cb81813100125f3416a847f000605fc223804920420a5cab09481102627343bd81912db101262c88049205e404ca40839b2071012601b847f0092055c204956110362054112821b04421dcc8069005315a0984b26400382e6007cbe680092fb65c0c09881b301be03bc1ef803f05aa06dc2da805d1de63bec0ab8ef1044a11fc0248591003e000c277812703f6064477b94811de907ee47083311199049e204881b0ace167a001c40908fe01240a38eeb031a13dc00188d92815017600f97cd00125f6cb818131036603bc1ef803f02e60b540db85af0b6a164402e82971e4e3ceca408409139a0a940c889770efe20dc09384ef09ee051c780405d807e007cbe697db2e0604c41ef81b70b6a017426f83c080bb00fc00f97cd00125f6cb818131036603bc1ef817305aa01741128f2929023cac0c881fa80bb007c0db85af2f2e054c01f803902e65f3400497db2e0604c40d980df01de03f41ef82d5009216d42c883d1028e0f5c20485ed00ba13cc78388ab07dd0f5e0db85b507f23c221e8c0490b2213bc2cf83c19e923cb4a40839b1ea90b5600f82d51dc63b84772948107363b9a16ac01f02fe3e047bf8f7d29020e6c7c14173803e06dc2d783df2fb65c0c09880092f9a04cc433846d003e0f3ca4083d0807f007c0db85af07be06ccbed970302620024be6803f239235c400f81b7309616bc2da924d0812055c7b99191044a03bc7f186af0ef647dca408ba9054a24ac0c58013214d00fe00f81b70b5e16d40d980fd01de037c00497cd02e635c401f801305a900fe00f97cd00125f6c0db9703026206cc06f80ef01fa16d42d781731ae200fc00984ef06be0f044789023237e3cf48b9886b0f2a1e047de847f054a03121e0d07b20de3c2c7c7909d21420f0411282a507ad00fe00f814705aa00fc1afc191031e3e3a01fc35f204646fc7de8f3d238641ec23f96d9020a13dc945803e86bf007c47842d585aa40ec847920d235a3f3c9038fef230600e4082818d09ee1024112940a82e7007c1ef81b32fb65c0c09880092f9a007c0db85af0b6a03f40778d71290205cc14b80df0b220f0477a835f23da3f248f88225009211221efc01f036e1d3c1ef43fb832223c21f3c3e72f690fe60c688f087cf15a428143df803e5f6c0d980fd2f9a5c0ca2e83ea87b73d1c0bf902c87af102423f8eb486bf0d7c8be43d187362ea21e7d1f7206605fc7a643c182ae054c8244009803e00221dfd213031a3f3a1afcf2902fe403a1adcf79063d0c469f1827d04ea0c421a5cc4918b2) (ReplayFast.packedGroup 6 0x1334ab6859107da137402b864107d6052c40f806f108646c4905921924063d6c4ad82290921028602584cd24ae49ecbcb97032fb6260429e85b5010a4712025c4d10a7e012cacc9541047a1a542d392df24ad012e268853f0a7a5df405085a7037e4434039949d09de3b4c2a896cb129e38a487f90ef22560d641ab88f11d3e398c003900320d207d440f82df0416141c02581051cee3894a0541bf89a202842d381bf2272063c83441bf8b4e4432050d49f0b7e13443a8977d24ae027429f853d2d9602840df81e104ea070c73841e1826a23c447f8ba105ca592a09ad7f30b9e04d47fb818f20c5070e13e83e706fe43820dfc0b10cee2fec87040a189a25b2c92b809d2f2e07542df87512efa3c74323863f293e49ec00384650652533c959935f01320784050827d11ca06fc7ee8f1914a506fe92b863f24f6191c04e979703aa001ca6784d12d960ca4959935f013216fc3a8977d08ca0784050827d2fde3c74a4f81bf03863fdc51184e31f3907861429690838702bc5fd89c5070e0d842b39691014106fe88480af17f60d843dd41a5af2e49ec266956d0a2a5cb42dc4197899a55b428a972d09a10606009959509b105ce0038a8282b316ec49088aa82af007c33b414fa1a243640c88f94829b0bbc5a1414385de1b6a020d325298a4ae40208124827f119cb39413593763c7a00ec007003904be0038307062504a63d1835d0aa210da090d6cb1fe504762b0855d18e1042e3e7996907d20a22084d601258e1a3a07fd27b0e3e12fa07ec1210da903ce89c95191eed03b62ab85610ac62832071ccb10aae15acbb08c74818315dc6394031810632ec0518add018200c465c810701e63282051ca29006232e400f80072bf632ac0418cbb006232e465b86e3145203b432d810719424f0463b8e19190e05dc25f8c6532fa2eda041c0311972041cb188ca08063038c0838ca1006232eca4f9835196e020c5db4031820e328407e8cab2efa31dc514856b01fe31940838ca1196e00c45db86e30e6a038c051826b027e19cc64340ff82ee038a07ec0e301fe28a41bc80fd16ae158c2c8873501c61c3465b87531262028c8868bb7033a4dd207ec261068e164439a870d06de054a071cadd01fa31940718cab021232ec93a8a28821303f463281071942527c65b83730d8a04245ab961d2665042607e810719422b740718cab0a66197c12686810c9231dc89f8c8681fb2b740718cab0e1a041c6508c950ab6555c446889724ba1d840848cbb08a603f45db819718ed0426266949f268a1b7c0c040e3820e3284c8080e3197503f60838ca10b024d84a4980fc820f041c0848cb9021632ec47e8c948217042c0848cb9020e28a465b81158ac6515444795068217041c2bd857715ba02446434109820e042456e857b021632ec3a58591265904260858cbb0e9632dc08385910122321c2bb81090aae28a42de945529ca213c5ab87630e8e0dcc1c79291176d042e64a8a29196e041c29386e70b22260ca43998706f203fc56e4109820e32dc293859109de076460a833d06622c8a083ccab020e2b74277889b1451041e0608cbb020e1d3465c4107996e1c1c38680c119761d3c37386c5192a148c26487430e8e517435c86b7196a4fc42e38c770ca6159415f87170c1a224c410884105fa5ee4be98c15023a0cbc193810726a24b241b74107831217841c840ff82ee319207eccb5151e321a076c01f0aae158c2b08cb918ee562c0768b5681f3149c89740f3ac6206240db8cb7195632ec2c0837f32e2305432d910901e30e641ca86bb0aa236f2076c0ed195615c49e08ca101e232ec0488c87196e32542a085770a4e06fa078c571278232843758241176e1efc16940ed8b225df43a68cbb0182226c56e40c1996e06240608cb90ade196c3a884dd190e16240ec99711829038e65b80c181c6030463b8a290ad6050a071c5890b0e321c6508a8f192a32d41e68a290cda21a2060c0c10b0e5df465040c1996e1b140c498690b9e2af46438ce1113e49c43ae93330d022edcc1f861518c9028e65d86e306e61b14514817718ca028c5548712814715a464a408386e61b141c68c65048a28a4c158c948073053401c406d80da5b2c041406d80da020e005902b046e3dea036c2ef02ae0bbcacc832680170004041867f0d0a1a2c036806702e6028c4938177021602e487d97f701da03c40f08ea921b6439c82b8e171f2e386c876840d09ee038c46c8b271656502c3b586f90dee002c08481070efe21d435280c081e305cc033868b0d0a020c0518177124e042c33f80b921f65fdc8b880eda1ee416419995be8173123407986bb09d9028e0bb80a3098201b425b88270b5612f433f868b000e04d4bcb842b079224049738d9326d5028e0bb806d02e6020c03387532c42028cbfb887721ed028e246887920a5020e17785b701fa175cada832680db01b404187410145020e041806d02ee0bbca0c806702e64b9c07f858f0dde045410990cf21ee416485f8f9921e2054405c408382ee0bbc04140a38146011c0038ba302e613647bd857523c1028e1778c270107069436d406d85de001c18984d30e8610ac33f8553086d019e17780070e6e019c041806d01461744bc5863103d203e423d9572814704a403384b305de020c973806d02e602740518927064a04340f480ed0732)) (q (ReplayFast.packedGroup 6 0x63ec2d992bf104e07644dd81dd00c6017c4ed8bfb0cee0be2038c5bf0b724714235816900e1030e0ed81d9018631c4639866513b6293c19888288187076c7ea40a1a0da603c8db404b800a09e43a8856f03b2030c50787510ade07640e38ac5168e00041b4865b09ba076c0258c2b0212003c2c490b6800b09e43a8856f03b2001450781c705fd00163a8856f04f2036c2b787510cd21cac35892790e620d940508005143a297c1d480fb80222892002c7510ade19a4395873106ca1ac493c80a103b2071c66984811a1e2bfc17587eb07521f8463983810fa6495c4dd8bd70c7218d421d82dd03a20012050c303143a071c57380a11991036e334873106ca07640f58a1314d621b450e40218ea215bc0ec8041018628c40e381eb0da60084334873106ca602c6188b0308c2335c5d38d3e804315bc3a88a31018607ac0e381d904f230c45b98d35004203f466b4021808228c413c86030ade1d440e38d130ade1d440e38b0303b2030c0108b7317b611743e094f48043095c63f8667004101063a880410ade076406bc01f146101060bb8751008219d4339863b003e15bc3978a0f0fd227fc15c82d30e4a1f3c52f830314a901063a8804101ae0de406180db0cb6007c3a8980b0ade1cbc60c8a4f06d229ac544934705d6193c2e2842329fe39ec43987e3048a1e6c42b89ff076e1a6a06dc01f0495035e31d87e881871d44a0340a5825a0c7428b40a18b1265c204ec33321bd025e2c88011113502361818a2280cf0de40334085a982581c1048b7880ef1bfc93c406786fe2b0a025c363003e0d9402597032fb603ec30d81b7010a5cac43c97df0ade017e15a81ea80970d94bf1836300be15bc025904280bf196c1b297e306c6017c2a887f480bf05240d8404bafc618640fc4049a38a017c32d8436808315bc0ec402d86c20002008c011009603ac92b82d302ee00b49a2977d099a01040cd80f50352353426c850d0a363c74b65830d0a1e007c19e81571446406c8d384e32359010626084c324ae191c31f979724f613340d2853f03e2012402086b90c465cb428e404b802203ac01680112efa495c9a2848d030259cc0d281032d96012c1b98395024a072a025c02d03020694b658011020614fc29e979724ae02740ea927b099a130c0f8804900d6012c1728e63009f0da4000404b8c7e61f431184a1138d0126323804130fa030c85840418d123ac411983ad0d72073a016c0110b5616c42db927b2f2e065c016868b0ea2013cbbe8101284653142468113013a191c31f874f2ce61e8c02580a500ce05341aa885f009201a402089db016227fc0a780db00ee255c530856514a901a627889ec8097508ca62804b0a723c7c5d083fb0081012e33b901d144500b6016977d002216acb3985b10b6e49ecbcb81970352069c0bb84cd02260a1c027809d0ea21a2c6a6820300960cf40ab836d2331012e32381e50596077c76881cf06de084a016c0110b6216dc2d5927b2f2e065c0d481a7027a05dc2668113050e1d3c287851b03e10046bbe84cd0022012c3a7851124ae49ec0bb82d302e21d44016853d0a7e16d478e96cb254601a400f830d05c21bccbac808d2da606ac77c8ff706de1f9c3a2408d835a0e4c16f91530c524b7a034ca23145e287c0988211144250fc4b9402d80961d44008851105a605dc93d874f09a2004c0d7802d033e54ccaa1957d26161b6c00f815702624662025d901009616fc2b7801102ee01a4008804b02ee01be1c9850f2219012e008960302ee012c397856f0b72076429e811906d1012e008819f2c065764bbe8f5702ee4d140c4859109de012c000850f12520dba034c9290265012e90b920b1fa63d6c074847f011255d2008c011002656542684011899a004402593a324f210d42889345072a0e64835835d02f205ec45596110d760c1416181cf00d2134428385eb0dbd01a600884cd009649e428888ab0c2250dc547970307d5012e00883732efa64041ca83990096134429e853f05be01a42d3925700d64b7cb6594812bee249c2a19691024a19dc86f4069b2020e64268853d0a7e0b7c1ca835d2efa16fc49486930d2a15bcb488659011a41ac0bd86df26d6035ca67807b07d5012e00899012fb600b4a408000805b13342d785b52f2e2602008c16d00222b94025801100d200b492b863f2f2e1334bed9703130201bc2da869280df02144c0402d899a155c2b785af0b525f6cb81956d130200b4019971f041e00045718ae106b224c49af8ab080d322ac008816d00965df426680ef063e2a3c93c8435286e3d5c49085af0b5201bcb8189db257e3b4c35d8ad315c218f41f58a9d0cfa025a008c16d00965df4266806901420c7c5479279086a50dc2498f570b5e5c0cb71837f06ee33146368c7f1982004431480310c1e2a42050c06902da012c050847906fe05b4266837706f631b45df817b25f6095cbed9703010a4d7c4c0956d1bad02861bf80a082db1d3ca4e40a19156323a034c04b2efa133405085af0b525f6cb81949d2ada142428a9533294e5b8c7ab85512e4201bc18f898100d200ccb8f820f05f206fc19486db06c20d640f986590bde1aec40f81e1038605b45d741e194622d7c0538c7e8387162484f41bfaf8623a4281858905b101be02585af0b52154423c804b2efa5f6c7ab97210a2a5b8c7659703294e) (q (ReplayFast.packedGroup 6 0x1cac3a5801724421c143458b691dad005e31f8373009e154439583630e960d5c2a98313000a0cf47bd81b7085e0d94b488179087210ec32380152eb254842a08507002e477c34592fb00d1005ea90874b000a0cf40db8373010e46cc06586872e220f2c46880170081021e1b9935f024e4c347ee8dd31e3d013e1b98043824a1d2c3a34041958a023457f403f800a1c740d04017800a06dc1b9837f196628c464e855d0269005607f8017086a005439487f5000a3dec39181b701660e548868ed303ee492a00bc0ff002a10d400b89bb2afa04340038079007e1c7c3d186bb001650a424b403f8cb61cb200bc017000a00540db80b300823dec87d803f0bf6437c60e858111e100fe00b80052972150400a9599124e0c9c04386b90c15005e0028015036e43fc0028015036e005c342803f0082306419e809c807f10d432d800501fe00540db80b3000e002c396971f0d0a55dc01f94dd073202bc878403f8f46432c17980431d45005e00a80051ef606dc070401582ee010407f8301000e02cc2b88435002a005ca72866906ce639c144835102921b0426b864d0275005e00a8017008203fc18080b3086a196c4608b6b086e00fc0c2804f097e05d44f8813107260734213905d1f5d013e0028541051e43da01fc015002e001408c801501fe02cc2ab84bf14620e4c02789fe802f03fc00280b300820c040038571086a56bc7c3865b11820d4421b81bd2b6a058419481c503e600fcba696e313ae07fc1808007075d005600a80ff00820c040598557086a196c46084370d6a05c400b84bf025a143c1c980dc802f005421a88c10cb610dc08581710d6a03fc5b5800500820c042b8855708f202dc0ce87b5033e56bc7c395d3025a06f4ada974d092e31143e7814b13520e8c14c80050a8208fc7bd818928364b04167868b0d123aac0a68f71018a41e47dd9021228a455c0828089002d031657c8fe1018a031c3bf916d2b72428a063c0c51d6a1dfc72784070f265a1c84a40b7800a03fc2a08015086a196c21b810b0a9e2dac7bd8041060206240598571016e6104cb480d30f9e26a437a80c72b2659ac00e8b8f25aa0acc78a8ce51079031e25a80050a82001c06384b501a604f496a92c100fe3b6a09ec0050a8219bc06982990cb611e409e872d21be3e643458685178a3c5487e89231d6904f611f8557140604f40d49615059e44c40a6cc3b2b52339432b87c6827b034c0c48b8f05663e9a063c8ad01a60a640c484792ca2392437a8eb3171e21bc184812f056660b47cc82171c9a5b1c06390fd0efe248c3b540b78cb61ad405b86f509c9042e21a865b002a2dac46080410602042c21a84371bfe001407f8a8f0a823dec05985710d6a04b428783931e2e33948824015808203fc18080b30ae210d4a72866906ce639c00a82890a9e05c40a484d7027a0fa42204149a9221fc43428d72827b135c219800506ce537433494e50312143c1c9822d21e206743da9893092e1a2c3b240b3812258c400285411ef601040db813d13a644bc19e90e7016615ec478413d827a0d8c3d4413d800a06dcb1885411ef65c7c3a587470c1240aca2e8d1d096a0fca092ced306ee0eea07fc0ff024a10d432d855509aa1e8a07fc12501fe49ec0208435000a0c0493c82d31ef605d4bcb81d92b161adc26a865b11821f3c21b8541039204b491084b50d0a5c3cba696bf0a1e4aaa096c0052ba656d451e4125886a196c21b9797085503fe3a58ffa809f0df406e4041886a196c21b804f000a06dc17d80410c4e096c1ae89bb0fea0cf417d8d872ebe3aba033c5d304a50106020804f000a06dc04682fb072a32bc033833d221243847a885812f85010621a865b086e013c17d874b0e8e517420a87a90c120d740ca8040809f0bec00f804f13fe0234048817701fe28fc1758d0b0dd2389c5478a8c81ff023454a404f85f610d4a6e800502ee0da4048801f1ef6023402780ff144a0a3c2a08a950af247ca08cc28f095104267bd828f116229da033c10900ce2b3c1bb8c288213023422d4103a93e1d4a080c681071e5ddc3f340fd8da24fdc44b87612526322a05dc007017651d206dd2710eba438c34e871281af1334143408d81b60cc400282fb011a3dec29380d681b7036c046874b268a0bec00f8a2481af00143a59345067a2c8a046c08d02ee036a046c04b05f6036c00f80d7011a4b448ba8a1c811b035c371804b06620bec06d801f000a4f040468a371466357c930887d146a4974c618bab0cb612fa046c2fb003e023206bc2fb01ae036e002805f1ef5030e002963110ed017e17d833d00be001419881b70e9643ba059d63104d1018e00281b718e226ec2178d2d1e3d017e02f80630186036c2ab8005137202ccbb08201149252aa06dc005036e0bec198833d08ea43ba061c05f15c9018e518805f8662017c2c0996c80bf017c19889db05f600140db826100c60cf487790eb08ea1c14391858d2f9e54845d04063800a06dc350405f90da017c54f866913b612645d5824d0d0219245738c5515d1017e19882fb000a06dc24c86dd13b62a6412b86430cb62a8432485611c322a8a025cf7b000b1d34002404186d20e4434d82dd0755008625b93ad32a24ed2002c04100421d442b7800504f25e5c13d804b00be0044061405f8ea2196c26e856f268e01c4261979704f6) (ReplayFast.packedGroup 6 0x13cac585570ae231eca43805f1aa1013e0268049005e00ac1bc804b002a013c2ab857118f6521c6a886e5170d013e5168049009a00bc01583790096005c00a855d290e35442be9213033e44ca026c049007e00ac1bc804b009a15f4998889f114a49c43b0804f14d601cc63885712b16216c5c0404f805601241bc804b009a15f499888a50ec2227c9388005007e00bc027828f0a4e01cc63985712b16216cad4404f807e013c034958b00c627d2034c04d009601242ab857112ea31c2031c02b00920de4025804d0afa4cc4c08889e809f00ac0248379009601342be9331114a1d84002803f005e150432d801500e646f42d08c710aae1274ac581d72d7610c47ef404d800a012401f802f0a8200ac1bc804b002a286452a8d451a8615e4a7e88a50ec2179cc7885a118e2155c24e958b0112488201fc017003e00bc0158049007e005c00f8a0f011a29aa01fc03f011a0c0201fc3791832368c512402f805601241bc804b0e6a005c00a8005278200bc00f8a0f011a31ec535870b0ab200fa017c01500c6320401580150092018c02593c1005e49f42ab804f009a01a437180872b4e65f45d7408780921cd4015802f002a012c9e0927d0aae013c0268063068e01a41bc8c8703820ee44078c8907261bcc28991d080d300546454063802a0124025802b278200bc93e8557009e017e2be8bec809f31c463d95e718dd00be9e0802b0096012400a8005005e0d9c0268c7118f6287c63798d50aba46f2026c379009a2d3c5108c0515dd01362be86730dca127c5a885590e7100be00b93c1005601241bc804b068e196c00a8005003e283c1b4808d05d631ec535870b14be0a442ac84b90ce6127c21289ff101a20442448485127618f416e824d017a0f4c54482c70db246cc034402b809e287432d804b002e007c003804d0ae210bc9f7958b1c060b4cbcb802b005e1efc031805f2f9e1a1413880e4809b00540278c5d009e013445287610096012462d80738ac263ba026c015002e0124417804b18ba15f44b3873d09960dcc0498baa8093012c0268049146101a62f885f70c4a5f7a024c049002a00143a5980b245e58c418d8a25051e56ac5104049809201a202fc00500e501260248a0f011a28b2024c049002d013600b801f00be013404e8086809300143a58e0d009102760028015089e1d2c6c14087809a005c00280870e96012602495ad048d0226b8e81d6810f005c706801e809b005c00f8e0d009901ce2b893c10461013600b801f000e01a402685712f6d013600b8015000a196c3a595ad009a18cc341404d800a00543a580170e861adc35c945d2c6248bc32d801f000e2e8c20f944d2b6601eca988629014a0ca40ba817103ce01342204069800a0384b18854080bf005402f8069278226e463f8c8f052a4a62034c05f04c2005c00f8007002a00142a0820100d2585c87b951923e63d2405380c11a2501a600a8c8f000a08042a08069137201cc39184a9000a1504100806900be098400a9519089e31fc053849f1ecd01ce00a80052f2e44b4ad7844f02aa0fbc0cc4069800a005c00f83630402150402f82610ae210bc169817502e21efc031912f225a15dc2ae8d6e80c7199c00286992ba610dc0b38a3c80bf005c00f8015000a017c2b893c12b1615041008b8316fa2e2c2ae85772499017e63f89b9002e007c00a804f16be323c64e8cc5093e53941b38669000e0014c6a85a31092211c4068aed00621fc4a1095a70d0e1a141978393061d013e0bb8016807f297c63d8bc71529005e031804b000a06dc027803f002e0234507807322665d8408e4017807e018c025801700d2017c04385570ae2293c24f963118822a52043c05f000a06dc01f8063009644ccbb08a4f0ab229aa02fc04f000a005c0db803f2212012c87d805f00e7001401f81b7266a43ea034c04f183200fc00281b7002a297c4dd911d1a8900fe031804b007e00542bf858100d258c46b24069807e012c2c0857f00c6013c00a808d2c6230e2031c04b009e00fc00a80630af615fc61a808d1aa1018e00281b7009e00fc0318a0f011a15040844063809e00140db804b21f6005c88485bd0e46017e89983550ac21574031404f8cb600fc00b8015000a013c3a581b71ef603c488481f70afe3524531855d01b9013e32d803f002a00146c194e52c5606dc7bd804f2c6206543a386090a82038491781472fda17d4672828e809f00fc6dd8017002a323c1ca857f242d010e5248b3080831534186403f800a06dc01f874b018658c4254403f800a3dec00a89db007e01045898b3b00be2b3c00396172bfe2c0c2ab849f164263542d18849101a2abc5768b35302e12ccb8f4041800a06dc01f90fb000a3dec00a857d15a900fe00281b7002e005401f8041008615c41aa9761136a4422021c0051ef600fc4ed80430ac22b4a021c005036e005c1aa80dc808300fc1b18acf011a2cea01fcae5000a06dc7bd8017007e15f41ca9108807f005456a4017802e00fc00281b71ef61ea400a833d013d00fe00b804f00160bbc00281b71ef60484070401786e6010c32d87f506e60054002863f0c8e10bc21c80170d5a1ac435980070db21c9c38e8749067a3dec092817906ca06ec0db91e100e600fc9c9948f258e1474c9081cf2eae1a3200bc63f06e60054002804f06c606dc7bd833d0aa2)))) (q (q (ReplayFast.packedGroup 6 0x3dec51280c7145a288429385770a8247ca045c9ff06ea27bc05e804d145a195416896b30d8a022c174826681ab045c53740c1848a0e0c33a8348817f12dc45581591e26035204cc01729b5024e1c580248057024c3a38025000a2b6402f802500563dea049c747004a3dec0028ad90aee2b52025c33d021a013c86f401781260d5402580168127009400bcf7b002e024c05f80c10e3205dc00b8093017e030404c81b700be158c87b912d009e03e6023809a818306242bd94a8817f005c29385211931026604980170de205dc0db8099017e22242bd8149067a16f487587411dae442416e837b040902fe0bb8093036e44c400b809302ee06dc3a09475067a22c447890e6813306dc4ed8a2d0af603e2049c6f10a8100ae4ed811515c100860538092802f005c7bd874f26a21bc45d986f10e9e00941c680210dde00ac5a9865f01320e8492a814d029e108c05f80c0829f3ec48b5916f0906320a05fcc83134e1a246518ad9017e3f642fc8fe881831d3c37786f10dc2003c0fe97d518e6183406082a305420a6c6ee8dd90186194c42a889524ce3292060ce571f6245ac8b78e53053a0a9c24180c11a9e194c42e414da0121ffcc3e40218de21bbc3a78025071a00ac5a9865f10e613b4010402b802e1bc40158f7b0e9e309c56c8ca501862ecc362839c8057005c9a8874f1ef5005e37880c30de200ac134833d0b22005c5128563003e06dc22a90e8802f1bc400b817715b1005e378802b15b6053400b839d1765053635c9419009e00ae3788ca50186289436285630e26225c3cf8149005649640238c72829351d41b0834081b3197c126892901b21a6a058c0b10195051e9648014827b04f48509099214d04f609e924d09fa48da09ed099294904ee0cf9474826f06347cd4135884205ac02b4133818e04aa081c6ff09c900160028102825b001413e4127800a0872090c00506210476002834a823300140a94117800a0a2a00cc0050031043600297b4821700140c34109800a188207fc005261503c600292a481db00146be40e5800a4d72071c0051b410386002888081bb001416640d3800a64e2065c0050ea5031e002836e818b001463540c3800a329a060c0051aa502f60028a2e816f00146c040b3800a32c2057c005191902960028cc6813f0014661409d800a350204dc0050ae9024e0028c7c811f001436f408d800a0db2013c005004d0226a88809b1155021e00280ed01c5020e0028f7b145e157c50f407380d20bac26486d700e61b9c041862f0c6e0922041c7070d3e0d3c31692a680e701cc7bd806901061d3ca2e82eb197a171c37693271459020e03482eb09921b5c66286eb0d561af417a407380d201ccaab8893104223ac516407380d2555c1f2889280d3303c0398c1100d2001460c8c1b126e283c180992d1582225c3b081d280d300140398c19181e304460d8069183a1d3c1808ac101061d0c20a86ad00c6302a041cc0d00e630442c28c0d00d230743a780731822020ccc986ef182e3b749a14083983201a460e874f181e01cc9ec8c1080e730240028c1900d2307418080731ef6303c60d855b158263540da8533293e0dcca3d857f181a10d431e90c9002d01ce0349901183901a66078c09000a306c0348301158200446099275141d01a639a800518323074608806918361b8c1808ac10b0e1cec44f875d325a283a034c38506022b02031c973112620842b282bf130e24cc30683b516da020a02fc00515c5013e0028370807b00145ae803d13e215a45a8403d800a00ac5af801716aa2d74027803d00be18ac336867316b22d3c25b8717111a49745478b532682610454e405f800a00ac5af805f16a61bac0278b5d00c62d34217870904d62d2a031c00500be2d4c01e804f00562d7c5ae80632a9a2d3a01ec005007a2d72031c00516ba1bac00b8b55096e61045a88a9d12e6161ca2c405f802e00445aa404f80562d7c59e867506fa00140158b5f002e2d545ae801116a62d443758daf13e1013600b8b5500971d3c000402b8056005c5aa80498e9e00fe3a3802f86aa0002015c01716aa1d3c00a4017800a2d7400b803f0de227c42b1802b111a226494d8763099a527c5ad837331822d1400385df0dfa52545a54017800a2d7400b800516be01240178b4b16ba00ac446925d25361f32017c00500922d2c0178b53099a2d7c5ae857d169e49e45478557142e2d62024cb5f009216040bb8a9c809300145af8b5d16a2518c5ad402f89de00bc4f8403f96b600145a98b5d007e2d342af8607296e2d3c44b80910ec22a742bd9454807f00145a985270dce2d74321803f169e024425885fd212e2d44306855b262900fe0028b5316ba15dc08a89f0805f00145af8b5d16a6158c0178b4f2606227c3ae802a807b1b145ad402f96be2d4c5a88005086a2d742b185790dd61b3c2909453011e166c416849d28664a82015c7152a0e2d6a00bc56313e100560998005805601241bc804b002e0624002802f007e0bec026804f0dc61b24c6a8015144a15e426494fd0bb2173445088a5066e0cd4410882d10821d842a292a13206545c20097b909d2156401e83a50d4e0bb409b87910f2a1ef44019353077a045c2d084a507b10056017801500920134002804f31aa012c2ae91bd00560de4a438c82809f0134024803f005e00ac1bc804b002a) (q (ReplayFast.packedGroup 6 0x940248390806b004413497c302ae23c401a8587040a0e641bd92170a2202fc04a8abc806b23c402e80350116013a01ac01104d2161c21a810d04c614442aa9797096e194455e863d0d7e1adc26a89c301a23db48668035011224647b4837f263231e202ec43500220174709804f0a221554bcb86590d621f3cb214117833a0d6a08ac74f1495042e0c78136820f09542854037831200da081c23d026903a6074846e81cf03a454040e1888605ba069c01d0519033e2bd947c816f15b40678292815b18441a2409da35610248d440438086373a049d2171fce062c855406d813a159c05b404b82364fc2010c021007900e60c484dd0cb2197c3258abd012a194425b8039046e62d415894b3092a023c9c496cb1dda153c0b5804b03aa0fcc18985ff0d2a4abc014404b80665c7c1f481f3231a0384036804a8073062404a89212e425c0cbed8ddb2bb205a42dc85570a9e060c3d08899007200ccb8f81f3012603847a683230bb61b3408e4039831207541f9808f062617fc3f78ca5020e51e404f40059b0e00140b180ad0f161edc01e4005800a00246c3833d05f6034c00290f12c925e9c17787cb1fe643dc4378f15219e41647fa90bf01ce048c14f82190f0600e45dd852906d5034e87890cf1b0e034c78a80050226040c13f803d1f32197c0d389508207361c8678f1502ba0994a1290b281a70624a1140059b0e0cf486780011e2a361c002851101a63be2002c0011b0e00147248d87219e00040028a1521ee43ec17d8f1520b2141427b8ca531aa20747fa80d3862e02b485982650079029e3a7806280c3018c3a7806101a62c82030c01113b6018402f406395ae018c0858ad50022040c02f8ae115b225cc44988411042159432c86c50e0e1b9c29184c92a9a3d7c3568007014e0bf4cc98ace814f3b542f98ece80c7029c0858ad500222b8402f86c50206023c5928b190aca55340318b34814f040c0858ad5084a004402f865315c204542b28973130e11341dc88950c1a203449d8451093a1a3432f8aa7014e276a08ac10b15aa0044081805f15c22c54362843d13b604b4462954d112a2c84430945d132a2b7a085c01115c2017c3628103087a12dc55e84dd0ca2276c09685cf0cbe196411196e3118a289c44988970b5221043cf810b022a49645524115930e0ee49878aa682172c945ab8b19113a5f4c05387dc82072b4c32e84bd27720004ca6991c82030dd419f40fb802203ec0db89db1ef61cd408c80cb06b244e400d857d0136181456a40fb9ef603ec44f875d2aae2b5a07dcf7b0e6a3b4c98b98e315aa2a3c56f40f7877e423a06dc00701c5018606d83f101ee018456c40f78ce635ec91c82750caa10bc1d0803c80c3045403040db87e22b642bc858300c3018444f875d0f9264b401e8627160901867bd98c32606036c5588ad504ae181456b8ad515be2b4c21a8abd096e261c030803081b74c0c33682f715622b5401882570cb21922051c0a31ef5036628880ca80eb02946628c9d146203dc2b480d9072a049403a9215221a16a40088a7f1951036664e80a5146215a4c9688970f3e0d84572803d073a2efc12b92590c8631fa058c361027602c2064c4cd24f2155ca1e40c1803e0022027c04f000102c600584d0815306dc89a40a3836e020e39a80cb1b75019e32f867f0265013632f8067086d002600480bc801f19d4060826b111a1a5c3894009943a28b400486e306f2020c362800f009a288433994450ca61a0450f400980123dec4638a310106003c9a295ad144a276c51085852e3e51741fb93431455022e25b8928810701340078051849a1eaa007ca2d00123dec007874f28ba01444ff804d143a00040469491002249ac328996514420a0c50f405180123dec07d89ff143a185c083400f946228744ff8bc314590026004808314590026026808b05ba093432f859104c2287405889db036e014400386430f56028c004819500024d14007892902163c845128595245e039c2bd947d00ca02a2058c04d0202022a051c08b009a00243a08a1d071e18f44ed971f08760144865810280a3283c33b82aa8013013432f805105ba18f434098d7001210e416d87e7041202343778102810716440268a1d0232032c098808d14621b8c0418075014627fc33a99851445028e32f824d0c86051c49486490191020e0658393072a093406c8643028e07440f780830c1a64bc051408b8b2228744ff8375048a288c9cf858a80eb06dc8864051943a27fc1ba8591293e289402889db036e15ec8844051a93e289450e977700a2156c511405181b620ac5168091144228ac29385770efa288a026c08b002a1d3c7bd804d00a201d2045c9f10116005450e81170162090c11d998d1441045e06381188117276c08b89fd148205240088a250b0e031c04591d8822f276c5208149022e00520a4c0c71ef606dc02690f0822f287452088b7113e02c49a080fa8117287400a804d1ef602c44ed8011144a161c4a5404d818e164408c859106e6031c50e805113fe0134516808b05a24e9c5074075943a031c7bd814d143a27fc1ba80c70122527c0a48a2480a3045c0638a1d1ef60dcc1c789db036e43ec380857f144a01345168a210d8a01d493d8a0f0aae01441748660822f031c50e8117029b276c0db88f6822f527c0488116829347642bb8a20822f) (ReplayFast.packedGroup 6 0x15e16096be808f003c21a93e72fed00ee2a084cd293e1bc401d830d00c500ee2a086f1293e015c321806b008e52bc26694b9086e5b2c32c865f0fa20ce49e4803a808f1504266804701361552023c355008e1502035c0570c861504a4f838d0136012a02bc0690a82527c1b984cd0de23dec28f823f0c82191c1ae85550aae1ad403580571406036c140809b004e1a0412787f10ba61a4422f848b088212741e985a3108a49c43ae834d1756319c632867128f2187404f406b833e52ba02bc6410a8213343238555293e1bc4a5c948f00d6458c34880572cfe052c0af806d1bd606ac7cf8e4d03560624335406da93e003c2ca97f680d71504b65949f06ba52e4a4782b305ce09b419c802680d34d142a040258046002200cc0250032593c0ae832880cb005c37880250dde003c9ff971f036e01f4005c00b2c75018e0138177036e038c01a86a0807f13fc2bb84fb123602ba016d091241248049028151074a13e4b9a402b8e9e00fc004401f8006013a006c00700c9002e015810b20b5000e0bb801f00160cf401a8003001e01a403585cf001a00b40db80ef0b2200940d9814b02d201b483b901b1e6a46ac082865f00c602e406c831f235202748d6847909be03a2036c035067a003c01681b70b9e063c490831f0cf641fc2db869b31ae1f9cc7e861f06590036001800b006a0cf400f806b001a4c9426780990022032c877406b801e01ac00990e103223e5a035c2f90322063c7c64069801e4a1c6b8802d8326438200fc01f035601a200fc1770016038c00f80490732041c016401f801e002c071833d006a09447bd81b72fe256542ee813f068a1a2c8774003801601b400f800f006a0cf4035800302c2056c83e80891f7e01cc8d14089836e173c4338511239901ce0c580e3235d01b60bb800b001e01b403988c7145a00d4cb6406d82ee01b2039c00b067a00d48e6406d836e01ae005833d006a43aa034c3550b9e02b2016c06b0741002e128836125ce00b432f800b00da18c4bc59471017605dc2e783a12ea602d4034871b0c020b1a036c02d04a20d8497382e305ba01a41c680cb01625664b65892680d309441b092e709d60e62031c65f09da02e449440619f42430c15090d480971bc492b8047899a0c34013404186aa002a013c0c1008206dc0208061022e002401380471ae20304b8f808d2fb6000c0ad80631eae012c1a94063879e003c031806924f255c2034c6b733260e52031c06300d206347f6817f1e0501a67c0817f1dc9018e8f88f4b23ce40c47e48afb21110186020808d0182570c000405f802251741f9405381ee0d7c7f1818b214d01463da811301ad011e0208d7100120304b8f808d036e5f6c0018591004e00940a5815b008e02dc7ab83c900a216dc000405188f204948ec91d523a642047a191d109ee0ab40734047811a002402080c1036e000c0ad8025001e0c7c092876c8087003c23b80f50a09010619e808d007700d486f402b821606447c4402782d2000a00dc0d504ea01b2007c00f1582010400d801715c2017c4ed874906e6029c7bd91411096630200dcae1001e0cf47a8804100c2032c479400f801e2b44013805f13b600ac023803b1ef606dc065801a805700ac01dc06115c100ae01389db05de001c08481b700561cdc2a08877225900ae01389db0212032c0544027804e0104029805f0076046406c802a8083003c568403b8022009a015c0fb00e9009e013851100c5009e0078ad101f206dc06c91390086105404d400f801e01cc1a3805f15820bac013812515ca0b5c3ea86aa804f003c560805f004e2b64a4f837311da1fb401a839e804f003c560805f004e00ac1b988ed10fe00ec0538f7a807749945704027801e2b0401d803d00be2b8408080511561003e01d803d001e0d1c0138ad90de205cc0208068804f02247bd805f00e600ec01e80270e26224c4108ad7068e13bc2909803076a524401881b915a61a040db90b5072215048824089814e003e01d803d00be2b9407d8ad90dd6197c0078027804e276a007c05f001e09ac5588673049a0222039c05f0d9e1b1458e403b8076028c572403b95ae09841a380c715c2017c01d80bf1ef6555c44988411042156c36780730e0e635406493f306e6034443a84c9019d034602f80bf1ef601cc367855b2aae224c410884131aa03249f983730dce033ea4f8ad881931aa417486a309cd01ce560805f24ee223494d95f906e60d1c02f8ad7293e01cc56c40bf84c20d1c0518f230029028e02f8ae10f92223494d81388113192456a40698c7a0e84299403582ae23c401a8503021a01a41b980251d7a527c067826880d323c404488e9021a00d42818069002e664c75e855b0afe033caab82691b66225ca4f876100aa16742968c7a80d323c404480350a060434034833118d201cc175826927e66404378803d1d7a1d242ad839101fa1a0463d4089806a140c0868263011201a41988c6900e60ddc17580c904d1022608680491d7a033caab82691132527cbbd876306e608149488627007900d6281810d04c65f0c01a86e30662055c47880890c5619cc33692ef11d2305c4468a8f24ba4d041344089821a21a433b403582ae5f0c281810d11e20dfc01a88e9011216249989981195d00d647897c3006a028a044cc19021a00441349303113e1d745bb867680bb))) (q (ReplayFast.packedGroup 6 0x3400080cb002e43fc0088015004e001c037967f0d364b2418581e903de533cb3e4017802a24a40374011801a000450a80cb002a00243b490ff01fe0b4c007c5510c7a01ba004c0090002003c09280cb2219003e1ca80098012002e00080ca801300bc0078009115200a42e78a66801343fc1ac80010c86026a002c001001206dc7bd800f010600040028a30800706dc000c0030a22005c005800d003a003c001854f2e42000418f80eb0a2200443da801b0e361ae401086da802f007c0134003803a002c00097032fb60c7c00b85b7135e003c006801b072a000c020804e802f002c00b865d27e261a4be384d52e3a000c0be40178002002cbed9797001a0f2400b90cb002201441f7802b063e16d400c83950045005e00597211eae5f6cbcb83c9004a00b42da9809006a005a016c00b2fb601c42dc92570675009600597db00220094015c33b0b710096000979700165f6c00883ef0f6a0f24b90831f001a16d400c802306aa050a011c00f00a604841bf802d241d006e0498f931fa60634849400b80220074000800b104e402c268400b80360074007800b00365fdc0c4800d29010086072835512520e5a00dc01d2649000600e801100022af400d8079285200843e78679010200cc32883f304125c3c35b851124f100860008abd012a1444bcb80768037000455e8651096e1444aec927b271216ea000c01d096e006c2688abd0002248200dc01d0022194425b801b271205a42df401d812e002200dcabd00223c4ca1484b70ca202542a784dd0cb23bb4047801b057616a4007805b0051006e34a918d0bfe0fa40ea83128033006c09e8114801305dc0044001801a0094006800f000200540278019036e535c1bf80748033007401e8655001a003c00c8a31145a1b142f193bd0b0e162451587111449006600a8257003a190c01e80190ad61914a7c4019801e0034000803d18fe31ec1bf85e30b0e1624008801919050076006800f014a00740db8dbb0165007600780bd001a029400e8023015e19cc00880c3004a00f440580c504ae190c01080f3004b0b1400183948047022c05e800f002210545b58021007100762c38011018500660078011264a02dca4082750052485490b97db01d6161c905971318e603849014017a03a0284638400d800a1d3ccc999010092517435c801709b23bb4789959900320174b6590cb2e3e009c1079975064e194406394010019006600280493202009200bc0053202005c011802a802f0014024971f2e420174cc986b90e9e517486597032fb6009c107805f0db61944063831f001b0b74c404005807600743a497770e8e1ae400b800526e24dbc31f8647085e003400c80312e421b6c0134031a43a3dea00cc01905a6031c00781b70fce4c3400540199ef60064910868b004e04fcc4180c680335c84c4980fe801b0074002936f0c8e18fc0068f7b0076044c3da814500964882002c01d0e92005c35c8747001a0014089964f028a057404d8643004e00640188326800b00743a387490d72005c01f86b72eee00347bd803b0136009c0338643008a011c00281c502664cdc021845f09760a241fa87c2800b1d2400b80270e8e019c02280470c86154434087a704da0012023c6b92be259ac19540458d6a190c2a88749002e1ab43a39777140609dc14082730d02093c9b28065051206b4c5b83c32c825d1c03d86290d2100feb90809b004e624c36d8643065200c61398a02803b568401d8f7b008e03740268743003a009c033806a803b013401d8f7b001a011402380dd0a9e155c1b981891bd6026c0d581750c86024401384e5047e00cc12f803f023e00740618ca50d8a14040958b9f175609bc030401d804e190c2a780550062007409540318a9e009c003831305d215442ab8031025e04aa018c02701560c641e2803080ab00cc08f8027025609bc0978c8b0aee22f201fc027000e0c4c17483a3047e197421e87431ef6155c1b9849d2cfe1a2c342845f0976034c72685ef0f8621bc1fa9825057a085402a8031191615dc0669115225e10142908e3c8063149c8979061007e00c202acf7b01863294a8386c50a02225c5cf87a4809b00ec7bd800d008a011c06e85510a9e1bbc3a0902b009a024404d817502e2190c22f84bb004e0fd41d9844104a6071409395f12cd61162026c55706e63dec1c8863d009a030c6529507226200f4446949b173d0136007902b0af6410475b843e808f5684023404b8c860f8421b4047af2e01140068f7b0076478491087410cfe1ad4023838d05a6009c178800709ca154c3d7804d038a03940874047a3c2488433f800f0b2a17d4bf980f101da158c02a8008808b3914006c03b293e214c0d4804500f200340314045a93e00ec42981a9099a5f5c7bd81a3008a011c2aa80dd0a65011e2a8842f086a5a349104045808e00ec4298113293e06a426697d702820204022843b086a021494e40458076214c089949f0352050403f8099268a011426694c50aaa18f40318a0300b1011ea4f803b10a606a49a281a302263dec33c86850252488201dc0690a82523c378949f099a00ec33c868502065d8c0af816502d21474023838d1bd6012c04d86b50aa2190c01384e5147a0e9c0558470808f13343788679293e1ad4023835501be009a023c00f0cf2527c023843700ae5fda035c0070ebd) (q (ReplayFast.packedGroup 2 0x1c005816911220004065800e8017002c000800702c2032c2eb800f82225eac00a400b801600040038013004e0bec0aa81b71f0e624c00a8189033e4dd4287820b242e40fc90891b1212645a427b8105006e086cc6a96dc800f003400080cb1ef60054003800f23c1001e00680010196005c0088087226a) (ReplayFast.packedGroup 0 0x140008177000600340044003800205dc0014001801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38518 : (runProg 6 (evenMask 217) (s38518,get4 s38518 0) p38518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h106 h109 h111 h119 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s38518 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R (R Z7079 u16 16) u111 111),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R Z4772 u78 78),(R Z7773 u111 111),(R Z941 u27 27)⟩,⟨(R u4 Z1828 4),Z5302,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,(R Z6193 u30 30),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z172 68),Z3860,(R Z7248 u30 30),(R u68 Z172 68)⟩,⟨Z1117,(R (R Z4886 u78 78) u124 124),Z1117,Z1117⟩,⟨Z1992,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1992,Z1992⟩,⟨(R u120 Z2900 120),(R Z6533 u30 30),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z384,(R (R Z4194 u27 27) u91 91),(R Z7453 u16 16),Z384⟩,⟨(R Z1310 u30 30),Z5000,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2210,Z5576,Z2210,Z2210⟩,⟨(R Z3075 u64 64),Z6753,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z675 u13 13) u16 16) u30 30),Z4491,(R (R Z7651 u30 30) u64 64),(R (R (R Z675 u13 13) u16 16) u30 30)⟩,⟨Z1567,(R (R Z5154 u106 106) u124 124),Z1567,Z1567⟩,⟨Z2411,(R Z5788 u106 106),Z2411,Z2411⟩,⟨Z3386,(R Z6891 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3710,Z7123,(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4802 u27 27) u78 78) u91 91),(R Z7807 u64 64),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),Z5329,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2696,(R Z6318 u16 16),Z2696,Z2696⟩⟩,⟨⟨Z230,Z3883,Z7283,Z230⟩,⟨Z1135,Z4909,Z1135,Z1135⟩,⟨Z2034,(R (R Z5475 u27 27) u91 91),Z2034,Z2034⟩,⟨(R u57 Z2921 57),(R Z6589 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z459,(R Z4274 u106 106),(R (R Z7473 u16 16) u64 64),Z459⟩,⟨Z1334,(R Z5020 u106 106),Z1334,Z1334⟩,⟨Z2243,Z5675,Z2243,Z2243⟩,⟨Z3199,(R (R Z6792 u16 16) u64 64),Z3199,Z3199⟩⟩,⟨⟨Z736,(R (R Z4578 u106 106) u124 124),(R Z7693 u30 30),Z736⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5196,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5852,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3458,(R Z6941 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3757,Z7147,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4825 u78 78),(R Z7834 u111 111),(R u53 Z1027 53)⟩,⟨Z1931,(R Z5380 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2741 117),Z6378,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z302,(R (R Z4037 u78 78) u124 124),(R Z7417 u16 16),Z302⟩,⟨Z1169,(R (R Z4937 u27 27) u91 91),Z1169,Z1169⟩,⟨(R u120 Z2073 120),(R (R Z5502 u27 27) u91 91),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6662 u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4330 u27 27) u91 91) u106 106),(R Z7512 u30 30),(R Z540 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5067,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5707,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3244,(R Z6838 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u1 Z817 1),(R Z4662 u124 124),(R Z7722 u64 64),(R u1 Z817 1)⟩,⟨Z1738,Z5223,Z1738,Z1738⟩,⟨(R Z2505 u111 111),Z6014,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3528,(R Z6991 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R Z7197 u16 16),(R u4 Z154 4)⟩,⟨Z1076,(R Z4857 u78 78),Z1076,Z1076⟩,⟨Z1962,(R (R Z5422 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u117 Z2784 117),Z6462,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4109 u124 124),(R Z7435 u16 16),(R u4 Z335 4)⟩,⟨(R u120 Z1218 120),(R (R (R Z4963 u27 27) u91 91) u124 124),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2151,Z5540,Z2151,Z2151⟩,⟨Z2999,Z6719,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4364 u27 27) u91 91),(R (R Z7594 u30 30) u111 111),(R u68 Z583 68)⟩,⟨Z1531,(R Z5105 u106 106),Z1531,Z1531⟩,⟨Z2363,Z5746,Z2363,Z2363⟩,⟨Z3337,(R Z6860 u111 111),Z3337,Z3337⟩⟩,⟨⟨Z894,(R Z4740 u78 78),(R (R Z7745 u30 30) u111 111),Z894⟩,⟨Z1796,Z5262,Z1796,Z1796⟩,⟨Z2585,(R Z6110 u16 16),Z2585,Z2585⟩,⟨Z3593,(R Z7030 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R Z7085 u30 30),(R u1 Z11 1)⟩,⟨Z956,(R Z4778 u78 78),(R Z7784 u111 111),Z956⟩,⟨(R u4 Z1836 4),(R (R Z5313 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2661 u119 119),Z6214,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u1 Z176 1),Z3866,(R Z7253 u30 30),(R u1 Z176 1)⟩,⟨Z1121,(R (R Z4891 u78 78) u124 124),Z1121,Z1121⟩,⟨Z2001,(R (R Z5459 u27 27) u91 91),Z2001,Z2001⟩,⟨(R u120 Z2904 120),(R Z6541 u30 30),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4229,(R (R Z7458 u16 16) u111 111),(R u1 Z402 1)⟩,⟨Z1316,Z5005,Z1316,Z1316⟩,⟨Z2223,Z5654,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6759,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z705,(R Z4516 u106 106),(R Z7672 u64 64),Z705⟩,⟨Z1593,Z5163,Z1593,Z1593⟩,⟨Z2421,Z5802,Z2421,Z2421⟩,⟨Z3417,(R Z6902 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7128 u30 30),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4807 u27 27) u78 78) u91 91),(R Z7811 u64 64),(R u4 Z990 4)⟩,⟨(R u53 Z1881 53),Z5339,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2716 u124 124),(R Z6334 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z249,(R Z3935 u106 106),(R Z7290 u111 111),Z249⟩,⟨Z1146,Z4915,Z1146,Z1146⟩,⟨(R Z2053 u56 56),(R (R Z5480 u27 27) u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2928 57),Z6606,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z469,(R Z4301 u124 124),(R Z7477 u16 16),Z469⟩,⟨Z1338,Z5027,Z1338,Z1338⟩,⟨Z2250,Z5687,Z2250,Z2250⟩,⟨Z3204,(R Z6819 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u77 Z743 77),(R Z4584 u106 106),Z7699,(R u77 Z743 77)⟩,⟨(R u65 Z1692 65),Z5207,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z5868,Z2493,Z2493⟩,⟨Z3488,(R Z6958 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3761,Z7163,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4842 u78 78),(R (R Z7841 u64 64) u111 111),(R u53 Z1043 53)⟩,⟨Z1940,Z5388,Z1940,Z1940⟩,⟨(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z6398 u64 64),(R (R (R u117 Z2752 117) u119 119) u125 125),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩⟩,⟨⟨Z315,Z4052,(R Z7421 u16 16),Z315⟩,⟨(R Z1179 u119 119),Z4943,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u57 Z2086 57),Z5521,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),(R Z6677 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4336 u27 27) u91 91),(R Z7521 u64 64),(R Z545 u91 91)⟩,⟨(R Z1469 u30 30),(R Z5078 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2293 u124 124),(R Z5716 u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R (R Z3263 u111 111) u119 119) u125 125),(R Z6843 u30 30),(R (R (R Z3263 u111 111) u119 119) u125 125),(R (R (R Z3263 u111 111) u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4682 u124 124),(R Z7727 u111 111),(R u65 Z849 65)⟩,⟨(R Z1760 u106 106),Z5229,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6042 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3538,(R Z6997 u30 30),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R (R Z7201 u16 16) u64 64),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),(R (R Z4863 u78 78) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1968,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1968,Z1968⟩,⟨(R u117 Z2788 117),Z6486,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4134,(R Z7440 u16 16),(R u4 Z347 4)⟩,⟨Z1235,Z4968,Z1235,Z1235⟩,⟨Z2160,(R Z5550 u106 106),Z2160,Z2160⟩,⟨(R u57 Z3010 57),Z6725,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4368 u27 27) u91 91),(R Z7604 u64 64),(R u68 Z590 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5112 u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2367,(R Z5756 u106 106),Z2367,Z2367⟩,⟨Z3352,(R Z6871 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z901,(R (R Z4748 u78 78) u124 124),(R (R Z7751 u30 30) u111 111),Z901⟩,⟨Z1803,(R Z5268 u106 106),Z1803,Z1803⟩,⟨Z2602,(R Z6129 u30 30),Z2602,Z2602⟩,⟨Z3613,(R Z7036 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,Z7109,(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R Z4788 u78 78),(R Z7790 u64 64),(R Z968 u91 91)⟩,⟨(R u68 Z1851 68),(R (R Z5318 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2669,(R Z6294 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z207 65),Z3875,(R Z7262 u111 111),(R u65 Z207 65)⟩,⟨Z1125,(R Z4897 u78 78),Z1125,Z1125⟩,⟨Z2016,(R (R (R Z5464 u27 27) u91 91) u106 106),Z2016,Z2016⟩,⟨(R u120 (R Z2908 u119 119) 120),(R Z6553 u30 30),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4241 u124 124),(R Z7463 u16 16),(R u65 Z422 65)⟩,⟨Z1325,Z5010,Z1325,Z1325⟩,⟨Z2235,Z5661,Z2235,Z2235⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6781 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z725,(R Z4543 u124 124),(R Z7682 u111 111),Z725⟩,⟨(R (R Z1600 u91 91) u96 96),Z5177,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2454,Z5809,Z2454,Z2454⟩,⟨Z3424,(R Z6914 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7133 u30 30),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4812 u27 27) u78 78) u91 91),(R Z7817 u64 64),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5362,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z6350,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z270,(R Z3987 u78 78),(R Z7400 u16 16),Z270⟩,⟨Z1156,(R (R Z4922 u27 27) u91 91),Z1156,Z1156⟩,⟨(R u120 Z2059 120),(R (R Z5492 u27 27) u91 91),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2933 121),Z6622,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4310,(R (R Z7482 u16 16) u64 64),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1407 32),Z5041,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2256,Z5692,Z2256,Z2256⟩,⟨(R Z3208 u125 125),(R Z6828 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z793,Z4604,(R Z7704 u64 64),Z793⟩,⟨(R u65 Z1703 65),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2497,(R Z5970 u16 16),Z2497,Z2497⟩,⟨Z3495,(R Z6970 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,(R Z7188 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4847 u78 78),(R (R Z7847 u64 64) u111 111),(R u117 Z1058 117)⟩,⟨Z1949,Z5401,Z1949,Z1949⟩,⟨(R u53 Z2760 53),Z6442,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z323,(R (R Z4062 u27 27) u91 91),(R Z7425 u16 16),Z323⟩,⟨(R u32 Z1184 32),(R (R Z4952 u27 27) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2125 121),Z5526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z6686 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4346 u27 27) u91 91),(R (R Z7565 u64 64) u111 111),(R u4 Z555 4)⟩,⟨(R Z1473 u13 13),(R (R (R Z5092 u27 27) u91 91) u106 106),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u109 (R u77 Z2330 77) 109),(R Z5722 u124 124),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨(R u120 Z3304 120),Z6848,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z864,(R Z4699 u124 124),(R Z7733 u30 30),Z864⟩,⟨(R Z1764 u106 106),(R Z5248 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6074,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,(R Z7006 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R Z7235 u111 111),(R u68 Z164 68)⟩,⟨Z1105,(R Z4869 u78 78),Z1105,Z1105⟩,⟨Z1973,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2819 53),Z6498,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4162,(R (R Z7444 u16 16) u30 30),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z4977,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2190,Z5557,Z2190,Z2190⟩,⟨(R u121 Z3037 121),Z6736,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z4388,(R Z7633 u30 30),(R u109 (R u77 Z638 77) 109)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5136,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u109 Z2382 109),(R Z5768 u106 106),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3359,(R Z6877 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z911,(R (R (R Z4753 u27 27) u78 78) u91 91),(R Z7759 u30 30),Z911⟩,⟨Z1814,(R Z5276 u106 106),Z1814,Z1814⟩,⟨Z2608,Z6142,Z2608,Z2608⟩,⟨Z3620,(R Z7070 u16 16),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R Z7118 u30 30),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4797 u78 78),(R Z7796 u64 64),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,(R Z6306 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z214 65),Z3879,Z7274,(R u65 Z214 65)⟩,⟨Z1129,Z4904,Z1129,Z1129⟩,⟨(R (R Z2028 u111 111) u119 119),(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u57 Z2916 57),(R Z6562 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4254 u27 27) u91 91),(R Z7468 u16 16),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1329,(R Z5015 u106 106),Z1329,Z1329⟩,⟨Z2239,(R Z5666 u106 106),Z2239,Z2239⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6785 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z730 u16 16),(R Z4556 u106 106),(R Z7688 u30 30),(R Z730 u16 16)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5190 u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2465,Z5838,Z2465,Z2465⟩,⟨Z3430,(R (R Z6936 u16 16) u30 30),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,Z7140,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4817 u78 78),(R Z7824 u111 111),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5372,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2735 53),(R Z6362 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4010 u78 78) u106 106),(R (R Z7410 u16 16) u64 64),(R Z279 u78 78)⟩,⟨Z1161,Z4928,Z1161,Z1161⟩,⟨(R u120 Z2066 120),(R (R Z5497 u27 27) u91 91),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2938 121),(R Z6642 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z515,(R (R Z4324 u27 27) u91 91),(R (R (R Z7487 u16 16) u64 64) u111 111),Z515⟩,⟨(R Z1418 u27 27),(R Z5054 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2267,Z5700,Z2267,Z2267⟩,⟨(R Z3233 u64 64),Z6833,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4616,(R Z7709 u111 111),(R (R Z808 u78 78) u96 96)⟩,⟨Z1729,(R (R Z5217 u27 27) u91 91),Z1729,Z1729⟩,⟨(R Z2501 u111 111),Z5998,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3505,Z6983,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3782,(R (R Z7192 u16 16) u30 30),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),(R Z4852 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z5417,Z1954,Z1954⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6450,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z330,Z4085,(R (R Z7431 u16 16) u111 111),Z330⟩,⟨(R u32 Z1196 32),(R (R Z4957 u27 27) u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2140,(R Z5532 u106 106),Z2140,Z2140⟩,⟨(R u121 Z2977 121),(R Z6702 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4358 u27 27) u91 91) u124 124),(R Z7587 u64 64),(R u68 Z574 68)⟩,⟨(R u77 Z1481 77),(R (R Z5097 u27 27) u91 91),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2359,Z5737,Z2359,Z2359⟩,⟨Z3321,(R Z6853 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z887,(R Z4726 u124 124),(R (R Z7738 u30 30) u111 111),Z887⟩,⟨Z1788,Z5256,Z1788,Z1788⟩,⟨Z2576,(R Z6097 u64 64),Z2576,Z2576⟩,⟨Z3585,(R Z7021 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3841,Z7243,(R u68 Z168 68)⟩,⟨Z1113,(R Z4874 u78 78),Z1113,Z1113⟩,⟨Z1977,(R (R Z5449 u27 27) u91 91),Z1977,Z1977⟩,⟨(R u120 Z2896 120),Z6514,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4177 u124 124),(R (R Z7449 u16 16) u30 30),(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),Z4995,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R Z5569 u124 124),Z2198,Z2198⟩,⟨Z3066,Z6740,Z3066,Z3066⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z4410 u124 124),(R Z7646 u30 30),(R u109 (R u77 Z644 77) 109)⟩,⟨(R u32 Z1557 32),(R Z5145 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2407,(R (R Z5780 u106 106) u124 124),Z2407,Z2407⟩,⟨Z3378,(R Z6883 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z916,(R Z4761 u78 78),(R (R Z7765 u30 30) u64 64),Z916⟩,⟨Z1818,Z5284,Z1818,Z1818⟩,⟨Z2623,(R Z6166 u64 64),Z2623,Z2623⟩,⟨Z3637,(R Z7074 u16 16),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R (R Z7081 u16 16) u64 64),(R u1 Z5 1)⟩,⟨Z944,(R Z4773 u78 78),(R Z7775 u64 64),Z944⟩,⟨(R u4 Z1831 4),Z5305,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z6202,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z173 68),Z3861,(R Z7250 u30 30),(R u68 Z173 68)⟩,⟨Z1118,(R Z4887 u78 78),Z1118,Z1118⟩,⟨Z1995,(R (R Z5455 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u120 Z2901 120),(R Z6534 u30 30),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z387,(R (R Z4196 u27 27) u91 91),(R Z7455 u16 16),Z387⟩,⟨(R Z1311 u30 30),Z5001,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2212,Z5579,Z2212,Z2212⟩,⟨(R Z3077 u64 64),(R Z6754 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R Z676 u13 13) u16 16) u30 30),(R Z4501 u124 124),Z7656,(R (R (R Z676 u13 13) u16 16) u30 30)⟩,⟨Z1568,(R Z5156 u106 106),Z1568,Z1568⟩,⟨Z2418,Z5796,Z2418,Z2418⟩,⟨Z3412,Z6892,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,Z7124,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),Z7808,(R u4 Z986 4)⟩,⟨Z1871,(R Z5330 u106 106),Z1871,Z1871⟩,⟨(R u120 Z2699 120),(R Z6322 u16 16),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z237,Z3884,Z7285,Z237⟩,⟨Z1136,Z4910,Z1136,Z1136⟩,⟨Z2035,(R (R Z5476 u27 27) u91 91),Z2035,Z2035⟩,⟨(R u57 Z2922 57),Z6594,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z461,(R Z4275 u106 106),(R Z7474 u16 16),Z461⟩,⟨Z1335,Z5022,Z1335,Z1335⟩,⟨Z2245,(R Z5677 u124 124),Z2245,Z2245⟩,⟨Z3200,Z6795,Z3200,Z3200⟩⟩,⟨⟨Z737,(R (R Z4579 u106 106) u124 124),(R (R Z7694 u30 30) u111 111),Z737⟩,⟨Z1659,(R Z5198 u106 106),Z1659,Z1659⟩,⟨(R (R Z2480 u16 16) u64 64),Z5856,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3460,(R Z6942 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,Z7148,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4838 u78 78),Z7835,(R u53 Z1032 53)⟩,⟨Z1935,(R Z5381 u106 106),Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z6382,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z303,(R (R Z4038 u78 78) u124 124),(R Z7418 u16 16),Z303⟩,⟨Z1172,Z4938,Z1172,Z1172⟩,⟨(R u120 Z2076 120),(R (R (R Z5506 u27 27) u91 91) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2946,Z6666,Z2946,Z2946⟩⟩,⟨⟨Z541,(R (R (R Z4332 u27 27) u91 91) u106 106),Z7514,Z541⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5071,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2290 u106 106),(R Z5708 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u125 125),(R Z6839 u30 30),(R (R (R Z3258 u111 111) u119 119) u125 125),(R (R (R Z3258 u111 111) u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4663 u124 124),Z7723,(R u65 Z840 65)⟩,⟨Z1739,Z5224,Z1739,Z1739⟩,⟨Z2506,(R Z6018 u111 111),Z2506,Z2506⟩,⟨Z3530,(R Z6992 u30 30),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3799,(R Z7198 u16 16),(R u4 Z156 4)⟩,⟨Z1082,(R Z4858 u78 78),Z1082,Z1082⟩,⟨Z1963,(R (R Z5424 u27 27) u91 91),Z1963,Z1963⟩,⟨(R u117 Z2785 117),Z6466,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4112 u124 124),(R Z7436 u16 16),(R u4 Z340 4)⟩,⟨(R u120 Z1221 120),(R (R Z4964 u27 27) u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2154,(R Z5542 u106 106),Z2154,Z2154⟩,⟨(R u57 Z3000 57),Z6720,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4365 u27 27) u91 91),(R Z7595 u30 30),(R u68 Z586 68)⟩,⟨Z1533,Z5106,Z1533,Z1533⟩,⟨Z2364,(R Z5750 u124 124),Z2364,Z2364⟩,⟨Z3339,Z6861,Z3339,Z3339⟩⟩,⟨⟨Z895,(R (R Z4741 u78 78) u106 106),(R (R Z7747 u30 30) u64 64),Z895⟩,⟨Z1797,Z5263,Z1797,Z1797⟩,⟨Z2598,Z6114,Z2598,Z2598⟩,⟨Z3594,(R Z7031 u111 111),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R Z7094 u64 64),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R (R Z4781 u78 78) u124 124),(R Z7786 u64 64),(R Z964 u91 91)⟩,⟨(R u4 Z1837 4),(R (R Z5315 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2665 u119 119),Z6218,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u1 Z181 1),Z3868,(R (R Z7254 u30 30) u111 111),(R u1 Z181 1)⟩,⟨Z1122,(R Z4893 u78 78),Z1122,Z1122⟩,⟨Z2004,(R (R (R Z5461 u27 27) u91 91) u124 124),Z2004,Z2004⟩,⟨(R u120 Z2905 120),(R Z6545 u30 30),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4230,(R Z7459 u16 16),(R u65 Z415 65)⟩,⟨Z1319,Z5006,Z1319,Z1319⟩,⟨Z2224,Z5656,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6760,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z722,Z4520,(R Z7677 u64 64),Z722⟩,⟨Z1594,Z5164,Z1594,Z1594⟩,⟨(R Z2423 u45 45),(R Z5804 u124 124),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3418,Z6904,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7129 u30 30),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4808 u27 27) u78 78) u91 91),(R Z7812 u111 111),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),Z5352,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),(R (R Z6338 u16 16) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z250,(R Z3963 u124 124),(R (R Z7291 u64 64) u111 111),Z250⟩,⟨Z1151,(R Z4918 u124 124),Z1151,Z1151⟩,⟨(R Z2055 u56 56),(R (R Z5488 u27 27) u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2929 57),Z6610,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4302 u124 124),(R (R Z7478 u16 16) u64 64),(R Z487 u78 78)⟩,⟨Z1339,Z5028,Z1339,Z1339⟩,⟨Z2253,Z5688,Z2253,Z2253⟩,⟨(R Z3205 u125 125),Z6820,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u77 Z745 77),Z4596,Z7700,(R u77 Z745 77)⟩,⟨(R u65 Z1694 65),(R (R Z5208 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2494,Z5954,Z2494,Z2494⟩,⟨Z3489,(R Z6961 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R Z7166 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1044,(R Z4843 u78 78),(R Z7842 u64 64),Z1044⟩,⟨Z1942,Z5389,Z1942,Z1942⟩,⟨Z2753,(R Z6409 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z316,Z4056,(R (R Z7422 u16 16) u64 64),Z316⟩,⟨(R Z1180 u119 119),Z4945,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u57 Z2093 57),(R Z5522 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2950 57),(R Z6678 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,(R (R Z4342 u27 27) u91 91),(R (R Z7530 u30 30) u64 64),Z546⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z5088 u27 27) u91 91),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5718,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u120 Z3292 120),(R Z6844 u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4683 u124 124),(R Z7729 u64 64),(R u65 Z851 65)⟩,⟨Z1761,(R Z5232 u124 124),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6054,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3540,(R (R Z6998 u30 30) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3808,(R Z7212 u111 111),(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1970,(R (R Z5429 u27 27) u91 91),Z1970,Z1970⟩,⟨(R u117 Z2789 117),(R Z6490 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4142,(R (R Z7441 u16 16) u111 111),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),Z4970,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,Z5552,Z2161,Z2161⟩,⟨(R u57 Z3011 57),Z6731,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4380,(R Z7617 u64 64),(R u68 Z592 68)⟩,⟨(R Z1548 u96 96),(R Z5128 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2368,(R (R Z5758 u106 106) u124 124),Z2368,Z2368⟩,⟨Z3353,(R Z6873 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z903,(R Z4749 u78 78),(R (R Z7753 u30 30) u64 64),Z903⟩,⟨Z1805,(R Z5272 u106 106),Z1805,Z1805⟩,⟨Z2604,(R Z6130 u30 30),Z2604,Z2604⟩,⟨Z3614,(R Z7038 u16 16),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,Z7113,(R u1 Z16 1)⟩,⟨(R Z969 u91 91),(R (R Z4789 u78 78) u106 106),(R Z7791 u111 111),(R Z969 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z5320 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,(R Z6298 u16 16),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z208 65),Z3876,(R Z7264 u64 64),(R u65 Z208 65)⟩,⟨Z1126,(R (R Z4901 u78 78) u124 124),Z1126,Z1126⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R (R Z5466 u27 27) u91 91) u106 106),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u120 (R Z2909 u119 119) 120),(R Z6554 u30 30),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4242 u124 124),(R Z7464 u16 16),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1326,Z5011,Z1326,Z1326⟩,⟨(R Z2236 u111 111),Z5662,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6782 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z726 u13 13) u16 16),(R Z4544 u124 124),(R Z7684 u64 64),(R (R Z726 u13 13) u16 16)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5178,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2455,Z5810,Z2455,Z2455⟩,⟨Z3425,(R Z6916 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R (R Z7134 u30 30) u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4814 u78 78),Z7819,(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z5363 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2728 53),Z6354,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7401 u16 16) u30 30),(R Z275 u78 78)⟩,⟨Z1157,Z4925,Z1157,Z1157⟩,⟨Z2060,(R (R Z5493 u27 27) u91 91),Z2060,Z2060⟩,⟨(R u121 Z2934 121),(R Z6626 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4314 u27 27) u91 91),(R (R Z7483 u16 16) u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨Z1409,Z5045,Z1409,Z1409⟩,⟨Z2258,Z5693,Z2258,Z2258⟩,⟨(R Z3209 u125 125),(R Z6829 u30 30),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4609 u124 124),Z7706,(R (R Z805 u78 78) u96 96)⟩,⟨Z1706,(R (R Z5213 u27 27) u91 91),Z1706,Z1706⟩,⟨Z2498,Z5982,Z2498,Z2498⟩,⟨Z3498,Z6978,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,(R Z7189 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4848 u78 78),(R (R Z7850 u64 64) u111 111),(R u117 Z1059 117)⟩,⟨Z1950,Z5402,Z1950,Z1950⟩,⟨(R u53 Z2761 53),(R Z6445 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z327,(R (R Z4064 u27 27) u91 91),(R Z7428 u16 16),Z327⟩,⟨(R u32 Z1187 32),(R (R Z4954 u27 27) u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5529 u124 124),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2954 57),Z6694,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4347 u27 27) u91 91),Z7574,(R u4 Z560 4)⟩,⟨Z1475,(R (R Z5093 u27 27) u91 91),Z1475,Z1475⟩,⟨(R u109 (R u77 Z2339 77) 109),Z5723,(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨(R (R Z3313 u96 96) u124 124),Z6850,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z871,(R Z4721 u124 124),(R Z7735 u30 30),Z871⟩,⟨Z1765,Z5249,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6078,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,(R Z7008 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R Z7237 u64 64),(R u68 Z165 68)⟩,⟨Z1107,(R Z4870 u78 78),Z1107,Z1107⟩,⟨Z1974,(R (R Z5445 u27 27) u91 91),Z1974,Z1974⟩,⟨(R u53 Z2820 53),Z6502,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4164,(R (R Z7445 u16 16) u30 30),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),Z4991,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z5558,Z2194,Z2194⟩,⟨(R u121 Z3039 121),Z6737,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u77 Z639 77),Z4396,Z7639,(R u77 Z639 77)⟩,⟨Z1553,Z5137,Z1553,Z1553⟩,⟨Z2388,(R (R Z5771 u106 106) u124 124),Z2388,Z2388⟩,⟨Z3373,(R Z6878 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z913,(R Z4756 u78 78),(R (R Z7760 u30 30) u111 111),Z913⟩,⟨Z1815,Z5279,Z1815,Z1815⟩,⟨Z2609,Z6146,Z2609,Z2609⟩,⟨Z3632,(R Z7071 u16 16),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7119,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z4798 u78 78),Z7803,(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R (R Z5325 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,(R Z6307 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3880,(R Z7275 u111 111),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1130,Z4905,Z1130,Z1130⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R (R Z5471 u27 27) u91 91) u106 106),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u57 Z2917 57),(R (R Z6565 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4258,(R Z7469 u16 16),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1330,(R Z5016 u106 106),Z1330,Z1330⟩,⟨(R Z2240 u111 111),(R (R Z5669 u106 106) u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3196,(R Z6787 u16 16),Z3196,Z3196⟩⟩,⟨⟨(R u77 Z732 77),(R Z4562 u106 106),(R Z7689 u30 30),(R u77 Z732 77)⟩,⟨(R u32 Z1611 32),(R Z5191 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2475 u64 64),Z5842,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3452,(R Z6937 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3732,Z7141,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4819 u78 78),(R Z7827 u111 111),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5373 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2736 53),Z6366,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4015 u78 78),(R Z7411 u16 16),(R Z280 u78 78)⟩,⟨Z1163,Z4930,Z1163,Z1163⟩,⟨(R u120 Z2068 120),(R (R Z5498 u27 27) u91 91),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2942 121),Z6646,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4326 u27 27) u91 91),Z7499,(R Z517 u27 27)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5055 u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2268,Z5701,Z2268,Z2268⟩,⟨(R Z3234 u64 64),Z6834,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z809 u96 96),Z4651,(R Z7711 u64 64),(R Z809 u96 96)⟩,⟨Z1734,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1734,Z1734⟩,⟨(R Z2502 u111 111),Z6002,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3517,Z6987,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3784,(R Z7193 u16 16),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R Z4853 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,(R (R Z5419 u27 27) u91 91),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6453 u30 30),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z332,Z4088,(R Z7432 u16 16),Z332⟩,⟨(R Z1205 u56 56),(R (R Z4959 u27 27) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2145,Z5533,Z2145,Z2145⟩,⟨(R u121 Z2979 121),(R (R Z6706 u64 64) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4359 u27 27) u91 91) u124 124),(R Z7588 u30 30),(R u68 Z577 68)⟩,⟨(R u77 Z1485 77),(R (R (R Z5099 u27 27) u91 91) u124 124),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2360,(R Z5740 u124 124),Z2360,Z2360⟩,⟨Z3325,(R Z6855 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z888,(R (R (R Z4736 u27 27) u78 78) u91 91),(R (R Z7740 u30 30) u64 64),Z888⟩,⟨Z1789,Z5257,Z1789,Z1789⟩,⟨Z2579,(R Z6098 u64 64),Z2579,Z2579⟩,⟨Z3586,Z7023,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3854,Z7244,(R u68 Z169 68)⟩,⟨Z1114,(R Z4875 u78 78),Z1114,Z1114⟩,⟨Z1982,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1982,Z1982⟩,⟨(R u120 Z2897 120),Z6518,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4178 u124 124),(R (R (R Z7450 u16 16) u30 30) u111 111),(R u68 Z377 68)⟩,⟨Z1288,Z4996,Z1288,Z1288⟩,⟨Z2202,Z5570,Z2202,Z2202⟩,⟨Z3072,Z6743,Z3072,Z3072⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z4412 u124 124),(R Z7647 u30 30),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u32 Z1561 32),Z5146,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2408,(R Z5782 u106 106),Z2408,Z2408⟩,⟨Z3382,(R Z6886 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z917,(R Z4762 u78 78),(R (R (R Z7767 u30 30) u64 64) u111 111),Z917⟩,⟨(R u4 Z1822 4),(R Z5295 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,(R Z6174 u16 16),Z2634,Z2634⟩,⟨Z3639,(R Z7076 u16 16),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,Z7083,(R u1 Z9 1)⟩,⟨Z947,(R (R Z4774 u78 78) u106 106),(R Z7779 u111 111),Z947⟩,⟨(R u4 Z1833 4),(R Z5310 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z6206,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z174 68),Z3862,(R Z7251 u30 30),(R u68 Z174 68)⟩,⟨Z1119,(R Z4888 u78 78),Z1119,Z1119⟩,⟨Z1998,(R (R Z5457 u27 27) u91 91),Z1998,Z1998⟩,⟨(R u120 Z2902 120),(R Z6537 u30 30),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4212,(R Z7456 u16 16),(R u1 Z389 1)⟩,⟨(R Z1313 u30 30),(R Z5002 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2213,(R Z5585 u124 124),Z2213,Z2213⟩,⟨(R Z3078 u64 64),Z6755,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R Z4502 u124 124),(R Z7659 u64 64),(R (R Z677 u13 13) u30 30)⟩,⟨Z1569,Z5158,Z1569,Z1569⟩,⟨Z2419,(R Z5799 u124 124),Z2419,Z2419⟩,⟨Z3413,Z6895,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R Z7125 u111 111),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4804 u27 27) u78 78) u91 91),(R Z7809 u111 111),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z5331,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2704 120),(R Z6326 u16 16),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z243,Z3885,(R Z7286 u64 64),Z243⟩,⟨Z1137,(R Z4911 u106 106),Z1137,Z1137⟩,⟨Z2039,(R (R (R Z5478 u27 27) u91 91) u124 124),Z2039,Z2039⟩,⟨(R u57 Z2926 57),(R Z6598 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z462,Z4286,(R Z7475 u16 16),Z462⟩,⟨Z1336,Z5023,Z1336,Z1336⟩,⟨Z2247,Z5678,Z2247,Z2247⟩,⟨Z3202,(R Z6796 u30 30),Z3202,Z3202⟩⟩,⟨⟨Z739,(R (R Z4580 u106 106) u124 124),(R (R Z7696 u30 30) u64 64),Z739⟩,⟨(R u1 Z1663 1),Z5199,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R Z5861 u124 124),Z2491,Z2491⟩,⟨Z3462,(R (R Z6943 u16 16) u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R Z7149 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4839 u78 78) u106 106),(R Z7837 u111 111),(R u53 Z1038 53)⟩,⟨Z1937,Z5383,Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z6386,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z304,(R Z4046 u78 78),(R Z7419 u16 16),Z304⟩,⟨(R Z1177 u119 119),Z4940,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2078,(R (R (R Z5507 u27 27) u91 91) u124 124),Z2078,Z2078⟩,⟨(R u57 Z2947 57),(R Z6670 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4334 u27 27) u91 91),Z7517,(R Z543 u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5073 u27 27) u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5714 u106 106) u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z6840 u30 30),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4664 u124 124),(R Z7724 u111 111),(R u65 Z843 65)⟩,⟨Z1744,(R Z5225 u106 106),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6022,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,(R Z6995 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R (R Z7199 u16 16) u111 111),(R u4 Z157 4)⟩,⟨Z1088,(R (R Z4859 u78 78) u106 106),Z1088,Z1088⟩,⟨Z1965,(R (R Z5425 u27 27) u91 91),Z1965,Z1965⟩,⟨(R u117 Z2786 117),Z6470,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4126,(R Z7438 u16 16),(R u4 Z341 4)⟩,⟨(R u120 Z1224 120),(R (R Z4965 u27 27) u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2157,(R (R Z5548 u106 106) u124 124),Z2157,Z2157⟩,⟨(R u57 Z3001 57),(R Z6721 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4366 u27 27) u91 91),(R (R Z7596 u30 30) u64 64),(R u68 Z587 68)⟩,⟨Z1535,Z5108,Z1535,Z1535⟩,⟨Z2365,(R Z5751 u124 124),Z2365,Z2365⟩,⟨Z3341,(R Z6862 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z897,(R Z4742 u78 78),(R Z7749 u30 30),Z897⟩,⟨Z1799,Z5266,Z1799,Z1799⟩,⟨Z2600,Z6122,Z2600,Z2600⟩,⟨Z3595,(R Z7033 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,Z7095,(R u1 Z13 1)⟩,⟨Z966,(R Z4782 u78 78),Z7787,Z966⟩,⟨(R u4 Z1838 4),(R (R Z5316 u27 27) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R Z6222 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3873,(R (R Z7256 u30 30) u64 64),(R u65 Z202 65)⟩,⟨Z1123,(R (R Z4895 u78 78) u124 124),Z1123,Z1123⟩,⟨Z2007,(R (R Z5462 u27 27) u91 91),Z2007,Z2007⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z6549 u30 30),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4231,(R (R Z7460 u16 16) u64 64),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1320,Z5007,Z1320,Z1320⟩,⟨Z2225,Z5658,Z2225,Z2225⟩,⟨Z3158,(R Z6761 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z723,Z4528,Z7678,Z723⟩,⟨Z1595,(R Z5175 u124 124),Z1595,Z1595⟩,⟨(R Z2424 u45 45),Z5806,(R Z2424 u45 45),(R Z2424 u45 45)⟩,⟨Z3420,Z6906,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7131 u30 30),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R Z7814 u64 64),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R Z5353 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),(R Z6342 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z251,Z3971,(R Z7398 u16 16),Z251⟩,⟨Z1153,Z4919,Z1153,Z1153⟩,⟨(R Z2056 u56 56),(R (R Z5489 u27 27) u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2930 121),Z6614,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4303 u124 124),(R Z7479 u16 16),(R (R Z488 u78 78) u106 106)⟩,⟨Z1340,(R Z5039 u124 124),Z1340,Z1340⟩,⟨Z2254,(R Z5690 u124 124),Z2254,Z2254⟩,⟨(R Z3206 u125 125),Z6824,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z756 u111 111),Z4600,Z7701,(R Z756 u111 111)⟩,⟨(R u65 Z1698 65),(R (R Z5210 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z5958,Z2495,Z2495⟩,⟨Z3491,Z6964,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R Z7169 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4844 u78 78),(R Z7843 u111 111),(R u117 Z1053 117)⟩,⟨Z1945,Z5397,Z1945,Z1945⟩,⟨(R u53 Z2758 53),Z6418,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z317,Z4057,(R Z7423 u16 16),Z317⟩,⟨(R Z1181 u119 119),Z4950,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5523,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2951 57),Z6682,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4344 u27 27) u91 91),Z7535,(R u4 Z548 4)⟩,⟨(R (R Z1471 u13 13) u30 30),(R (R Z5090 u27 27) u91 91),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R u109 Z2326 109),Z5719,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3293,(R (R Z6845 u30 30) u111 111),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z854 65),Z4691,(R (R Z7731 u64 64) u111 111),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),Z5234,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6061 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3546,(R (R Z7000 u30 30) u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R Z7224 u111 111),(R u68 Z162 68)⟩,⟨Z1103,(R (R Z4866 u78 78) u106 106),Z1103,Z1103⟩,⟨Z1971,(R (R Z5430 u27 27) u91 91),Z1971,Z1971⟩,⟨(R u53 Z2817 53),(R Z6493 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4143,(R Z7442 u16 16),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),Z4972,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2162,Z5553,Z2162,Z2162⟩,⟨(R u57 Z3013 57),(R Z6733 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z595,(R Z4382 u106 106),Z7625,Z595⟩,⟨(R (R Z1549 u78 78) u96 96),Z5131,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u109 Z2376 109),(R Z5759 u106 106),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3355,Z6874,Z3355,Z3355⟩⟩,⟨⟨Z905,(R Z4750 u78 78),(R Z7755 u30 30),Z905⟩,⟨Z1808,(R (R Z5274 u106 106) u124 124),Z1808,Z1808⟩,⟨Z2606,Z6134,Z2606,Z2606⟩,⟨Z3615,(R Z7043 u30 30),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R Z7115 u111 111),(R u1 Z17 1)⟩,⟨Z970,(R Z4792 u78 78),(R Z7793 u64 64),Z970⟩,⟨(R u68 Z1854 68),(R (R Z5321 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,(R Z6302 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3877,Z7267,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1127,(R (R Z4902 u78 78) u124 124),Z1127,Z1127⟩,⟨(R Z2026 u119 119),(R (R (R Z5467 u27 27) u91 91) u106 106),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u120 (R Z2910 u119 119) 120),(R (R Z6557 u30 30) u111 111),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4247,(R (R Z7465 u16 16) u111 111),(R u65 Z427 65)⟩,⟨Z1327,(R Z5012 u106 106),Z1327,Z1327⟩,⟨(R Z2237 u111 111),(R Z5663 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z6783 u16 16) u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z728 u13 13) u16 16),Z4547,(R (R Z7686 u64 64) u111 111),(R (R Z728 u13 13) u16 16)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5184 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2456,(R Z5814 u124 124),Z2456,Z2456⟩,⟨Z3427,(R Z6934 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R (R Z7136 u30 30) u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4815 u78 78),(R Z7822 u64 64),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5364,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2729 53),Z6358,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7402 u16 16),(R Z276 u78 78)⟩,⟨Z1158,Z4926,Z1158,Z1158⟩,⟨(R u120 Z2062 120),(R (R Z5494 u27 27) u91 91),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2936 121),Z6630,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R (R Z4316 u27 27) u91 91),(R (R Z7485 u16 16) u64 64),Z493⟩,⟨(R u32 Z1412 32),Z5046,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2264,Z5697,Z2264,Z2264⟩,⟨Z3211,Z6830,Z3211,Z3211⟩⟩,⟨⟨(R Z806 u78 78),(R Z4611 u124 124),Z7707,(R Z806 u78 78)⟩,⟨Z1712,(R (R Z5215 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2499,(R Z5989 u30 30),Z2499,Z2499⟩,⟨Z3501,(R Z6981 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,(R Z7190 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4849 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,Z5407,Z1951,Z1951⟩,⟨(R u53 Z2762 53),(R Z6446 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z328,Z4080,(R Z7429 u16 16),Z328⟩,⟨(R u32 Z1190 32),(R (R Z4955 u27 27) u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5530,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2955 57),(R Z6697 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4349 u27 27) u91 91),(R Z7577 u64 64),(R u4 Z561 4)⟩,⟨(R u77 Z1476 77),(R (R Z5095 u27 27) u91 91),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5724,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3317,Z6851,Z3317,Z3317⟩⟩,⟨⟨Z882,(R Z4722 u124 124),(R Z7736 u30 30),Z882⟩,⟨Z1782,Z5252,Z1782,Z1782⟩,⟨Z2560,Z6082,Z2560,Z2560⟩,⟨Z3570,(R Z7015 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R Z7238 u30 30),(R u68 Z166 68)⟩,⟨Z1108,(R Z4871 u78 78),Z1108,Z1108⟩,⟨Z1975,(R (R Z5447 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u53 Z2821 53),Z6510,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4166,(R (R Z7447 u16 16) u30 30),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z4992 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2195,Z5566,Z2195,Z2195⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6738 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),Z4398,(R Z7642 u64 64),(R u109 (R u77 Z640 77) 109)⟩,⟨(R u32 Z1555 32),Z5139,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5773 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3375,(R Z6880 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z914,(R (R Z4758 u78 78) u106 106),(R (R Z7762 u30 30) u64 64),Z914⟩,⟨Z1816,(R Z5282 u124 124),Z1816,Z1816⟩,⟨Z2610,Z6150,Z2610,Z2610⟩,⟨Z3633,(R (R Z7072 u16 16) u30 30),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7120,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z7805 u111 111),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),(R (R Z5326 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2692 u56 56),(R (R Z6309 u16 16) u30 30),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3881,Z7279,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1132,(R (R Z4906 u27 27) u91 91),Z1132,Z1132⟩,⟨Z2030,(R (R (R Z5472 u27 27) u91 91) u106 106),Z2030,Z2030⟩,⟨(R u57 Z2918 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,Z4266,(R Z7470 u16 16),Z440⟩,⟨Z1331,(R (R Z5018 u106 106) u124 124),Z1331,Z1331⟩,⟨(R Z2241 u111 111),(R Z5670 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3197,(R Z6789 u16 16),Z3197,Z3197⟩⟩,⟨⟨(R u77 Z733 77),(R Z4567 u106 106),(R Z7691 u30 30),(R u77 Z733 77)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5193 u27 27) u91 91),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5846,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3455,(R Z6938 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3754,(R Z7142 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4820 u78 78),(R (R Z7831 u64 64) u111 111),(R u68 Z1016 68)⟩,⟨Z1924,(R Z5376 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2738 117),Z6370,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,(R Z4028 u78 78),(R Z7412 u16 16),Z281⟩,⟨Z1166,Z4931,Z1166,Z1166⟩,⟨(R u120 Z2070 120),(R (R (R Z5500 u27 27) u91 91) u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2943 121),(R Z6650 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z526,(R (R Z4327 u27 27) u91 91),(R Z7502 u30 30),Z526⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5058 u27 27) u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2273,(R Z5705 u124 124),Z2273,Z2273⟩,⟨(R Z3235 u64 64),Z6835,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4654,(R Z7717 u64 64),(R (R Z810 u78 78) u96 96)⟩,⟨Z1735,(R (R Z5220 u27 27) u91 91),Z1735,Z1735⟩,⟨(R Z2503 u111 111),Z6006,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3521,Z6988,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,(R Z7194 u16 16),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4854 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R (R Z5420 u27 27) u91 91),Z1959,Z1959⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6454 u30 30),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z333,Z4094,(R (R Z7433 u16 16) u64 64),Z333⟩,⟨(R u120 Z1212 120),(R (R Z4960 u27 27) u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2147,Z5536,Z2147,Z2147⟩,⟨(R u121 Z2981 121),(R Z6710 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4360 u27 27) u91 91) u124 124),(R Z7591 u30 30),(R u68 Z580 68)⟩,⟨(R u77 Z1487 77),(R (R Z5100 u27 27) u91 91),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2361,Z5742,Z2361,Z2361⟩,⟨Z3331,Z6858,Z3331,Z3331⟩⟩,⟨⟨Z891,(R Z4737 u78 78),(R Z7743 u30 30),Z891⟩,⟨Z1790,(R Z5258 u106 106),Z1790,Z1790⟩,⟨Z2581,(R Z6099 u64 64),Z2581,Z2581⟩,⟨Z3589,(R Z7026 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3858,(R Z7245 u111 111),(R u68 Z170 68)⟩,⟨Z1115,(R Z4883 u78 78),Z1115,Z1115⟩,⟨Z1984,(R (R Z5452 u27 27) u91 91),Z1984,Z1984⟩,⟨(R u120 Z2898 120),Z6526,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4182,(R (R Z7451 u16 16) u30 30),(R u68 Z378 68)⟩,⟨Z1291,Z4997,Z1291,Z1291⟩,⟨Z2207,Z5571,Z2207,Z2207⟩,⟨(R Z3073 u64 64),(R Z6747 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4414,(R Z7648 u30 30),(R (R u77 Z646 77) u78 78)⟩,⟨(R u32 Z1562 32),Z5147,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2409,(R (R Z5786 u106 106) u124 124),Z2409,Z2409⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩,⟨⟨(R Z938 u27 27),(R Z4767 u78 78),(R (R Z7768 u30 30) u64 64),(R Z938 u27 27)⟩,⟨(R u4 Z1825 4),Z5298,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z6182,Z2635,Z2635⟩,⟨Z3641,(R Z7077 u16 16),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3649,Z7084,(R u1 Z10 1)⟩,⟨Z950,(R Z4775 u78 78),Z7783,Z950⟩,⟨(R u4 Z1834 4),(R Z5311 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2660 u119 119),Z6210,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z175,Z3863,(R Z7252 u30 30),Z175⟩,⟨Z1120,(R Z4889 u78 78),Z1120,Z1120⟩,⟨Z1999,(R (R Z5458 u27 27) u91 91),Z1999,Z1999⟩,⟨(R u120 Z2903 120),(R Z6538 u30 30),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4220,(R Z7457 u16 16),(R u1 Z401 1)⟩,⟨Z1315,Z5003,Z1315,Z1315⟩,⟨Z2217,(R Z5653 u106 106),Z2217,Z2217⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6757,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4508,(R Z7666 u64 64),(R (R Z678 u16 16) u30 30)⟩,⟨Z1573,(R Z5162 u124 124),Z1573,Z1573⟩,⟨Z2420,Z5801,Z2420,Z2420⟩,⟨Z3415,(R Z6900 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7127 u64 64),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4806 u27 27) u78 78) u91 91),Z7810,(R u4 Z989 4)⟩,⟨(R u53 Z1877 53),Z5333,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2705 120),(R Z6330 u16 16),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z248,Z3886,(R Z7287 u111 111),Z248⟩,⟨Z1139,Z4912,Z1139,Z1139⟩,⟨Z2052,(R (R Z5479 u27 27) u91 91),Z2052,Z2052⟩,⟨(R u57 Z2927 57),Z6602,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z464,Z4290,(R (R Z7476 u16 16) u111 111),Z464⟩,⟨Z1337,(R Z5026 u124 124),Z1337,Z1337⟩,⟨Z2248,Z5679,Z2248,Z2248⟩,⟨Z3203,Z6818,Z3203,Z3203⟩⟩,⟨⟨(R u77 Z742 77),(R Z4583 u106 106),Z7697,(R u77 Z742 77)⟩,⟨(R u65 Z1689 65),Z5201,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2492,(R Z5866 u124 124),Z2492,Z2492⟩,⟨Z3465,(R (R Z6945 u16 16) u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7151 u64 64),Z88⟩,⟨(R u53 Z1041 53),(R Z4840 u78 78),(R Z7839 u64 64),(R u53 Z1041 53)⟩,⟨Z1939,(R Z5387 u124 124),Z1939,Z1939⟩,⟨(R u117 Z2751 117),Z6394,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z306,(R Z4048 u78 78),(R (R Z7420 u16 16) u111 111),Z306⟩,⟨(R Z1178 u119 119),(R Z4942 u106 106),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2083,(R (R Z5508 u27 27) u91 91),Z2083,Z2083⟩,⟨(R u57 Z2948 57),Z6674,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4335 u27 27) u91 91),Z7518,(R Z544 u91 91)⟩,⟨Z1447,Z5076,Z1447,Z1447⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5715 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R (R Z3261 u111 111) u119 119) u125 125),(R Z6842 u30 30),(R (R (R Z3261 u111 111) u119 119) u125 125),(R (R (R Z3261 u111 111) u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4681 u124 124),(R Z7726 u64 64),(R u65 Z845 65)⟩,⟨Z1750,Z5226,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6026 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3533,(R Z6996 u30 30),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R Z7200 u16 16),(R u4 Z158 4)⟩,⟨(R Z1098 u30 30),(R (R Z4861 u78 78) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,(R (R Z5426 u27 27) u91 91),Z1966,Z1966⟩,⟨(R u117 Z2787 117),Z6474,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4130 u27 27) u91 91),(R Z7439 u16 16),(R u4 Z346 4)⟩,⟨(R Z1229 u96 96),Z4967,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2159,(R Z5549 u106 106),Z2159,Z2159⟩,⟨(R u57 Z3002 57),Z6722,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4367 u27 27) u91 91),Z7601,(R u68 Z589 68)⟩,⟨Z1544,Z5109,Z1544,Z1544⟩,⟨Z2366,(R Z5755 u106 106),Z2366,Z2366⟩,⟨Z3351,Z6869,Z3351,Z3351⟩⟩,⟨⟨Z899,(R Z4745 u78 78),(R Z7750 u30 30),Z899⟩,⟨Z1802,Z5267,Z1802,Z1802⟩,⟨Z2601,Z6126,Z2601,Z2601⟩,⟨Z3596,(R (R Z7035 u64 64) u111 111),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R Z7108 u30 30),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R (R (R Z4784 u27 27) u78 78) u91 91),(R Z7788 u111 111),(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2668,Z6226,Z2668,Z2668⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3874,Z7261,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1124,(R Z4896 u78 78),Z1124,Z1124⟩,⟨Z2010,(R (R Z5463 u27 27) u91 91),Z2010,Z2010⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z6550 u30 30),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4234,(R Z7462 u16 16),(R u65 Z421 65)⟩,⟨Z1322,(R Z5009 u124 124),Z1322,Z1322⟩,⟨Z2230,(R Z5660 u124 124),Z2230,Z2230⟩,⟨(R Z3179 u64 64),(R Z6763 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z724,(R Z4542 u124 124),(R Z7681 u64 64),Z724⟩,⟨Z1599,Z5176,Z1599,Z1599⟩,⟨(R Z2427 u45 45),(R Z5808 u124 124),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3422,Z6913,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R Z7132 u30 30),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4811 u27 27) u78 78) u91 91),(R (R Z7816 u64 64) u111 111),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5360 u124 124),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2725 53),(R (R Z6346 u16 16) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z264,(R Z3986 u78 78),(R Z7399 u16 16),Z264⟩,⟨Z1155,Z4920,Z1155,Z1155⟩,⟨Z2058,(R (R (R Z5491 u27 27) u91 91) u124 124),Z2058,Z2058⟩,⟨(R u121 Z2932 121),(R Z6618 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4306,(R (R Z7480 u16 16) u111 111),(R Z490 u106 106)⟩,⟨Z1394,Z5040,Z1394,Z1394⟩,⟨Z2255,Z5691,Z2255,Z2255⟩,⟨(R Z3207 u125 125),(R Z6826 u111 111),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z791,Z4602,(R Z7702 u111 111),Z791⟩,⟨(R u65 Z1700 65),(R (R Z5211 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2496,Z5962,Z2496,Z2496⟩,⟨Z3493,Z6967,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3764,(R (R Z7171 u64 64) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4846 u78 78) u124 124),(R Z7845 u64 64),(R u117 Z1056 117)⟩,⟨Z1948,Z5398,Z1948,Z1948⟩,⟨(R u53 Z2759 53),Z6430,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z322,Z4060,(R (R Z7424 u16 16) u30 30),Z322⟩,⟨Z1182,Z4951,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z5525,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R Z6685 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4345 u27 27) u91 91),(R Z7558 u111 111),(R u4 Z554 4)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R Z5091 u27 27) u91 91),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u109 (R u77 Z2328 77) 109),Z5720,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨(R u120 Z3298 120),(R (R Z6847 u30 30) u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z859,(R Z4698 u124 124),(R Z7732 u64 64),Z859⟩,⟨(R Z1763 u106 106),Z5247,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6070,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,Z7005,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,Z7234,(R u68 Z163 68)⟩,⟨Z1104,(R (R Z4867 u78 78) u106 106),Z1104,Z1104⟩,⟨Z1972,(R (R Z5443 u27 27) u91 91),Z1972,Z1972⟩,⟨(R u53 Z2818 53),(R Z6494 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4150 u106 106),(R (R Z7443 u16 16) u64 64),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R Z4976 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z5556 u124 124),Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z6734,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u77 Z637 77),(R Z4384 u106 106),(R (R Z7631 u64 64) u111 111),(R u77 Z637 77)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5135 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u109 Z2377 109),(R Z5760 u106 106),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3357,(R Z6875 u111 111),Z3357,Z3357⟩⟩,⟨⟨Z908,(R Z4751 u78 78),(R (R Z7758 u30 30) u64 64),Z908⟩,⟨Z1813,(R Z5275 u106 106),Z1813,Z1813⟩,⟨Z2607,Z6138,Z2607,Z2607⟩,⟨Z3619,Z7044,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7117 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4794 u78 78),(R (R Z7795 u64 64) u111 111),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R (R Z5322 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,(R Z6305 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z213 65),Z3878,(R Z7269 u111 111),(R u65 Z213 65)⟩,⟨Z1128,(R Z4903 u78 78),Z1128,Z1128⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R (R Z5468 u27 27) u91 91) u106 106),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u57 Z2914 57),(R Z6561 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4250,(R (R Z7467 u16 16) u64 64),(R u65 Z428 65)⟩,⟨Z1328,(R Z5014 u106 106),Z1328,Z1328⟩,⟨(R Z2238 u111 111),(R Z5665 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3183 u30 30),(R Z6784 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R Z729 u13 13) u16 16),(R Z4554 u106 106),(R Z7687 u64 64),(R (R Z729 u13 13) u16 16)⟩,⟨(R Z1603 u96 96),Z5185,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2459,(R Z5815 u124 124),Z2459,Z2459⟩,⟨Z3428,(R Z6935 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,Z7139,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4816 u78 78) u106 106),Z7823,(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R Z5370 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),(R Z6361 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,(R Z4007 u78 78),(R Z7406 u16 16),Z277⟩,⟨Z1160,(R Z4927 u106 106),Z1160,Z1160⟩,⟨(R u120 Z2064 120),(R (R (R Z5496 u27 27) u91 91) u124 124),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2937 121),Z6634,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4322 u27 27) u91 91),(R (R Z7486 u16 16) u111 111),(R Z514 u27 27)⟩,⟨(R u32 Z1413 32),Z5049,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2266,(R Z5699 u124 124),Z2266,Z2266⟩,⟨(R Z3232 u64 64),Z6831,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4612 u124 124),Z7708,(R (R Z807 u78 78) u96 96)⟩,⟨Z1726,(R (R Z5216 u27 27) u91 91),Z1726,Z1726⟩,⟨Z2500,(R Z5990 u30 30),Z2500,Z2500⟩,⟨Z3503,(R Z6982 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,(R Z7191 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4850 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,(R Z5416 u124 124),Z1952,Z1952⟩,⟨(R u53 Z2763 53),(R Z6447 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z329,(R Z4084 u106 106),(R Z7430 u16 16),Z329⟩,⟨(R u32 Z1193 32),(R (R (R Z4956 u27 27) u91 91) u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2138,Z5531,Z2138,Z2138⟩,⟨(R u57 Z2956 57),(R Z6698 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4350 u27 27) u91 91),Z7583,(R u4 Z566 4)⟩,⟨(R u77 Z1479 77),(R (R Z5096 u27 27) u91 91),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2348,(R Z5735 u124 124),Z2348,Z2348⟩,⟨Z3319,Z6852,Z3319,Z3319⟩⟩,⟨⟨Z885,(R Z4725 u124 124),(R Z7737 u30 30),Z885⟩,⟨Z1787,(R Z5255 u124 124),Z1787,Z1787⟩,⟨Z2575,Z6094,Z2575,Z2575⟩,⟨Z3581,Z7018,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3840,Z7239,(R u68 Z167 68)⟩,⟨Z1110,(R (R Z4873 u78 78) u124 124),Z1110,Z1110⟩,⟨Z1976,(R (R Z5448 u27 27) u91 91),Z1976,Z1976⟩,⟨(R u53 Z2822 53),Z6513,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4167,(R (R Z7448 u16 16) u30 30),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z4993,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z5567,Z2196,Z2196⟩,⟨Z3060,Z6739,Z3060,Z3060⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z4409 u124 124),(R Z7643 u30 30),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u32 Z1556 32),Z5141,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2406,(R Z5778 u106 106),Z2406,Z2406⟩,⟨Z3376,(R (R Z6882 u64 64) u111 111),Z3376,Z3376⟩⟩,⟨⟨Z915,(R Z4759 u78 78),(R (R Z7763 u30 30) u111 111),Z915⟩,⟨Z1817,Z5283,Z1817,Z1817⟩,⟨Z2611,Z6162,Z2611,Z2611⟩,⟨Z3635,(R Z7073 u16 16),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7122,(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4801 u27 27) u78 78) u91 91),Z7806,(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),Z5328,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2693 120),(R (R Z6310 u16 16) u30 30),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z228,Z3882,(R Z7280 u111 111),Z228⟩,⟨Z1134,Z4907,Z1134,Z1134⟩,⟨Z2032,(R (R Z5474 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u57 Z2920 57),Z6570,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z444,(R Z4273 u106 106),(R (R Z7471 u16 16) u111 111),Z444⟩,⟨Z1333,(R Z5019 u106 106),Z1333,Z1333⟩,⟨Z2242,(R Z5671 u106 106),Z2242,Z2242⟩,⟨Z3198,(R (R Z6790 u16 16) u111 111),Z3198,Z3198⟩⟩,⟨⟨(R u77 Z734 77),(R (R Z4577 u106 106) u124 124),(R Z7692 u30 30),(R u77 Z734 77)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5194,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5851 u124 124),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3456,(R Z6940 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R Z7144 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R Z4823 u78 78) u124 124),(R Z7832 u64 64),Z1023⟩,⟨Z1928,(R (R Z5379 u106 106) u124 124),Z1928,Z1928⟩,⟨(R u117 Z2740 117),Z6374,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z301,(R Z4031 u78 78),(R (R Z7413 u16 16) u30 30),Z301⟩,⟨Z1167,(R Z4934 u124 124),Z1167,Z1167⟩,⟨(R u120 Z2072 120),(R (R Z5501 u27 27) u91 91),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2944 121),Z6654,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z532,(R (R Z4328 u27 27) u91 91),Z7503,Z532⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5064,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2275,(R Z5706 u124 124),Z2275,Z2275⟩,⟨Z3237,(R Z6836 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z814 1),Z4656,Z7719,(R u1 Z814 1)⟩,⟨Z1736,(R (R Z5221 u27 27) u91 91),Z1736,Z1736⟩,⟨(R Z2504 u111 111),Z6010,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3527,(R Z6989 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R Z7196 u16 16),(R u4 Z153 4)⟩,⟨Z1070,(R (R Z4856 u78 78) u124 124),Z1070,Z1070⟩,⟨Z1961,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1961,Z1961⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6458,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z334,Z4096,(R (R Z7434 u16 16) u30 30),Z334⟩,⟨(R u120 Z1215 120),(R (R Z4961 u27 27) u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2149,(R Z5539 u124 124),Z2149,Z2149⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6716 u16 16),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4362 u27 27) u91 91),(R Z7592 u30 30),(R u68 Z581 68)⟩,⟨(R Z1495 u125 125),(R (R Z5101 u27 27) u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2362,Z5745,Z2362,Z2362⟩,⟨Z3333,Z6859,Z3333,Z3333⟩⟩,⟨⟨Z892,(R Z4739 u78 78),(R Z7744 u30 30),Z892⟩,⟨Z1791,Z5259,Z1791,Z1791⟩,⟨Z2582,Z6102,Z2582,Z2582⟩,⟨Z3591,(R Z7028 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3859,(R Z7247 u64 64),(R u68 Z171 68)⟩,⟨Z1116,(R Z4884 u78 78),Z1116,Z1116⟩,⟨Z1986,(R (R Z5453 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u120 Z2899 120),(R Z6530 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4186,(R (R (R Z7452 u16 16) u30 30) u64 64),(R u68 Z379 68)⟩,⟨Z1302,(R Z4999 u124 124),Z1302,Z1302⟩,⟨Z2208,Z5572,Z2208,Z2208⟩,⟨(R Z3074 u64 64),(R Z6749 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z670,(R Z4476 u106 106),(R (R Z7649 u30 30) u111 111),Z670⟩,⟨(R u32 Z1563 32),(R Z5148 u106 106),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2410,(R (R Z5787 u106 106) u124 124),Z2410,Z2410⟩,⟨Z3385,Z6890,Z3385,Z3385⟩⟩,⟨⟨Z940,(R (R (R Z4769 u27 27) u78 78) u91 91),Z7771,Z940⟩,⟨(R u4 Z1827 4),(R Z5300 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,Z6186,Z2647,Z2647⟩,⟨Z3642,(R Z7078 u16 16),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38518 ok38518)
