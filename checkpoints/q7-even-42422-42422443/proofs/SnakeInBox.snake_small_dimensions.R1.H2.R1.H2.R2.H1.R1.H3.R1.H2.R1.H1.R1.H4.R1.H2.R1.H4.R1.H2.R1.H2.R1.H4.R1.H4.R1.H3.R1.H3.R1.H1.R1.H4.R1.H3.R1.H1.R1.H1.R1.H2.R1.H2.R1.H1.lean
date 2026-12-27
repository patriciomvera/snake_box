import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28970 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178841) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 14362001452) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 1022420481854636088) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 7969930296323065118788) (lf 892971) (lf 892971))) (node (node (lf 1384601) (lf 113258757996572) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 9298239976024551850036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 7674566187574735667212) (lf 62128917192777) (lf 62128917192777)) (lf 13577312605488510992464)) (node (node (lf 7674638256168252850316) (lf 1026932874152804428) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577405079) (lf 139652339056726) (lf 16577405079) (lf 16577405079)) (node (lf 135804250415255) (lf 6789140490831622602772) (lf 135804250415255) (lf 135804250415255)) (lf 208915598835820)) (node (node (lf 18143888236557) (lf 1135006070465789980) (lf 18143888236557) (lf 18143888236557)) (node (lf 12349472928) (lf 1022405086409916438) (lf 12349472928) (lf 12349472928)) (node (lf 123709890896033) (lf 14899478560) (lf 123709890896033) (lf 123709890896033)) (lf 3391773))) (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 7896017207143898185774) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 15235252284) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859787) (lf 14765719640) (lf 1859787) (lf 1859787))) (node (node (lf 11476885643) (lf 113258623778860) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 8855401027962940342330) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 14765096972) (lf 132506252353681) (lf 132506252353681)) (lf 958547)) (node (node (lf 83417800140907063963435012) (lf 14362386518) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 138553901154406) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348761) (lf 6789122477532624715798) (lf 53332287348761) (lf 53332287348761)) (lf 210015244697662)) (node (node (lf 14966595735) (lf 1035941170838618140) (lf 14966595735) (lf 14966595735)) (node (lf 125907840311491) (lf 1130506870898262042) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 114360215797796) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522861))) (node (node (node (lf 565253) (lf 3375473) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1044959922616074328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315497005)) (node (node (lf 1171471) (lf 1080959577006932014) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 9298086866831360507980) (lf 12148170915) (lf 12148170915)) (node (lf 14564352149) (lf 999895883829346318) (lf 14564352149) (lf 14564352149)) (lf 2023603)) (node (node (lf 14429642899) (lf 1144039658738401380) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450858) (lf 1022420478901846028) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 190221015138330) (lf 87971265249306) (lf 190221015138330) (lf 190221015138330)) (lf 3383707)) (node (node (lf 1297089471455625232) (lf 1135039055815114780) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023060679) (lf 1022431475360464928) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 101166881374256) (lf 135805324288167) (lf 135805324288167)) (lf 3359035))) (node (node (node (lf 139269) (lf 3359103) (lf 139269) (lf 139269)) (node (lf 59927477755949) (lf 9297996781644673400884) (lf 59927477755949) (lf 59927477755949)) (node (lf 131406606491847) (lf 6493920523659648335884) (lf 131406606491847) (lf 131406606491847)) (lf 8523735087)) (node (node (lf 2214731789) (lf 12080021511) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 125358150811726) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098997070428668052) (lf 5903633724897170210836) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16443547829)) (node (node (lf 12416393367) (lf 102258474057756) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 15234875406) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621446862) (lf 91270202834976) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3326223)) (node (node (lf 8338730055520019054755) (lf 1135006070465789996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 1044959919126413348) (lf 5973286981) (lf 5973286981)) (node (lf 13282128667113555558440) (lf 14899675192) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260743)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 15033172012) (lf 15503532199) (lf 15503532199)) (node (lf 13893214411) (lf 1022435875017654328) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 118760409858116) (lf 811051) (lf 811051))) (node (node (lf 1138699) (lf 126452763508764) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 9372080995515052818484) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573325) (lf 7231862344203410636812) (lf 123709085573325) (lf 123709085573325)) (lf 132507191877809)) (node (node (lf 1812127763) (lf 1144026464464650316) (lf 1812127763) (lf 1812127763)) (node (lf 135252279705766) (lf 126458870415456) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804653068487) (lf 96766955749396) (lf 135804653068487) (lf 135804653068487)) (lf 1711436585663037500)) (node (node (lf 33537051025421) (lf 1008908577555300380) (lf 33537051025421) (lf 33537051025421)) (node (lf 13356277955) (lf 1022413882503069718) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714698912) (lf 6789194542823244169252) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244321))) (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 7896044228741662457902) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 1022431477910601798) (lf 130306155323589) (lf 130306155323589)) (node (lf 1663147) (lf 15571075176) (lf 1663147) (lf 1663147))) (node (node (lf 24740957888523) (lf 360453) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702673) (lf 9298167921729048674362) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609906966672) (lf 81373390077966) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974899)) (node (node (lf 12147925139) (lf 15033475168) (lf 12147925139) (lf 12147925139)) (node (lf 34638710399019) (lf 139654083887216) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272279) (lf 96767089967126) (lf 15101272279) (lf 15101272279)) (lf 1148555360443678942)) (node (node (lf 14966546575) (lf 1035945568885194780) (lf 14966546575) (lf 14966546575)) (node (lf 15369576645) (lf 124809469181978) (lf 15369576645) (lf 15369576645)) (node (lf 9003074085041039229092) (lf 6789194543922755797030) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178801))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 3959775243) (lf 9298185929530488422446) (lf 3959775243) (lf 3959775243)) (node (lf 43435743043599) (lf 2056412) (lf 43435743043599) (lf 43435743043599)) (lf 16980484325)) (node (node (lf 11745239183) (lf 1144009971790233646) (lf 11745239183) (lf 11745239183)) (node (lf 1466515) (lf 9298122895628379537484) (lf 1466515) (lf 1466515)) (node (lf 16443482329) (lf 101164599672846) (lf 16443482329) (lf 16443482329)) (lf 1859795)) (node (node (lf 1677910037) (lf 15435874311) (lf 1677910037) (lf 1677910037)) (node (lf 1126002723126591642) (lf 1022435872064864268) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353229) (lf 990895282449776666) (lf 16980353229) (lf 16980353229)) (lf 3260681)) (node (node (lf 1319057) (lf 1144052852273938460) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 1044959918857977888) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 108863462883376) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522875))) (node (node (node (lf 79791760605869320014184452) (lf 3473791) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 113261777895476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781587041621250719886) (lf 990873291277369356) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16175194319)) (node (node (lf 5436088337) (lf 918836587491065914) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 9298239990318203011150) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 6493947549655459119124) (lf 48934106488855) (lf 48934106488855)) (lf 8523800663)) (node (node (lf 14563877013) (lf 131948911886364) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198964) (lf 1022405086275698708) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520556769312) (lf 103364830920736) (lf 193520556769312) (lf 193520556769312)) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 1008908577555300396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 1130506871703568422) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 108864268189756) (lf 132506789404873) (lf 132506789404873)) (lf 3457357)))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 1144039658134208556) (lf 15503581351) (lf 15503581351)) (node (lf 13893197963) (lf 1022424880169648188) (lf 13893197963) (lf 13893197963)) (node (lf 1941731) (lf 118760544075846) (lf 1941731) (lf 1941731))) (node (node (lf 2885804043) (lf 1105948) (lf 2885804043) (lf 2885804043)) (node (lf 1071953480082866342) (lf 112162668904506) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 132505178595529) (lf 101164465455116) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919587536)) (node (node (lf 14161191059) (lf 13825531982) (lf 14161191059) (lf 14161191059)) (node (lf 135251876954262) (lf 139653010145376) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076798002144061571270) (lf 103364025614356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703804)) (node (node (lf 33537050976269) (lf 927853678659469340) (lf 33537050976269) (lf 33537050976269)) (node (lf 8338874188302428700867) (lf 1022435872735952918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 101166076067876) (lf 827491) (lf 827491)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 7600977388355065577518) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 15235334214) (lf 130306155323533) (lf 130306155323533)) (lf 8389533805)) (node (node (lf 81000833945388945089052676) (lf 810743599364210734) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 126456320278586) (lf 16174686353) (lf 16174686353)) (node (lf 712787) (lf 7674566188674247294990) (lf 712787) (lf 712787)) (lf 13651122103079349665842)) (node (node (lf 10256777027746147745798) (lf 1035953267681312868) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11584834534455804051482) (lf 1022398488668962828) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622509721) (lf 114359276273686) (lf 123709622509721) (lf 123709622509721)) (lf 1148555360443678942)) (node (node (lf 122056529363086) (lf 1080987063388209180) (lf 122056529363086) (lf 122056529363086)) (node (lf 56630151012419) (lf 1022407286104293408) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892455) (lf 8560118003799113007142) (lf 1892455) (lf 1892455)) (lf 3424565))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 131953073193006) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945547) (lf 15571116136) (lf 122609573945547) (lf 122609573945547)) (lf 7584211047)) (node (node (lf 13892706443) (lf 927840488210939956) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286629) (lf 131955086458956) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443449493) (lf 9529966606) (lf 16443449493) (lf 16443449493)) (lf 2007157)) (node (node (lf 2214797333) (lf 16912449541) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 16845471756) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321431) (lf 122060555894810) (lf 15101321431) (lf 15101321431)) (lf 3195149)) (node (node (lf 1335331) (lf 1135002771930857516) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093574) (lf 1022408385884373028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 14899609648) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935))) (node (node (node (lf 1646727) (lf 138547391594503) (lf 1646727) (lf 1646727)) (node (lf 26941189349415) (lf 117659824472116) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 6493947545257412608012) (lf 1712209) (lf 1712209)) (lf 16040911023)) (node (node (lf 11879456911) (lf 1080966174076698682) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110882003) (lf 8559982885914686996500) (lf 122610110882003) (lf 122610110882003)) (lf 2089207)) (node (node (lf 7969822190145161576596) (lf 810743593928343580) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685090993) (lf 1022425976996937748) (lf 12685090993) (lf 12685090993)) (node (lf 123710025212121) (lf 107762877497376) (lf 123710025212121) (lf 123710025212121)) (lf 3211543)) (node (node (lf 810740302977712260) (lf 1144016568389681196) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012103) (lf 15235072038) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461640) (lf 14899707964) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440975)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 1144046255204073516) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1022435875286089788) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 8560262142076933308496) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 95666571690028) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 8855364999165921312826) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178579145) (lf 107761535320076) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367650955440)) (node (node (lf 12013756563) (lf 1035945571099918422) (lf 12013756563) (lf 12013756563)) (node (lf 171527639466008) (lf 138553766936676) (lf 171527639466008) (lf 171527639466008)) (node (lf 9076798002144061472918) (lf 118757188632596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089087)) (node (node (lf 10805797015) (lf 1135019264605519900) (lf 10805797015) (lf 10805797015)) (node (lf 97926681079912863791333380) (lf 16845553686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 7674728330355460833316) (lf 1859779) (lf 1859779)) (lf 3375405))) (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 12416589993) (lf 113261375242286) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 13959454800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315693645)) (node (node (lf 79174300680324) (lf 963865986695086126) (lf 79174300680324) (lf 79174300680324)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 999890386271125518) (lf 14430134467) (lf 14430134467)) (lf 2007219)) (node (node (lf 1253527) (lf 15301910628) (lf 1253527) (lf 1253527)) (node (lf 103916399648939) (lf 1022407284762116108) (lf 103916399648939) (lf 103916399648939)) (node (lf 23220338762) (lf 127553416003606) (lf 23220338762) (lf 23220338762)) (lf 3416479)) (node (node (lf 53328528777241) (lf 1144039658134208540) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821732469624815622) (lf 1022420480244023328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108202919607636519910162470) (lf 114360350015526) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3227961))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 7896044232040197341236) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858267791) (lf 7674485122781442850828) (lf 114912858267791) (lf 114912858267791)) (lf 8523735143)) (node (node (lf 1140973581) (lf 1035926879268028468) (lf 1140973581) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 8855401038958056620110) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443285653) (lf 114358739402766) (lf 16443285653) (lf 16443285653)) (lf 16980549861)) (node (node (lf 5972959257) (lf 17046683655) (lf 5972959257) (lf 5972959257)) (node (lf 33538661785629) (lf 1022413881966198798) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579599) (lf 7231862355198526914592) (lf 140202699579599) (lf 140202699579599)) (lf 3211535)) (node (node (lf 12013838499) (lf 963869282075574316) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 1022424878559035428) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 114361557975096) (lf 62129454243913) (lf 62129454243913)) (lf 3260741))) (node (node (node (lf 1646725) (lf 98964972404764) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 9298167918430513791028) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 8559982881516640485388) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762097385646)) (node (node (lf 14026940557) (lf 12483354682) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 131955757547606) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 7674566191972782178324) (lf 135804653084887) (lf 135804653084887)) (lf 2072827)) (node (node (lf 12550627475) (lf 1026919677798285340) (lf 12550627475) (lf 12550627475)) (node (lf 103366442483872) (lf 1044959918052671508) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025179297) (lf 114359947362336) (lf 123710025179297) (lf 123710025179297)) (lf 3326231)) (node (node (lf 1026919682362613892) (lf 1135020364117164076) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564335817) (lf 124809335144496) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110232232) (lf 1802302) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 1135024762163740716) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 630859) (lf 1130506872911527992) (lf 630859) (lf 630859)) (node (lf 909387) (lf 8560226106682844512324) (lf 909387) (lf 909387))) (node (node (lf 1646745) (lf 117656670355484) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 9372026952319524274228) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 990879888347234316) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 13690830853) (lf 1204243) (lf 1204243)) (node (lf 12013854871) (lf 9372081014206750490710) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631495) (lf 8560027921910960783380) (lf 122609976631495) (lf 122609976631495)) (lf 1711436585663037500)) (node (node (lf 33537319477275) (lf 1144013269854748700) (lf 33537319477275) (lf 33537319477275)) (node (lf 103366442483872) (lf 1022407285433204758) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709622460577) (lf 127554087092256) (lf 123709622460577) (lf 123709622460577)) (lf 3522845))) (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 98967723868206) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 16845865020) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 14899937368) (lf 1859755) (lf 1859755))) (node (node (lf 13624369291) (lf 117656670355500) (lf 13624369291) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 117660227125306) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609906966728) (lf 14899314700) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 958515)) (node (node (lf 10182728842672787832836) (lf 14362001415) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416622745) (lf 139653412798566) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438467608) (lf 7969714098252183502870) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 210015244632126)) (node (node (lf 14966595727) (lf 1080977167783411740) (lf 14966595727) (lf 14966595727)) (node (lf 15369543875) (lf 1022425977399590938) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076771388835266596) (lf 14765293604) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359023))) (node (node (node (lf 1155205) (lf 3408241) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 9371909855430677545006) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 15235481688) (lf 1695823) (lf 1695823)) (lf 16175177957)) (node (node (lf 9961448974183116652550) (lf 11677319173) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 9371873843126332932172) (lf 12148170899) (lf 12148170899)) (node (lf 14832787653) (lf 8560081961807954444302) (lf 14832787653) (lf 14832787653)) (lf 2056419)) (node (node (lf 14429642899) (lf 1080990363466727526) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 1130506869958737932) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101305037) (lf 90170288537626) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 10625756950164750401552) (lf 1144046255204073500) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118211393151171) (lf 1022435873407041568) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 103365904662576) (lf 128108608413863) (lf 128108608413863)) (lf 3391803))) (node (node (node (lf 204817) (lf 3383707) (lf 204817) (lf 204817)) (node (lf 33538124849165) (lf 9371783757939645825076) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439662223) (lf 666609714825691148) (lf 122609439662223) (lf 122609439662223)) (lf 7449731119)) (node (node (lf 3288473613) (lf 12080701492) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 9298185947122674466894) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098999269451923604) (lf 6789077440436839301140) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2007221)) (node (node (lf 14563877015) (lf 113254932512796) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 16845488142) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 96767761055776) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 1351717) (lf 1144013269854748716) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 15235055652) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 127555697705016) (lf 132506789404901) (lf 132506789404901)) (lf 3342663)))) (node (node (node (node (lf 286727) (lf 3391835) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 1135030259721961516) (lf 11745419427) (lf 11745419427)) (node (lf 13758980291) (lf 1044959920468590648) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 14899773508) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 229381) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 7600977394952135344186) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595533) (lf 999889286625263628) (lf 132505178595533) (lf 132505178595533)) (lf 132507057856721)) (node (node (lf 10134659219) (lf 963883579015348302) (lf 10134659219) (lf 10134659219)) (node (lf 135252279705750) (lf 131956428636256) (lf 135252279705750) (lf 135252279705750)) (node (lf 122609976533143) (lf 8560117993903508357140) (lf 122609976533143) (lf 122609976533143)) (lf 139104664395965)) (node (node (lf 18143888187405) (lf 1080966172666970140) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1022418280549646358) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976446263456) (lf 8560081973902582349860) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277089))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 8855274920576303972398) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 1022435875957178438) (lf 114912724033677) (lf 114912724033677)) (lf 9224444023323630321834)) (node (node (lf 24740957921293) (lf 1089580) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 8855464078357723643962) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906933904) (lf 7305586271203111387150) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 811091)) (node (node (lf 12147957909) (lf 15033491552) (lf 12147957909) (lf 12147957909)) (node (lf 34638710399003) (lf 9372081028500401651824) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 101165136543766) (lf 14564384969) (lf 14564384969)) (lf 140204511772910)) (node (node (lf 14966513807) (lf 1080981565829988380) (lf 14966513807) (lf 14966513807)) (node (lf 15369609413) (lf 1044959918455324698) (lf 15369609413) (lf 15369609413)) (node (lf 8707908163813707907236) (lf 999895885439959078) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211569))) (node (node (node (lf 122887) (lf 3252619) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 8855473078959908634670) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551622) (lf 1818723) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 15906676941)) (node (node (lf 13892722831) (lf 837768490630152197) (lf 13892722831) (lf 13892722831)) (node (lf 12550824099) (lf 123158993305676) (lf 12550824099) (lf 12550824099)) (node (lf 14832836757) (lf 8560136005003482988558) (lf 14832836757) (lf 14832836757)) (lf 1859763)) (node (node (lf 2214797335) (lf 16107217008) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 124809469067276) (lf 1548349) (lf 1548349)) (node (lf 138553499295948) (lf 103364428267546) (lf 138553499295948) (lf 138553499295948)) (lf 3293449)) (node (node (lf 1843361) (lf 963865983540641836) (lf 1843361) (lf 1843361)) (node (lf 7896134315035445444742) (lf 10738229280) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 114361021104176) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162431))) (node (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 9298086853637220974644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297806) (lf 8559955859918876213260) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194287)) (node (node (lf 5436219409) (lf 927843786745823290) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 138552290541646) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788998) (lf 693635710636474388) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 7986798679)) (node (node (lf 12416458905) (lf 360476) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705583) (lf 1022407285298987028) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556703776) (lf 10737926176) (lf 193520556703776) (lf 193520556703776)) (lf 3293461)) (node (node (lf 88255274414891845003001860) (lf 1080966172666970156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1022425978204897318) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 114361826410556) (lf 132506789404841) (lf 132506789404841)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3539291) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 15435874348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 927853687049044106) (lf 1130511271226540092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056429) (lf 14765572166) (lf 2056429) (lf 2056429))) (node (node (lf 9597722763) (lf 138547391594524) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 9298077849736501100602) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353743) (lf 990895281510252556) (lf 132506252353743) (lf 132506252353743)) (lf 1085498367919587504)) (node (node (lf 10403111059) (lf 1135020364721520718) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 107762072190996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054572732)) (node (node (lf 10478020867438799962124) (lf 1008918473160097820) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 124809469149206) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 846766894060372004) (lf 843875) (lf 843875)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 112161863598126) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 1022435876628267088) (lf 121509793800333) (lf 121509793800333)) (lf 7584194637)) (node (node (lf 81000834017446539126980612) (lf 810743599498428462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961229026295952) (lf 131953878499386) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761491) (lf 87970459942926) (lf 1761491) (lf 1761491)) (lf 2023669)) (node (node (lf 1252047977019793414) (lf 1080989263820882020) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 11584834534455803985946) (lf 1022399588180606988) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101272265) (lf 118757322850326) (lf 15101272265) (lf 15101272265)) (lf 3195139)) (node (node (lf 122056529330318) (lf 15033171996) (lf 122056529330318) (lf 122056529330318)) (node (lf 56630687948871) (lf 1022408385615937568) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 103365233573926) (lf 57731273252903) (lf 57731273252903)) (lf 3473717))) (node (node (node (lf 1171591) (lf 3375485) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 138550143057966) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 16846225512) (lf 114912858300559) (lf 114912858300559)) (lf 8523751535)) (node (node (lf 13892968591) (lf 963869285229969460) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286613) (lf 138552156323916) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482309) (lf 107761669537806) (lf 16443482309) (lf 16443482309)) (lf 8389566565)) (node (node (lf 3825410069) (lf 16912523388) (lf 3825410069) (lf 3825410069)) (node (lf 33539064438813) (lf 1022398488803180558) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862863) (lf 14765211674) (lf 140202833862863) (lf 140202833862863)) (lf 3244301)) (node (node (lf 2617548835) (lf 1144009971319816236) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 1022413883442593828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 127555160834096) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 1187973) (lf 8925839388) (lf 1187973) (lf 1187973)) (node (lf 26941189349391) (lf 9298122882434240004148) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 693631312589963276) (lf 53331750412365) (lf 53331750412365)) (lf 17114718415)) (node (node (lf 14026940559) (lf 1080966172666970119) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 125358687682646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 84672327663636) (lf 119311441748167) (lf 119311441748167)) (lf 16577781975)) (node (node (lf 1269787) (lf 927837185984806940) (lf 1269787) (lf 1269787)) (node (lf 12685090977) (lf 1022431474555158548) (lf 12685090977) (lf 12685090977)) (node (lf 123710025212113) (lf 108862389141536) (lf 123710025212113) (lf 123710025212113)) (lf 3227927)) (node (node (lf 1026913085091496068) (lf 13690830892) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399365) (lf 1022418282294476848) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110461608) (lf 127555966140476) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 16912449580) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386436) (lf 1130522266342981692) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056431) (lf 14765654096) (lf 2056431) (lf 2056431))) (node (node (lf 10403045515) (lf 98964972404780) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 113262180548666) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 108861046964236) (lf 132506252353741) (lf 132506252353741)) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 1080981567239487574) (lf 14161240211) (lf 14161240211)) (node (lf 1515701) (lf 139653278580836) (lf 1515701) (lf 1515701)) (node (lf 9076798001593970114710) (lf 14765162516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826975227967)) (node (node (lf 10805797007) (lf 1144026463994478620) (lf 10805797007) (lf 10805797007)) (node (lf 11953940559313576148996) (lf 1022405086678351898) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 7969876235535350530084) (lf 1859747) (lf 1859747)) (lf 3440941))) (node (node (node (lf 106501) (lf 3506539) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 9298086850338686091310) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 15235416144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315693613)) (node (node (lf 918813498284261508) (lf 963865986829303854) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187603) (lf 9372080998813587701818) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 8560036925811680657422) (lf 14430134419) (lf 14430134419)) (lf 2056439)) (node (node (lf 14429659287) (lf 15301640199) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 1022408384273760268) (lf 103916399648923) (lf 103916399648923)) (node (lf 23220338714) (lf 720660606935629850) (lf 23220338714) (lf 23220338714)) (lf 3449251)) (node (node (lf 53328528777233) (lf 15435874332) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821735768226848774) (lf 1130506871300915232) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 14899527718) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277113))) (node (node (node (lf 204807) (lf 3473789) (lf 204807) (lf 204807)) (node (lf 26941055082509) (lf 8264979113515059462196) (lf 26941055082509) (lf 26941055082509)) (node (lf 131406606508239) (lf 78074720927756) (lf 131406606508239) (lf 131406606508239)) (lf 7449927759)) (node (node (lf 2214731791) (lf 1080962875541815348) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 117661569302606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854691524) (lf 14765113358) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2072821)) (node (node (lf 5973155865) (lf 1144052852743716988) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810925) (lf 1022420479036063758) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967038159) (lf 990882088712699936) (lf 14967038159) (lf 14967038159)) (lf 3244303)) (node (node (lf 11476983971) (lf 1008905279020367916) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 1022425978070679588) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243881) (lf 118759604551736) (lf 62129454243881) (lf 62129454243881)) (lf 3342661))) (node (node (node (lf 1253521) (lf 98965106622492) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 125356405981236) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 84671790792716) (lf 62128917192783) (lf 62128917192783)) (lf 1974385)) (node (node (lf 11879587985) (lf 1135009369605242938) (lf 11879587985) (lf 11879587985)) (node (lf 12416606375) (lf 9298239994716249522262) (lf 12416606375) (lf 12416606375)) (node (lf 122610110881943) (lf 7969714097152671875092) (lf 122610110881943) (lf 122610110881943)) (lf 2089211)) (node (node (lf 12550627467) (lf 1035926877187244060) (lf 12550627467) (lf 12550627467)) (node (lf 12617973936) (lf 15234924564) (lf 12617973936) (lf 12617973936)) (node (lf 123710025113761) (lf 118757993938976) (lf 123710025113761) (lf 123710025113761)) (lf 3244315)) (node (node (lf 1368103) (lf 1144027563506122796) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 1044959919931719728) (lf 15638077641) (lf 15638077641)) (node (lf 1080992018976014504) (lf 1818686) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 548869) (lf 548869)) (node (lf 11342766243) (lf 1144031961552699436) (lf 11342766243) (lf 11342766243)) (node (lf 647243) (lf 1022425979412856888) (lf 647243) (lf 647243)) (node (lf 909355) (lf 114362363281476) (lf 909355) (lf 909355))) (node (node (lf 1646761) (lf 123151744991239) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 138550545711156) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 87970325725196) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 111225344864161882050265136)) (node (node (lf 1543675923) (lf 13691297868) (lf 1543675923) (lf 1543675923)) (node (lf 16577257623) (lf 8855464099248444571744) (lf 16577257623) (lf 16577257623)) (node (lf 122609976631447) (lf 90169885884436) (lf 122609976631447) (lf 122609976631447)) (lf 208915598835772)) (node (node (lf 15944730714125) (lf 918836583665713180) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1022408384944848918) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 8560036937906308562980) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178785))) (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 9371756733043346669614) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 15235317828) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 1818844) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 125353251864620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 9298122885732774887482) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8265082710607389065360) (lf 127552744914956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 974947)) (node (node (lf 10182836929063844724740) (lf 14362402902) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 9372081023002843512934) (lf 1531963) (lf 1531963)) (node (lf 1549287205854838808) (lf 87970996813846) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 1720444884563640382)) (node (node (lf 10403111055) (lf 13825064988) (lf 10403111055) (lf 10403111055)) (node (lf 13758963909) (lf 1022431474957811738) (lf 13758963909) (lf 13758963909)) (node (lf 128108474179749) (lf 14899511332) (lf 128108474179749) (lf 128108474179749)) (lf 3440943))) (node (node (node (lf 1220741) (lf 3457393) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 123156980039726) (lf 3959791659) (lf 3959791659)) (node (lf 44535523139599) (lf 16846094424) (lf 44535523139599) (lf 44535523139599)) (lf 16980517101)) (node (node (lf 9961593089371192508422) (lf 11678031918) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1532083) (lf 8855401037858544992332) (lf 1532083) (lf 1532083)) (node (lf 14832787605) (lf 96766553096206) (lf 14832787605) (lf 14832787605)) (lf 2056403)) (node (node (lf 1761431) (lf 15435874309) (lf 1761431) (lf 1761431)) (node (lf 1126003273486385306) (lf 1022425976460066828) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980386013) (lf 96767358402586) (lf 16980386013) (lf 16980386013)) (lf 3211529)) (node (node (lf 1319065) (lf 16912449564) (lf 1319065) (lf 1319065)) (node (lf 127007486173379) (lf 124809335013408) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 11811668016) (lf 131407143297191) (lf 131407143297191)) (lf 3473723))) (node (node (node (lf 335889) (lf 3408255) (lf 335889) (lf 335889)) (node (lf 90671650296583557193433100) (lf 112162266251316) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781650092566125297862) (lf 7231790286609372577804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194343)) (node (node (lf 5435957261) (lf 1135006071070359604) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 126457662455886) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854576788) (lf 7969669061156398088212) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2023543)) (node (node (lf 10805780629) (lf 123151745122332) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021045) (lf 1022399588717477908) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 101165807632416) (lf 53332287299617) (lf 53332287299617)) (lf 3195157)) (node (node (lf 29140078370853) (lf 927843783054671916) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973352521) (lf 16845668388) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659657) (lf 12616974396) (lf 128108608659657) (lf 128108608659657)) (lf 3375437)))) (node (node (node (node (lf 548871) (lf 3440987) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 1080989262411497516) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 15235219512) (lf 13758980235) (lf 13758980235)) (node (lf 13355938164704931299370) (lf 127556503011396) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1812045835) (lf 1089564) (lf 1812045835) (lf 1812045835)) (node (lf 131403384938639) (lf 8265060181606887161914) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858316945) (lf 90169349013516) (lf 114912858316945) (lf 114912858316945)) (lf 132507057660081)) (node (node (lf 10403094675) (lf 13825064965) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675349635222) (lf 9298240000213807661152) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653068439) (lf 101165002326036) (lf 135804653068439) (lf 135804653068439)) (lf 139104127525053)) (node (node (lf 33537319477269) (lf 12482723868) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624729795) (lf 1022425977131155478) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 96768029491236) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 102266258800686) (lf 11879653543) (lf 11879653543)) (node (lf 130306960662733) (lf 124809469542470) (lf 130306960662733) (lf 130306960662733)) (lf 1941613)) (node (node (lf 42334217805837) (lf 139646903238700) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849681) (lf 125356808634426) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609772716176) (lf 82472901722126) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 811059)) (node (node (lf 810731505810817156) (lf 1144037459580928096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064422427) (lf 139654889193596) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384921) (lf 103364159832086) (lf 14564384921) (lf 14564384921)) (lf 140204511772894)) (node (node (lf 87971266216078) (lf 14362001436) (lf 87971266216078) (lf 87971266216078)) (node (lf 8412634141899923931268) (lf 15234973722) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 8560081975002093977638) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244337))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 126455514972206) (lf 12550791339) (lf 12550791339)) (node (lf 12322920481182758551566) (lf 1859806) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16980484301)) (node (node (lf 113811198713999) (lf 837768495663366196) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550824083) (lf 125358016593996) (lf 12550824083) (lf 12550824083)) (node (lf 16443449541) (lf 103363622961166) (lf 16443449541) (lf 16443449541)) (lf 1728691)) (node (node (lf 3825410071) (lf 16107233392) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 1044959917515800588) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162959) (lf 114359544709146) (lf 123710025162959) (lf 123710025162959)) (lf 3326217)) (node (node (lf 15100813465) (lf 1080959575597105196) (lf 15100813465) (lf 15100813465)) (node (lf 8486430125394151096454) (lf 15235022880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8781695141208057757862) (lf 118759067680816) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277119))) (node (node (node (lf 1253511) (lf 3539327) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 9371873829932193398836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125265038) (lf 81373255860236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718439)) (node (node (lf 9731956877) (lf 1026922978548154426) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 139651802185806) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713788950) (lf 7674539170375017906196) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17114783975)) (node (node (lf 14563942553) (lf 138546786959388) (lf 14563942553) (lf 14563942553)) (node (lf 174826577149998) (lf 1022418280415428628) (lf 174826577149998) (lf 174826577149998)) (node (lf 1585320401054597152) (lf 7674728328156437577760) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326229)) (node (node (lf 125906229436579) (lf 12482723884) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 1022431475763118118) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 118759872987196) (lf 132506789388489) (lf 132506789388489)) (lf 3359055)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 16107044908) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1022425979681292348) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 14899789894) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 139646903238684) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082866318) (lf 7896134307331279798330) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123709085573265) (lf 103363488743436) (lf 123709085573265) (lf 123709085573265)) (lf 8892402629997261095088)) (node (node (lf 12013723795) (lf 1144027563976278094) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423310975000) (lf 131956697071716) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076798002144061571222) (lf 108861583835156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1139548160517701820)) (node (node (lf 10478020865789331144716) (lf 1026932871938015260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 55530505183301) (lf 1044959918186889238) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 103365099356196) (lf 1876195) (lf 1876195)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 9298077843139431333934) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 124809469624400) (lf 130306960629901) (lf 130306960629901)) (lf 7584194605)) (node (node (lf 81000834017453136398098436) (lf 837765197128482862) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 9372026955618059157562) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8560027918612425900046) (lf 1728707) (lf 1728707)) (lf 2007267)) (node (node (lf 1252047976952643590) (lf 1080989263955099748) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11584825526706189451290) (lf 1022401787203895308) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101272217) (lf 14765178902) (lf 15101272217) (lf 15101272217)) (lf 3227907)) (node (node (lf 122056126677134) (lf 1135030259721961500) (lf 122056126677134) (lf 122056126677134)) (node (lf 98530627489893313900199942) (lf 1022413883174158368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 11140579366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178809))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 837765199679471754) (lf 139649654702126) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122609573945543) (lf 5903597691702104670220) (lf 122609573945543) (lf 122609573945543)) (lf 7584211023)) (node (node (lf 7600842263877932630150) (lf 1008905281503756340) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832672917) (lf 108861181181966) (lf 14832672917) (lf 14832672917)) (lf 8389566517)) (node (node (lf 5972893717) (lf 17046683653) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 1022401787338113038) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321423) (lf 14899429402) (lf 15101321423) (lf 15101321423)) (lf 3260685)) (node (node (lf 11208532131) (lf 837768490630152236) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1022418281489170468) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 103366441533496) (lf 62129454243941) (lf 62129454243941)) (lf 3195205))) (node (node (node (lf 1253509) (lf 95666437472284) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 9371909858729212428340) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 7674539165976971395084) (lf 62127843434573) (lf 62127843434573)) (lf 17114718383)) (node (node (lf 10805715085) (lf 12482723845) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 9298185951520720978006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 6789122476433113088020) (lf 119311441748119) (lf 119311441748119)) (lf 2023655)) (node (node (lf 3959660571) (lf 11677319196) (lf 3959660571) (lf 3959660571)) (node (lf 12685025441) (lf 1022435872601735188) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212065) (lf 7969930276531855818784) (lf 123710025212065) (lf 123710025212065)) (lf 3277079)) (node (node (lf 8412526037914533249156) (lf 1144026463994478636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 1022425978875985968) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 13959299134) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 17046683692) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 124809469460540) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958091) (lf 14899871824) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 102263507337260) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365801) (lf 9298086856935755857978) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178579089) (lf 114358605185036) (lf 132505178579089) (lf 132505178579089)) (lf 974965)) (node (node (lf 7748434236364146507923) (lf 1080981567373705302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515689) (lf 9372081021903331885156) (lf 1515689) (lf 1515689)) (node (lf 1777753) (lf 14899380244) (lf 1777753) (lf 1777753)) (lf 210015244697710)) (node (node (lf 14966595739) (lf 1008919572671741980) (lf 14966595739) (lf 14966595739)) (node (lf 11953940561512800755716) (lf 1022418280818081818) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 107763145932836) (lf 1876069) (lf 1876069)) (lf 3457325))) (node (node (node (lf 172037) (lf 3539307) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 9371873826633658515502) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 16846028880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389501005)) (node (node (lf 112159649513604) (lf 1008901983103090734) (lf 112159649513604) (lf 112159649513604)) (node (lf 1482931) (lf 7896134317226884448332) (lf 1482931) (lf 1482931)) (node (lf 14832836819) (lf 91268994875406) (lf 14832836819) (lf 14832836819)) (lf 2023651)) (node (node (lf 14429659287) (lf 1135032459349426276) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 1022413881831981068) (lf 103916399583387) (lf 103916399583387)) (node (lf 23220273178) (lf 7674566195271317061658) (lf 23220273178) (lf 23220273178)) (lf 3482023)) (node (node (lf 1297054836503805968) (lf 1135033558256893980) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 118211393167559) (lf 124805307678752) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777063) (lf 127554489745446) (lf 131407277777063) (lf 131407277777063)) (lf 3309881))) (node (node (node (lf 335879) (lf 3506557) (lf 335879) (lf 335879)) (node (lf 59926672416805) (lf 8855274923874838855732) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609573945487) (lf 5903624713299868942348) (lf 122609573945487) (lf 122609573945487)) (lf 7449927727)) (node (node (lf 3288473615) (lf 12080021509) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 9371909873022863589454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990910679371776148) (lf 14899331086) (lf 990910679371776148) (lf 990910679371776148)) (lf 16980549813)) (node (node (lf 10268893333) (lf 1144052852877934716) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810909) (lf 1022431474152505358) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114587351) (lf 999889287967440928) (lf 17114587351) (lf 17114587351)) (lf 3260687)) (node (node (lf 12013854883) (lf 1080962874132037676) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 1022431475628900388) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227529) (lf 14765457464) (lf 62129454227529) (lf 62129454227529)) (lf 3162439))) (node (node (node (lf 1384593) (lf 102263507337244) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 126455917625396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 6493974566855176880140) (lf 62127843434513) (lf 62127843434513)) (lf 62129722695761)) (node (node (lf 14027071633) (lf 1135009369739460666) (lf 14027071633) (lf 14027071633)) (node (lf 12416606359) (lf 9372026971011221946454) (lf 12416606359) (lf 12416606359)) (node (lf 135804250415303) (lf 990879888884105236) (lf 135804250415303) (lf 135804250415303)) (lf 2056379)) (node (node (lf 102264984453258) (lf 1080962874132037660) (lf 102264984453258) (lf 102264984453258)) (node (lf 12617973920) (lf 16845537300) (lf 12617973920) (lf 12617973920)) (node (lf 123709890961617) (lf 122060555943968) (lf 123709890961617) (lf 123709890961617)) (lf 3277083)) (node (node (lf 10846892702916925472774) (lf 1035945568885194796) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638143177) (lf 15235153968) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 15570108478) (lf 909421) (lf 909421)) (lf 3424599))))) (node (node (node (node (node (lf 90119) (lf 3342681) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 1080987063388209196) (lf 11745435815) (lf 11745435815)) (node (lf 614467) (lf 1022431476971077688) (lf 614467) (lf 614467)) (node (lf 811083) (lf 8560262135479863541828) (lf 811083) (lf 811083))) (node (node (lf 7379454317793767374980) (lf 125353251864604) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 139650057355316) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858317001) (lf 6936714439023520940044) (lf 114912858317001) (lf 114912858317001)) (lf 13577312605488510795824)) (node (node (lf 1812111379) (lf 13690830855) (lf 1812111379) (lf 1812111379)) (node (lf 101167016493206) (lf 125359358771296) (lf 101167016493206) (lf 101167016493206)) (node (lf 118211661586583) (lf 91269397528596) (lf 118211661586583) (lf 118211661586583)) (lf 208915598770236)) (node (node (lf 33537051025429) (lf 927843783054671900) (lf 33537051025429) (lf 33537051025429)) (node (lf 4765294659) (lf 1130494776001740822) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 91270471270436) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211553))) (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 7600896323561772761134) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 16845930564) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 15571058792) (lf 2056363) (lf 2056363))) (node (node (lf 1155085) (lf 131950321729580) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 123157785346106) (lf 11879702697) (lf 11879702697)) (node (lf 8855378520966094717072) (lf 8559955861018387841038) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 974931)) (node (node (lf 10182836931263069331460) (lf 1144031962022789206) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 34638710399027) (lf 138554572243056) (lf 34638710399027) (lf 34638710399027)) (node (lf 1549291054346862616) (lf 90170020102166) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 140204310388959)) (node (node (lf 14966546583) (lf 1135020364117164060) (lf 14966546583) (lf 14966546583)) (node (lf 125907840344261) (lf 1022435873004388378) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 127554355527716) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457327))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 125356003328046) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1859804) (lf 44535523106831) (lf 44535523106831)) (lf 16175177933)) (node (node (lf 81605370723237347941498886) (lf 1135002772535476270) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466531) (lf 117661435084876) (lf 1466531) (lf 1466531)) (node (lf 14832836805) (lf 8560117990604973473806) (lf 14832836805) (lf 14832836805)) (lf 2056371)) (node (node (lf 1253401) (lf 15436128358) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 1022431474018287628) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103322218701) (lf 101165404979226) (lf 139103322218701) (lf 139103322218701)) (lf 3227913)) (node (node (lf 15100813465) (lf 17046683676) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 124809469231136) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 107763951239216) (lf 135805189808295) (lf 135805189808295)) (lf 3506491))) (node (node (node (lf 598033) (lf 3441023) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 8855364995867386429492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8191291231262545068174) (lf 7674512144379207122956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114734831)) (node (node (lf 3288604689) (lf 1144013270325116980) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 131955220676686) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 82473304375316) (lf 1761367) (lf 1761367)) (lf 8523800679)) (node (node (lf 12416393365) (lf 126450682658844) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 1022401787740766228) (lf 16980091061) (lf 16980091061)) (node (lf 193520556769360) (lf 990895282852429856) (lf 193520556769360) (lf 193520556769360)) (lf 3227925)) (node (node (lf 55528894341157) (lf 963872580610506796) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 1022420480646676518) (lf 7047094345) (lf 7047094345)) (node (lf 128108608659625) (lf 107764756545596) (lf 128108608659625) (lf 128108608659625)) (lf 3440973)))) (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 15301640236) (lf 15503515811) (lf 15503515811)) (node (lf 13893198019) (lf 16845832248) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 114362497499206) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 229383) (lf 1812062219) (lf 1812062219)) (node (lf 792729753094504590) (lf 8855355991966666555450) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085573321) (lf 96766418878476) (lf 123709085573321) (lf 123709085573321)) (lf 132506789224625)) (node (node (lf 12013707411) (lf 13825515598) (lf 12013707411) (lf 12013707411)) (node (lf 135252279607446) (lf 138553498501216) (lf 135252279607446) (lf 135252279607446)) (node (lf 135804116066455) (lf 990895282047123476) (lf 135804116066455) (lf 135804116066455)) (lf 1139548161054703836)) (node (node (lf 33537319477261) (lf 1144016568389681180) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161600707) (lf 1022431474689376278) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 8560118002699601379364) (lf 1859683) (lf 1859683)) (lf 3326245))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 9297996778346138517550) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301325) (lf 1044959921408114758) (lf 121510062301325) (lf 121510062301325)) (lf 7584194661)) (node (node (lf 80999653353768227677749252) (lf 139647037456428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686377) (lf 9298185936127558189114) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 6493974567954688507918) (lf 1728595) (lf 1728595)) (lf 679987)) (node (node (lf 1252013892092182534) (lf 1035953267547095140) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11584834534455804051498) (lf 1022395190134030348) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709622509769) (lf 107762206408726) (lf 123709622509769) (lf 123709622509769)) (lf 140204511707358)) (node (node (lf 122056529363094) (lf 1135024762163740700) (lf 122056529363094) (lf 122056529363094)) (node (lf 1630279) (lf 16845586458) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 96768163708966) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 9298194936729743179822) (lf 11745452171) (lf 11745452171)) (node (lf 12322920480632667160590) (lf 2056414) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1957999)) (node (node (lf 11745222795) (lf 918833288956182580) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 126457528238156) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 1044913185855356942) (lf 14564237461) (lf 14564237461)) (lf 9224480056518695862450)) (node (node (lf 5972893719) (lf 1144046255673950320) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504349) (lf 15234859020) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 118757591285786) (lf 140202833862871) (lf 140202833862871)) (lf 3178765)) (node (node (lf 15100813457) (lf 11677319212) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 16845635616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 14765391920) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309887))) (node (node (node (lf 1384583) (lf 95666437472263) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 8486466143189543338036) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 82472767504396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040911055)) (node (node (lf 10805715087) (lf 1080966172666970117) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 9372081009808703979598) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 990876590349172756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114783959)) (node (node (lf 14564139161) (lf 139646432804892) (lf 14564139161) (lf 14564139161)) (node (lf 174830805049402) (lf 1022420479438716948) (lf 174830805049402) (lf 174830805049402)) (node (lf 1585320401054597152) (lf 7969876233336327274528) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162391)) (node (node (lf 125906229469349) (lf 1135009369000722476) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270279) (lf 1044959919260631078) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 14765490236) (lf 132506789388457) (lf 132506789388457)) (lf 3408207)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 1135039055815114796) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 1022431477239513148) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941675) (lf 127556637229126) (lf 1941675) (lf 1941675))) (node (node (lf 11476770955) (lf 95666437472300) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082833550) (lf 8265069188806141919290) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132505178595473) (lf 9395748876) (lf 132505178595473) (lf 132505178595473)) (lf 1085498367919390896)) (node (node (lf 14161207443) (lf 1144027564110495822) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423310975000) (lf 9298240002412830916708) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076770979996205891734) (lf 114359142055956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9335178535360133824700)) (node (node (lf 10478020867438799912972) (lf 13690830876) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11953832472922519257092) (lf 15234940950) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892579) (lf 11006361636) (lf 1892579) (lf 1892579)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 8855364992568851546158) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1044959922079203408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389501029)) (node (node (lf 112709673787531) (lf 918829990421299246) (lf 112709673787531) (lf 112709673787531)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 90169483231246) (lf 1728659) (lf 1728659)) (lf 2007251)) (node (node (lf 10268893331) (lf 15301640197) (lf 10268893331) (lf 10268893331)) (node (lf 11584834533905444192282) (lf 1022405085738827788) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1008925627905540248) (lf 14899396630) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260675)) (node (node (lf 1318945) (lf 15301640220) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1022418281220735008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 108862791794726) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211577))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 9372080992216517935150) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967751) (lf 6493893502061884063756) (lf 131405666967751) (lf 131405666967751)) (lf 7584210991)) (node (node (lf 1187857) (lf 1026919680013271092) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 9372081008709192351820) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443482261) (lf 7969930266636251168782) (lf 16443482261) (lf 16443482261)) (lf 7852564533)) (node (node (lf 3825475609) (lf 17046741118) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860061) (lf 1022407284896333838) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114603743) (lf 127553684439066) (lf 17114603743) (lf 17114603743)) (lf 3162383)) (node (node (lf 11476967587) (lf 927840484519739436) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 1022420480512458788) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 108863999754296) (lf 57731273498665) (lf 57731273498665)) (lf 3227973))) (node (node (node (lf 1384581) (lf 95666571690012) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 123157382692916) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 990876589812301836) (lf 53331750412361) (lf 53331750412361)) (lf 16040714415)) (node (node (lf 11879456909) (lf 12483338298) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 126458199326806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 720657308400746516) (lf 122610110881991) (lf 122610110881991)) (lf 2023639)) (node (node (lf 10404224881745549475850) (lf 927840484519739420) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12416589985) (lf 124809469132820) (lf 12416589985) (lf 12416589985)) (node (lf 123710025179345) (lf 990906277968871456) (lf 123710025179345) (lf 123710025179345)) (lf 3293463)) (node (node (lf 1026919682161262724) (lf 13825065004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012101) (lf 1022431476434206768) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 14496235582) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 1144052852273938476) (lf 3288670245) (lf 3288670245)) (node (lf 12249124496039062568972) (lf 1044959920737026108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 127557308317776) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 112159112134700) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688749) (lf 9371873833230728282170) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353737) (lf 122060555780108) (lf 132506252353737) (lf 132506252353737)) (lf 958563)) (node (node (lf 1220629) (lf 14362001413) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 131956831289446) (lf 1515673) (lf 1515673)) (node (lf 53332287348809) (lf 127553281785876) (lf 53332287348809) (lf 53332287348809)) (lf 1720444884563640382)) (node (node (lf 10805764239) (lf 1026933971449659420) (lf 10805764239) (lf 10805764239)) (node (lf 13758931139) (lf 1022420479841370138) (lf 13758931139) (lf 13758931139)) (node (lf 57731139018789) (lf 999913477492047908) (lf 57731139018789) (lf 57731139018789)) (lf 3506477))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 8855401021365870575662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854107422429315212) (lf 124809469689944) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389500973)) (node (node (lf 112159850864772) (lf 1026916381478387758) (lf 112159850864772) (lf 112159850864772)) (node (lf 12550840499) (lf 113263388508236) (lf 12550840499) (lf 12550840499)) (node (lf 14564352197) (lf 7674638246268285353998) (lf 14564352197) (lf 14564352197)) (lf 2023635)) (node (node (lf 1237139) (lf 1144039658604183652) (lf 1237139) (lf 1237139)) (node (lf 102816351084699) (lf 1022418279878557708) (lf 102816351084699) (lf 102816351084699)) (node (lf 190221015138330) (lf 990879889286758426) (lf 190221015138330) (lf 190221015138330)) (lf 3514795)) (node (node (lf 10625756950164750401552) (lf 16107044892) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127007486189767) (lf 1022425977802244128) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 8560118009296671146032) (lf 135805324288199) (lf 135805324288199)) (lf 3326265))) (node (node (node (lf 598023) (lf 3539325) (lf 598023) (lf 598023)) (node (lf 33538393350157) (lf 102266661453876) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 6051198665889813790732) (lf 131405666967695) (lf 131405666967695)) (lf 8523735119)) (node (node (lf 5435957263) (lf 12080685108) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593222676) (lf 123159127523406) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854691476) (lf 127552879132686) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2007269)) (node (node (lf 10805780631) (lf 98959536521244) (lf 10805780631) (lf 10805780631)) (node (lf 68723570745373) (lf 1044959917650018318) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114587343) (lf 90170691190816) (lf 17114587343) (lf 17114587343)) (lf 3293455)) (node (node (lf 12013887651) (lf 12080021548) (lf 12013887651) (lf 12013887651)) (node (lf 5436416069) (lf 1022435873675477028) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227497) (lf 1044957171689521208) (lf 62129454227497) (lf 62129454227497)) (lf 3211591))) (node (node (node (lf 1646737) (lf 112159112134684) (lf 1646737) (lf 1646737)) (node (lf 91277957880799342247591950) (lf 131953475846196) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192781) (lf 720652910354235404) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665)) (node (node (lf 14027202705) (lf 963882479369502796) (lf 14027202705) (lf 14027202705)) (node (lf 12416508055) (lf 138552827412566) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 87970862596116) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 18143888236565) (lf 12080021532) (lf 18143888236565) (lf 18143888236565)) (node (lf 12617908384) (lf 1022401787874983958) (lf 12617908384) (lf 12617908384)) (node (lf 123709890961569) (lf 14765260832) (lf 123709890961569) (lf 123709890961569)) (lf 3375389)) (node (node (lf 88859811084653856798556166) (lf 1080981565829988396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 16845766704) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 108864805060676) (lf 893003) (lf 893003)) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p28970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c30c860f1d8a16e42ea86859d9a29ea2dcc5930d0a16e2762c66714fe19d475a8a228b731bc42c985b70b721bac1d78a71028a157418587a58d9a146a140c9df04ba0a043d28a871d671b9c1048a7c8f4b0a04372866d14fa1bac538861b0aba1cb2140c25d045608c47658a7b0c76164432781fb05022a1c33986670cea19b45348a7f144629f4121829f1da216dc342c82b105a20bc3a087390e76210441b87a50d0a1834222827e8893081c511428184ba08ac1188ecb14f618ec2c8864f03f6081c1048a2314fa090c7628a5f06d60a043928eb310ca219c14f87390e7629fc41b882f0cd218342dd844914d13b1616283631db91f0e426882e84fb090c14f827c84bb07ec3e181d504ba288c106866b0cea3b145434ed39d8616da768c5d30baa3b2c53d4ec594fe29f437385930c9e1c74433873b105e16dc2ea8a7b0dbe3b123ffc363068109760fd825d150e3b443ff4e359c6a1832768c66d14fa164c3398a69080a199c53f864f1d7e3b4439c88370c1a18d44ef4ed18b2620b42ae8a710dd63b1e1d985ba8fff097454386f10c361cb2130c831108e1ffa12ec7c31b26077432781fb04ba29a43348a7f1da209843058ec71d6a3aca763c7c31b2607ec0ee825d14d219a43378ed104c217fc1a58a7d1d8e1ce442a836b14be0d8c7694ed194fe3ad43278ebf1dba297c1b58eb29b271b9c76842618696193c6c9826114bd364e3e18ed113be1f0c0ee859304863b7a12ec4050f8607740ea864f03f63b5453f866514fa164c37389df048609746c98edf14bd3ace3928eb304f93b7e327861f0c360d8c1a48a8502e618fc29e8edb8c1a203c42388389b270d2c130cedb12fd0976121864f1dba297c1b5872510ca21a439c873d106e1e9c306827d04c209746c94edd8c3e186c1a04edb848e0dac0ba8e719ce21c9276cc1751ce53b5e29c86a10e093b56221871904de1f0c33d820f0cf13b4e3838a849da3083c53e42738c02182c343827308993b1630c860f1d893b3636f85a89d9718643078eca9d8b16a471e85ae8f873b1453886f71d9a0c0c3e1867114fa19d454386e70b2619ac53f864f0c3618640fd84b30d9e1c74433873b105e16dc2ea86df14f53b163e1867114fa19d454386e70b2619dc534864f03f60ecc7624ecd8f8619d4543866b14fe19dc534867114fa07ec2598ecc9d9f151436d870e9d9b1b9c2c9864f0e3a218443387410e76205c41785bb075e145c28e852914ee11ec2b34ec78dce193c7634ecb8db216a2764c539083a202443187e49d8f219438e4ec58b763b0e417873b10ce1c723e1c8e304263b0c3368a870cca29fc37a85c5144607ec3e18a710c3e186c30c88e311be3b141b58a5f058a3ad41858349068205ec0bc8371006e12e428b86cf0992373a762c64f1d7e3ac43278ec49d7f090c4ef47c38cda2a1c374866f14d2199453f864f03f63afc15a82c514be091c1b582810e4a030443088650e821ce440b87c3066e05cc0d681b7039629dc23d856a9d7f19b454386e90cca29fc3278ebe9d8719b4543866514fe288c32781fb0606051453886e91d7f3afc392886510d21ce439e880b0f4e3b0c52f82471d8b3ad413e4ec38cde29a430f861b069205cc760c4b1080a150275fc61f0c360dac52f8349068205cc1a58363150a277c258863f0a763af63838ebb90123ae643188529d6f211c3d34eb5853e277a140c24706d60a043928eb38f4e211c4344eb18f4e1cf443487229d5f0c6403487bb0e9320fc3a44ead87120f322dec0570b7a0a2410942f9808e08ac0ea81f485df0bbc35c82f89d571d94754c8510f0d3a9e07081bc8223044408786ce9d4b0af41854ea3808a0af4164812c9c5f1bd47174ea189e213e43674e9f808a059c0434e9d83aa07ca74dc6e305e53a6633784090c553a5e02b822f010d3a56086812c9d1b089418a4509821a059c0964001843e0044000825903d23a3415145038a12140c3674e9387da11542554e9180b20fc40434e8f9b0619fc6bc40b9808602e2746c7ab0f1b21443c640078026001c0008069076a1d0c3eec84f0fb93a2e3e087c70e821cfc42988110a7614f435085ff0e113a2633a872a9d0f0cd4357853e9d0b1be432486d90e213a0e1fd80869d03393c39247e78f361f9c724860b083d39fe33b846e9cfb218c3e04e7b838a04e40d94e5f9cbe159a73cc863102d12a639c88648947128c03f84a89cef05140da4e758f861f1c39c873f10ca204438e86030a7939263208e489ce70dac33082470e4639c672783329c831b6c7204e3f8b221b5c31d8e3e9c830b1437e83631c821c42737c1450a2939b615f82f69cd703040d645a78b2a169a734c77310961d6a733c6f70d9d399632f84050e3a1a9c29c4e638e3a180c29c4e61858a1b3a72fce31102d397615f83409cb71be43894e598b2a395e1d585ae9cab1b5431f835b0e05394e37e82c5068139461a481730a81393e4328e4d90ae1f0a725c3310d521c82724c0ad04d5391e15b832e9c8b1be43884e43858a09341a04e418c2e0d0271fc1e70b4538f61fb85f89c77202440587410e72214c43287010bfa1c723fac757109e1fd271cc2c5068538de30688651c6b215c41b4e338df61cba718c86310c138be2cb867104221742716c6f10e6138ae20083b3089517ce1238245139d17c62f880850be5) (ReplayFast.packedGroup 6 0x1bf447188df02e605e47738ecb150e1cbc37e864f0ce6199c3368a6914fe29f4202847b0a7a202c39c87ef08960ecc77f8a709d9725fc0b98e2d150a3b2c788cf1113bd3c4e2a58e249d971bf4327865f0cc2194c3158a69144629fc2dc80d30d1a11aa716c3631ca50ce637e86170c3e09344ef8a23067205cc19e897f1c5a2a1c3308f111d962a12788c63f06be1c1c30d88530d4e1d04404853a9d971bf47654f0d8dca1bdc53884b10e3a0e8429d43399e1a29c471c833904ba05141b981ae9e1b3c3c7868a869e1f187c7804f0d8dd23c3471cc6fd1c713c361268a230cc2277c785c34b06c62a1430dc63f0c353c2625a84b7006d3c1e4ef8f058c7e1c1a781c145035d3c0637e8e2c9dff1bbc3964efd8dfa1cc277dc6f7028a0c4228cc1450a27146435f85128823104420780369df31b9c32c871e9def164c2dd4ef58b2e19bc1e486f30ba13bce1088a7c9de308c411585a89ddf09fc53f87ff150a38de3228e369dc3165c2cd82129c6f1bf41b18eca8fff18fc3ff874110a61c0434e869f1b2738dc38e41cd839a0c7c1be481f9b2618323ffc809106a1fae29c86ab0c191e7e3a088350c191116306885310c620d2102c7eb103e1e7a0eec1dd13be1ffc202865f04fe29fc37e82051dc23afc54286450c56165c3658a7d068e1b9c0b984449dc31ffc37e86171d7e2a14765c6db0e21364e41d853910231cfc40847ff8ffe277a433c8530e011ffe75f886683bb197c31487ff03ba364c38e886110ca1d0439c885310163b2c54284050dfa1cf429e870502e60d2c1a347ff8ffe299420286291dc214f431482c502e63bb637e83489dd718f472b4ee18dfa20243a08853058a0d041a5836313be2a1432087068fff18a437e88e311be102c16689df1d7e1ffc5424ecb880a1bf47768363068d3afe31f8e578e7a1c043d1c8530e8220244308e648e7b101432f869d0d421c7439dc3a10a71163e42b880a84ff09fc0ea88df045607c2205c40d081600da222c53d0e3a0e86254880a84ff07ec1d0858f0482185c311824d13be288c13f8a85053e18d439d8a650ca61bf41b182c5068605cc2028eeb0e822104343847b1d6a29da13fc29f0c6a194c13f88610e82210442986830ba63afc762870284ff0a7c31a86530e3a1a743528ec50e06214c42a87410e721e8c41a884304fe183422286868e770a7c31a865308ea100434388410e8220d4430860d0d4a1c722c7c9df0742194c37e820503f6238c46f8ecb14ca3b842c7862b081a102c39d871d1b2600dc166817906911cee0fd83a11d9629942c78ee1080a18d432988650e7220dc72b860d0e76090c373873c9caf164472b473b87423b2c5328ee10dfa08140fd858f0c56102c20684050e76395e53d86df1cad219e1b18a848e77194c4328739106e18d430682431446219c39d882f10161bf40fd88e311be3b4c53e820d006e0b341a48eed82e614f2769c5d50b6d163e329858f0b2a165c53d8a7d0dce17547694ee58f86219a770c6fd1dc229943268a85080a18d432981731dd61d044298ec51dc93bae40488610a823ba6353871c9dcf16642cd80369dcb19343258a851da229ea771c6fd1dc30b141a4473d8e7a29f276ac6e90e393b2e31a8e5306960d8c542897f0e0e39ac42d87e9908e1fa275ac5470c9a1c52735c63508ea1004056841c874329a41d08a7d0b2e081475a82410c520934128825313be3b2c7358ed50dca1ba42e483c914e13b5616689df0c6a194c37e817906860d2c1b1861b150939ae1668a23053e18d432986fd03f6174c2e0868310821d040bc813f0f460d0c185827f06e639aa765ca23053e18d42cb8653040a07ec47188df006e0f1437a85c90ba61a0c42087410f46218413f80c108de156c38e86e914e13ad67298eb5040a1bf42cb8ecb0ca60d2c1b18a850e0e215439c88430d06174c2cb86fd040a238c46f82c5041e1bd41a485c9078a05e40bd80369d6b3ad439e4ed18da61c0a765c62d0c6618ac2048a649d871a0c759c85510ae210a728ce31108120ae43188408f4f219439c880b10c21d0442987010d4214e239ec21114451a16329871e87430e8416286fd049a1a12384c5950db219242d443a191c616c41d082c50dfa084c0ed868586820d2c373865306c62a14318861b8e0e0a06429874105010e8611682050742288c2dcc0d30893093414a43a1845e08b41d08a8506c60dea1d0c22f058a097453886e70ca618c41d0874110823b0c37385930ca61bf40fd85bb075e12c438e886510d21ce439e880b0f4e11241ff86291ca1112610281fb13be090c14f868704fe11c4060846887431b9c329828190c21c7212ec6f7028a0c2a102c1fb11c6237c30786190c36187c327825d046208ac1408a850b722a1c7598ebf1d96112452f89df0d0a288c1218209040a0b1453e83410692164c1a5817902f600dc38488530e8220ac41a85b70c1a10142018a6914ca19a453f85d514f60e842d54685840e0972224c6850b722a1c12e836b08913b2e1408a850c7e277a342c60f0c320974118822b05022a1476586370d093b3675c88609d97183c30c825d046208ac1408a851d7e16e45438eb30c9e1c7c430874110a61c0c4ef8ec586be25fa75fc6d10da616a453d45b985022a1412e822b046208bc0fd867514463afc3338a7f0c6219b453e867314d2)) (q (ReplayFast.packedGroup 6 0xa62430c93f1282021a41ac0f3010d20ae0b780868e4b1814392480985620abc04345418cd60a52272c3330f92150226ec4dd0d6e13923ffc6fb1d111f263e487d310251ff637d86ed0cda1caa254c56b1cf2202219cc6f91d9d07762548a5f03ba2a1478a8a771d8e25fa0eec7fd069612a452f81dd150e0ce4316870710a6218c4048eee8ffb12a452f81dd150e1fae30b86130c1e1ca679c872a8aa721343fe44a990c22a144ef82450c9a29943228a7f0c5a100c394855314e21ffc5348559150e194c78b84a90fd51ffe2a98a7110c22a143268a650806277c122864914f616443228a7f0c5a1844307865508ea1cbc30683af106a218c42086810ba6175453e86f30b91154e4308a850c9a299420189df048a192453d85910c8a29fc3168d93150e1ffc2a98a690caa11d43068681105620d22a9c62d10c22a143228a7f0c9229ec2c889df048a193453284031b262a1c25887290aa629dc23f8efc8fff1ca44308a850c9a299420189df048a192453d85910c8a29fc31686110c1e237c2e985d514fa1bb42e585c905f20ebc3978a690aa611541df83c514ee0eb423f8e050b3e3682397c65508ea18343ff844a8e532184542864d14ca100c4ef82450c9229ec2c8864514fe18b4309860f0e5e175453e8f4d14e2364c54386ed0e513d364308a850c8a29fc3248a7b0e5e175453e85d30c9a184430788df0de6172c2e482f9078e0f041d688399c16167c6d2472f90c22a143268a650806277c122864914f616443228a7f0c5a184c307872f14e23cb454386530c1a20d441c8863108e2104434868108ea3d32397c861150a1934532840313be09143248a7b0b22191453f862d1b261cbc5434d938ca61ba46c94f5181fe021a743c1751d0d3d3e3e987c890c321844ef4831908e20c279dc5571c652186430886310a63cea7a5c6130c1e1bc4395486190122184543872f1ddf15742af8a7114d23b7e2028f3490c3091430b8f4b06d6288c430865f1dde034c5344861906a21843168edf14ca192c53d85910c1a10147a6cf1714d13b7e31686170c1e100c775860d14d2164c0698ede9e9709141aa87c1065e1aa443087209e2f077452f871d0e463d041b58f169e9321843e08f478e3e1aa41974f459cfa214a7a1c68305360a42397c6130c1e1cba79dc62d0e0e0d544ef4f35896214e278ac1dd150e0ce42a78a710962154c53484050c5a19343228a6514fe277c23a8efd92fe02b47644ec783ba2a1c19c862d0c9a19145328a7f13be100c23f80ad1d9212c42ae8a709017215c40c47ed90a61ce643187ec84ff164c76341dd9e2a29a40ee8efd10161ce4432827f1446093419c8f411e6a29f433881a905313c5677e880b0e72219413f8a23049a19dc7a08a7d1e2a3cdc53f82ab1e753c563748f149e831b9c32c871c9e7708441484efd9dfa3cd613f8a231e2309347714f0d876616d277ec1731dfa2a14774c81d1dd13c2e35c82cb09b60e7c01b4efd84fe288c779c24d1c591c4632287109ddf193c32c8edf9de60a62762c2c51db9238e2458468906f102421b482d87ee021a3f5c80b106e1faa3dcc78b0b771d24034434990961ee213fc6610692090430f862904a2094c4ef8ec514e21ba4258827f058a0ce47858e3902e6069c786831084ff0ce447188df03f609fc53f81dd1dde100c534860714ca122c7858e3902e605e40d4853b006e11a440583af078a1ce453e882d0b753b1616283391df6156c0ee8a6886930b1433086fd1ca60d241b18173150a3c444bf47ff906e215c3f747bd902a1ef219cce2506721bf479d8a7f1dfa2a1c3ff8a23049a19ac155829103ba29a424986990d2e08c430a864308ca0fc440fc5c30bed1ffe79d8a7f1d8a277c12182c50ffe19a43328a6914fa10142c98ede8fff0ce479d8a7f03960b1476288e311be3d0440f87ff14ca126c323869706e20abc158830b0272021a3ffc6fd1e7629fc77e8a870cc2277c1218f35150a100c3ff481f8dfa3cec53f8efd150e19844ef82431e6a2a1431f86f70dea29c453e84b10b263d0c5328403103d3d0e2a183389e83127c299858a9e773cd45428ec513be18fc37e82c51e76288c32b829f1e822a1c378872c9e830b141a58f35150a09fc3a0871d1ba21b941b883089e773cd454286fd049a3cec1a4872f02e62a1c79fc65310cd3cf63a0871c9e7719d433b8a871cae29a2762cf35150a3b144ef4f398d820d02762cec51be13cde329871c9e6b0ce4799c5450e253cc633586968e270d8c3894f2f90721832389c6fd0db61c4a796c6ef0e513cae39c88549daf0b1412e474190c221943a0873910a6202c76b8f298bfe1c1a3d3c4030c7a1e9a793c74110a61c0a792c6fd049a0d12791c24d0c553c8640e885d10223ba278fc0d308d53c761d5843690cf20744338ee89e371ae436684de90cf202438e87410d3a219a78cc86310113ba629e853b0c063ba278bc6e914fa288c78aca711e0f0f247174eff8cbe1c8a77ec6670e5d207643088650e821ce4429880b1df91cfe39f881c9c871bf47214efd8a7a14ec2ff86a10e010ce619c862907fe3bfc0b981790a7a20243a088531dfa38b45424efd8c52187437e88e311be3c1c1a086c105963bf42058411150e29947758a689e0f0d2c7834eff8c523b8a19cc3391d97094c0bd8ee286730ce4771833914ee) (ReplayFast.packedGroup 6 0x401e305853ea00b12cc26f5003873e136a800c3c5006d3ffe03d84ac85e70afc1794ffd8eca1d0a7fdc245056e0cd27fcc2bf0d9d3fde12283349feb18dc36987009fe709441298f089fe3025c05c4e3b86c23972301c66d0e610a0671d85390bfe180c14087009cc738c47314fef8ba60ebc2e44fed902214ea6ebcdd709d234aa7f5cecd0e053fa633885c89fcf07640f84fe587120f2a7f1c66d0dda0fbc1fe85c89fc335e46b9844719653f7e2c785389fbb0d743814fdb872e1f440344fd98c921b6438743a78c960e9c2d34fc78c923f1a7ebc03307993f5611e85f89fa708743a3416782ce04b2088c11102591ebe3a287af05493f463e583969f9f150c2c64fcd9d761c0a7e5c7330eb13f263b787369f8f1b642d34fc58a860eac25985290dbe136a78ec4890812192c2a18f1c9f87192c78e42a985520a9c0434fc18cea38ca7dfc63d0e013ef632586df0756169a7ddcebb0e09211623988449e8b091c7a24fb986c63a127dbc64906713ed631e8f2f1f673aec3804f4586ae1c0c7a283329f631fcc4074faf8c9a3912796c6731e593e5632685490e1d3e4e27b85369e5f12c4786c4030a713c2e1128eae9d8f08cc0fc4ea9847617d2743c4050a7138ae12383369b6b08ec2fc48578ce61cc2428c2431045119e30e8466909f0e241e7484d859a3c2a3afc0dd0ebd1cbe200872e84e7198c13942618b260982425c4031d0d211e3758f0c8e531bec39448458cb638aa41fc4211f2920f62c98f9290771bdc6da4833809a3aa23fcc2391d8d09f632b827c824300f409045b58b2616d20f5c03f03d507a601f81e8873301041cc439780820e5a1cdc041073502ce01d80b2815f00ec05740b1807602c205ac03b016904c60268130826b013409a4133809a04ca097c04d025d049601e81248187012c06140c78096031a062c04b018907fe02781fe8403013c10041fd809e07f2093c03d024d0e76020839c8407013c1014123807a048a1dbc051076d0ee602883b8876b01441da43bb80a20eea2dbc5930b6d1e0642b8780803720fc00d47d9907e1f623cac83f0f291d5641f87548ebb20fc3ae47e1907e1fe23ebc83f0fc11cd642587348fa7212c3eb479390961e4a3b9c84b0ee51d9e42587668f431f4c3d047838fa61e0a411c8471e5d205642388448f6321343d847db909a208a3e8c7d10fb5201e3e888328ff71f4440347e38fa21fea3eac7d10fc51f3e40a87ce8f5f20543d74797902a1e5a399c8510e651f2e42887d48f23213c3e5474d909e1e42306c83d0c191d2e41d860c80d31d3403447458e9601a23a1c74500d11cde3a1806880371cdc00d47358e6a006a399c733003539c61b5866102ea091c7384fad90da1c7a769c6510b263b4a2d0c5910b41168e2c885a29f2301647c84f618df63d827afc5971ebd3e162458f849f07191c7c14f758c8e3dd2388c6f90e213c0633a8f009e5b1bec79645bd845a16f27d5c0f701713bc62ca8ef09d5b016475645b98cee16e275ac6f91d693ea632f8ed49cbb1bf472e4e9d84563a72284c0450a113a560228e949f4f025405c421380ae084a1e7c059079d0f4e02c83d2879b01641e643cb80b20f2a1e8c05907a11cb637d872c8e571bec39547318df61cc20f9c04703e502f602180bc83c3166c0f043918b320e42096c0450259035602980d48ba3165c2e840bb808602ea05fc043017d16a62ca85a88b5b16542d645cf8b2e173a2e6c5970b99172e2cb85ca8b93165c2e441f1808e07c20fcc04703f107d602381f483ef011c0fb43ad80920eb21a0c6fd06810d0e37e8342868b1bf41a243478dfa0d1a2d5c5950b5516be2ca85ae8e2f1be438b47158df21c52387c6f90e1d3b8602b8ee09f4b097c12c8c8c9f47027c3154fa1879e16641c786ce9f3f1b3c08e8f969f3b188c12982510d9e3e6e25c84bb006d3e666b48deb0aca37b27cbc6230c4202947734f9588a215cc2524f938cb216da7c8c38d07993e3e31d81e704cd39be1628efa9b6b15447374cd199a209dc6da4f8d9a8a06046474f8b9a1a05fc6a34f89896613827c3c17f031631da7c2c669081211aa2c2c58d033a16127c1c66909161a5a7c0c669092e1a5a7bfc2471ef70dac7bd485586d20dea2b7c56f1017202c42a4f7d83960e027bdc6611d713de636986370e053dde3d9879d908e1e727bac0430092126c2204f73830a2e6a723c2471c8d3dc667f8f6f990a06146a04f6d83ce36527b5c6650d253d260f38d8c9e4f12c429d4eb98e063ae47a447f3908e1fca3e0cf270f813da627986ce9ecf208c426879a9ecb187c34b4bef842e2fba7b1c24d05313d86333872a9ebf19942e54f5d808a0124270851d0acd250633582ab0d2520be417884d0fe12096423882483831e2c0e0474790961d1c0344485890a25040344f5b82c2021a7acc4f709fe06ca7abc8010edf213c3b74ec782d63b1a485c4e912153bbe77787728ecb21443b24f5586a227a27a9c9e31e9b0d444f84f398f12070a3afc2a501861ebc40a875e9d53041409847519d521d4278bc4a1010d3c5602a80570621212636b86b1909a212435848039096200a77ec7850eaf213c3ab4eef90961e22130c6eb09d609842da4ecf90a21d42763c0fb010d3a261aa8351113539e6293874980d21d24402494192821d1a6c9c8031283212c3fb486380a6))) (q (q (ReplayFast.packedGroup 6 0x1e143b7812e83eb16542cd81f48ebf013c13b875ea28b052c098514380a201345c65141805604b289fc0cb08d5401e803833490f721e443d8086a27b21d443b8086a277310c61d8565179944e6213913787e60eb240fc045103d44d635e86cb061544ce2ca8597226326dc4df85d5137544b62af855d07f24294255512b840e08fa851c0690fa20e727d0c0f921452e4e07c84a483eb08d40fa4b63985a30fc2748b9291c308b4109481f821a025477347bf969e062c5bd474990263d3c19845c7880a14f22cec3fb0d1e136607f84aa822b0fc440f4009809a0024656405f8e92148a02ec7450f7a3a3202dc60f0c2e0a52004c0090b3a013c65e82ff1992014466a8fa10b86337c2d8805b00be01742f088070f7e0c62004c009009e32f417f8cc916c22d8c0288cd51f42171c26c811505f232dc470912b05aa04b465444d980a233540278cbd1f42170c66f80090dbe0bfc17c8cc909b232da7d0c009009e32f40288cd500aa2d8c5b0830506060bfc6648fa1225a141a7d0ccc9009e32f40288cd51f4244b636f82f9196e44b426c8cdea25b08c48984fa180a23354427804f197a2d8c7d0808507e244a466f8cd3196e16b4896513187e217da26cc6df225a334c47084d905aa32a2897c10b02591dae1b08e38801344bc167804f197a002402d805d195204943b587bd05fe0c5c664512f8dc6013c65e8b6316c20c1418186cf098a336a40fc231103d44b62cf893a8a1f1f6440245078a0e143c367512b82ba058465482d5199144a60ea81f09f2b1b6c7ca5127845a08ec2e75125858a1bd41855123859609441a0512182ca04b288fc5af046e169a88ec1691d29446e07e80ff06fd446607b80ff0875445e34686890c55445602a80530369444e258853ea22308d40fc510f89664172886c5970de640da885c4e10866137a884c64520170d948055037896640da883c6e9220b12c41404fcd9f9a3cba881cfeb0e39440636d87108d37202434cc69b0c1e1a6287fc64709361a42423c593108d43f6333903aa1f71c0475dcebb1d0d40e60b99038a1f3216c40a8680a1ef0f2437985109e731d1c79c50f588e2174c34050f38db63912878c09506893a662cb8e989cc31bf473050ef90a638c47a04e598dbe396228cc55b0a3143b615e90eb8dee0c2a3d5c0e3054602bc76787aa8e2b152438a50e98c8a0ce2873c5e30cca1a420e3c1c70a62162a872c3131ef9438e3cf8798a1c308dc0fc50df8fe6112a86ec4b31075436e75e8e86a1b31bec378908a9cb70d9c72d432f848a0cba86bc64d2045435637a86cea1a71b6c72d50d18d820bc2867c6310e0d433631889750e0e0d7c4e750cb8c621c02864ce510e39431e1d584e2a18b128c25680f308dd045e06d81bc822b045c08a86cea187024c07680b8a183005c0078447018a0ed43b0c7d50ec142fe3388290a17b041409244418c1e187421d44398882185421c50bb886a1094315412182420c543de876a8edb0f5c1c381230eda0e5a85cc03b01ca1cda85bc0e10076013408287430eca42d60c58122a167041c0bf8122a16315f434b50af8dc216ba236c7d50ef1119e233846ca15b159471150ab8bf242a60408536a14f03fc25650a580f614da851c42f09594286097801503f9427e35986bf09bd4276307861d08791db63e8876ca13705b429b50998cfe38a284bc08500fa12aa84ac5d507313b0e3188ec2a1270f743a347a58de21cb238bc6f7028a1e9477d44318dea19c410885ca88471b7438b430f884610c43154307861e1b041835033847a40ca25fc4bf099a1b3a848c45901a9046608c8095067605f2847c1190d9d42360828122a1170af436741d983b207d22d2c5a50bf5422622c83d08d171b7c34585ae85fb0c0417e86cea10f115428583caa10b025405d50838116031405887599d9e1d62840c12120b204c283fc2c9006d41f604580c6a0d741ac3ad4f479c6239f47a3430d8d961af4186507b90461f144348f46a0f31c7c83bce4f065d41d611981f49d873b0c38050578822415a416c049105941ce2dd80690eea1f540988017076912161f2856501d212125c3c04f009a2e1a838c6e31e121382837c109025d41b604780c4a0d71dcc09750698dea1742833c3e5186d41967cd8514a0c71b3428a484f87d6213a830cb7905ae2f8282fc35f1e09417637e82c51ccd3b367668706a0b703d405f50598eca1dc282bc66f0c55415607680bea0a7198438f4ac588e62b12828c2230b75413e1b18e38a0730b1481c903aa09b0d0c1a286c10c3e1caa3aac7550ed1412e1268eeca093100c20f50478b76201429250459f3a0d02821c6e90e4141061088310a07f18f4383503d8ce640ee378872aa073187c77650378dc61b3a81ac66f0de60f242e4503387fa17ea818c1e70dae168219bce750c160cda817c31b057a3a6a816c6a90e3d40ae18d902986c20df2813c31b06f9402e36e8e448fd70d8c80587eb1c89409637887fea0471b741b38e44a0430b1c109501f83ce0b6a506c6370c7e283280ec4050cc6113a80dc33b0d9d3b763968e330d823b7280cc64b202f1b842d346078c0e14e280ac63f0e01292e3308a4a9fbb1b547ee4fcd8c7a3f32428c66310a1404e1298344a023174c2e5500f849a38ea806c35d0daa1c123dcc7b90379402e35986b91dba1caa804c07f0759) (ReplayFast.packedGroup 6 0x1bd482052638146025421e526180aa014c0d950e3815a438a92fc20b051d497688f85f90b4d3bc677882129c7b18d413445a98b5238f42d7525b8aaa034c0d852598b5e447c0f84f1f8cee3c7a306c4030c1a208c7a7880f10951cee76a84b10e75495e408853ca4ab32546a59253812a02f2928c79f1081493e6cb8263192d434635990d0a49b032c23345a18c6e1b4c2d0524b84863e3a924c6390b22079c12183590f3e1e647244ec59d8a40ea7a1c671086208442e98f42a48f38bc218924587e20f2a921c60f0d661caa878c403246d438e14f824321c609a2643c0ad06b2321a04bc0bd012e43c2920c35b04860a7c72a923f9f1e48f63d0885e9e2f127c78b523b83960dfa197c2b7069a0cba8d7c14b235d415e2cb9056a08b1bf4822484d8d9a2132001c3db000548762bb8f92a34f0f5c8d34317829a0c5a002c051000904860a98120890b05642424f9d8dfa3e72397c6330e5d3b262018ec88a1f0f6c287431982b60c6290cc3e92439461e0a59186a3bf08748ef42c99dc20b228ecc10923b1465e0479196a3bb052c8ee50c181be430285bc14b216d045e0ab8116a1570ff485551eb829e47aa370c0470dc148461f49218a3c3054c90851b581be47828c7c0e3231d466606f9198a32b0f8c8ca5191829e46428c9c0df232546060789180a16b054485a508381b2420a0e3c551038d180e3768602a0e305b48da4129825241c22d2c2370b4946b62c191ac908f196c42350e78c86439a843c3ed210d41f606c907ca47308cc0f94a0d8c62283241ec6e7107920ce0a48832a297037415287a9a2961ea204ec0f1013900260258008a2bf03b48af47158c9a1c527f2c3eb1fc93ab61f58eac9d3b011c74e52078cee034c14c42c38586481a1d3c5ed074d48de0ba853ca46b1f2419a523387421c7a301c55d0c0520ae11c882aa46319c42e6522f87f61a3c916c23b0bf5143e0a7838709d20e6c2878524a45703e405f468b87f63f5434591a4a4531b7c2d6522787da11541e851eb89d2042409850738de6173a001c05109d241cc002800323d54896026814f0e8d405e0f8901703e5488e07880d5013a3e8a146c24f051a3e8a910c61508d5487e33b8468a43b08a490dc15b0e8d1b8674e919b0dc20e9a90cc15b0a4d485e02087d30e8e00341cb521581ee3e9a3fac7f5090516f601685bd233d484e30f862908dd484616a8126a41f03e421790849d0708ec741520d81460284315520b81fe08ec34782b2a41303f42565207858200da902c45d240703cc25252018cd21024323862a9ff31bf47fc4eb39d661a1a8ffc3ed079941ae836810920d542963ab876f018a003c097429780fe4292147c2970c3e0a3a8fec5930ca21e7a8fdc355131147e618d8ea4a3ef13a46f451f58d720c2a8f9c0f51f4d47c6323823b0d1e20b421b508f9a6e3474091c105024542360a4908c862f0c5c8b9812e8237046c84751ed811647b272cc64b1cb1477e13d91dea3df043c12e51ed81b202c28f5c775026147a61f185baa3cf074c0fe51e580820f7c2dd5149a29202c28f1c3ef010d47860479198a3b300ec074814b009a47628b3c0f922cd477e2d98202a3bb05fc0df51db85aa461a8ecc5bb23af1dd409751d580a245ba8e9c2cf062941c60158027003e00c483851d188da0ee286ad06b22f90b260188213059243528e7c3f1079d473621980baa39703d405d51c981ea02e28e3c08d0161471611e8086a387053411491c1825e0c648b9c7bd0eed048e0a4812322e546fe30a846ea37b022c06c80c4a377190c34951b9846e3a428dbc4c109a20bf28dac3f90b0614da849c051212546ce00f8027010d46c600e8025010d46be02687b8a35b0fe407e84a4a3570e2c1d651a9801e02c28d3c051070e3f6a8d2c23d0bed468e33785caa167054485951a185d214228cfc097013218aa8cec27b0185466e1159128a333111c062519784ee030a8b7c03d22dd46561c385b3076d464e04584190165434e2a290d29e5b12cc28d445f808603d4043445388a6117c31547df87ae0e1c1da83970f961f7a2acc5591e5946462748130a31f096c059518d806a0f1410946018102020c2e185f884db086c18a426584ca180413645a587ee16928c5c7bd0629462601f814f009a0fa4828518784420c528c2c02f01a9048e82c8122800b1f5c2dd800507690a1625584a50c8e10fa04ec09d050a03528c1c3eb08c63f92741c0ff1d0546061438213005a03528bfc04107c216ea8bec08f018545b68b6818f03062cd28bdc4e9172945e604d8ee698032e9c2b28ba496df2dbc5ea8c0105ae2db25aec0db16b945de36486b5072613828bac14922e704140974bef8d7a1b2c1888f15027e3e5a5e8cbd117de2f820f4c01503d145c60ac815116e945be2dd87690245451e8a381bca2db2e7c0c08b40a2d716ec3dd50758b2a166c83a516983460a625b7d16916de0b445b5516985a60b545eb47bb8f760c5a8b3c42f01752f46111821d17a12f66020803f17b1459607080e9168d458e17581f4a2c330dc2b28c40a2bf024c06a515d8d6a39128adc7f70905456661a8565187d455e5ba856516e545565e0817f17492d965b884e916c9454e41187c5066945468998c509eaf04c47ab8522a29f03642dd514d9d2a01b440f512f82ba44ba8a5c757018545263a881bea28f)) (q (ReplayFast.packedGroup 6 0x1a6283dc65f080241ea769d39d1da54e963298722a74703fc25353a18c6e43ea800c66f041e11ac23280d120014e7e1f882370bf54e7613a8ec287870f0c28d539b86360e029ccc36106854e5e18d825ca46748cc793472d8aae1cb251ec6550cae28f29cac5d516314e4e1f783ce9f6718f4353869d1f663c328e2c3fb23894e46201873aa71f0ce43078f3aa71b19040568ec8a71711ec318856710161c029c4c5570f494e1e09c831f06154bf60698f1f1cfe123c1e74e77880a197c39d4e659c62399238bc1450dee156c33b80d31cee06cc97e87170416081c9c290650a32145405083bd0d9a0a543fc830aa70b05b404383ef07f2119a38bc55b0e2e3bec90383c3049e41fa97ec0d30cee03f407d92fc897712ec0be50dd8a52437284ed09d2707131c2205381805a00c40be537f8ab639da9bec0d308d142863b9879321414dee04580c2a3bb036c8ee8efd22f94de60b28e949ffb05540838ffc8fcf02b432087e6964b439c59253778812122c21b4fdf88063f7a9bac02b00f604b29b9c7c721e32044878537182ea171a9b7c8150f891ac632386b0a6db04148b7536b8806208a983c595260d3c8e37e8f22a4fb062c93e431984520c628cbc0dd232d43061ec90c0822f060c08b53358a9a4cd295ec64325794cb6374932c9def1b9c77b52b98c8e4ae294ec623253940c631d9030a6d30ff47ea53678c8a408a9b2ce91010e014c233536380fa17ea9b0c5e31f794b2696480f103654d7e1a7835313c54d7637687fea6b7190c2f193598de6199481a86930d22172415883c109494d5e1fc84a4a5631cb471986b30c1e39128f8c6ed25611ac624d86968c13203440986b11e9e182419a4e5b8c8e1a448f886968c9b062c84144238c9a108a36ec6dd1cb54aae32492aaa6ab034c73f442386ce108a9a9c8190acd4d462e9932ea69f195423d8680a69b1924811534b8726174c7e352bf8dde4afa840c10521014cce3799332a6930e241d653478cd211a29a2c6ab1e194d0e23d8686a68311fc3198686a67f03843dc52bd8cca4af24cac63d0c6e26527abc14f1ead11f623e844a93bb1b8c26d84df074a2772939c5910c7249ca99ec61d087d49ce3308247104543de2ad90f6a1ff191c24d83fd07ea49cc87f52cba5964cb299dc05502763c5a4eec12b010d25f64be89dd069e25a24bec34d06a625f299cc1cb24b54cde1558f7ca657126c9954ffd9ffa049299ac4b30a5243da999c3c90a354cc6334864709161a42997c64512814cb632f871ea64f1984993532b8c8e3cc2994c18919094c9e32f8a3a8b9b19942e641c78aa2071c2c5852f10114c962f486f30cca0f042e4523b855648ea991c3592643090c14f9280a5e71994979531f8c1e427421f83f309554c7611c8e9ea63701ec159531987860e4298bc25b19414c5602a80530359484e2ad80d324253fbe20086811fde112a303c85910a61ac478c8606a42719dc81a83c91cfe484c2338409052a0fec15590a6a5e7190c979531387f61292805c3651cba185c805527f848a100493f53118cc24c3e79383a187423b52986c6531da94c2e31d874aa61348340be46ad86a6091431a86aca60f165c2f88c509ecf18bc14f90311ece3e3a94dc6f52535472e04a91caa60b3e6c28b530388e23cc61558f30a60305fc68c507986d6198412390788fc31f8424152ff81a619dc97ecf1f25f718a414a52f99d3a0c1a97bc2bd06360c2297ac24f05314bce2f18692a5e306dc1c05299880a4a62977c0d303654bb67778132a5d7190c2d352e98cbe1c7277bc6591ded3dee1aa82450c7e3dea829c36b20a54b9e721912304254b96378836123f238e40d38edca5c7217480652e1848e0cd202ec22500b94b7e3178822a30308b48c052dd845a0aca83fc2c720fd4b6e91592770d2d0b8617086cea5b3011c02282f6a5af0b1c92c52d58cce38ca969c0bd24a6094c77152d18bc640d2967c0d3051d4b36334848b0d293d7e37a8f5ea58706cc06992c2a5970e8474352c9836606bc04d80d4a58f10144284f238cd63c8a962c6b70a354b0e28a851309720f32960cd7f1a36062c65052bf8aba1cb2272c17509c90cf619e862aa57b178c34a52bb8c8e122c94152b989164ade204843aa56b157471948578abe215a959d20d25154ac633685c8a55b1bbc33a92aca55f1b6432485aea55b157439852ab8092011c2d752a98ba640d2953c5930cb6101441152a5828612ec08e52a38dea0c22950c5e308614a7e36286c924014a7635e82c51dc605ec78a81791dcd3e7637b8f9c8d5b1ab419a52798aaa49e294dc66f0b9149e62449278a533198c411529780ae01642e8479583fa1e543ba441d8806107294ac1d504254a4e77e81bea2930234070818122914a4632585aa9e1f0b1478752878b264a1a064c0c902014a3e2a88f02a51b02540be50079e3239f4803528b823605f23e7c7cf0eed4a26117828ea50f1bac358501183f64042942c24110454a0e204843c8d5b1ab44115281815a1904134441f8802107a687cd0f1926062c6b3527f8c82208a93ec1911acd49ee1c584129e1f3c3c776527988123c7a93bc0f7017d49d630792738c3a10da938c6570d0549be8cf8faa8fc701a43f18482a4db01641e38036a4d70b1412e8e6f24d308bc10952679db614fa932c0f91f4d42fe10890bea083) (ReplayFast.packedGroup 6 0x43bc29d8a090d4e39d250ac9bf07922acc0ba8b29102620447a7886b1e8229dc58f836b0dea294410892f7142a29fc4be8ffa94130d2c1b38a151ff629fa4a6c9bf02ea3a1458a8591142a0d4c122863b066a183415b8ad121ae29fa4a5c35f14290f2659489bf129a252c5048a510cc2285475c8b270c7e0d7c4338e571e7a05cc57386e50dce1ba45538ee305962c7c57c825307923e6c2ad851a9d730b145288661129a252c716904f02e64c3c57c86db1f3928265948a091d72390a877c53d08061c545684eb986c63ae47908b269413403c53f8a090ac605cc792834b06c62854593863f1cae1d0436a8f4115ce441c58f921315f141de86d86ab25313d162ae855f15f23b7c5734f438c7e219a768c36721a53afe75685129d730d2c1b18361164e29fc50a863f0daa1c0a585cb0b064d28261938a09137d38ae1aa824506d62c3e330871e94132824585d3891651282650a8a09156605d45858b270c7e4b1c40885c715ce2c3c568927914a20dac7a286d31e3a2c52587d0f1258d2c2e1a981751f2a2b440568b0b14fe0d9c92a4b0b9f2a2b44122835302ea0adc19a87c50f3a15147248fd903ce2c52504ca0916522c2c5738b0f1d7e2852588cf190d563a1a585c55514122ca41628b0b0396413c9cc928f035e2c9c53f8af9154e1b548824b0f9e662c9a585c17314122ca45858a510cc243749878af8961725344a58e431e2205cc1b1900f164e29fc50a8e5510a63c6479385c715f21c5c5734b098c7e0d7c3814b0786b6440a504c7190de2282256fc54f0f492b2e383863f14292a9e59486e9028a2be253bc7230e423be477f86610dd22c7c5738a511e0e2be2504c72d165126ce29d853d0962101457c855915cd24ae1f683ce84ff1bac13f4327864e2c3c4d98a09080609f45538175125529162c892de94133e5456544458b2218dc2228f78864f282419389b28f831f0419a4327948a2c2c0a1863f04fa2a9c1aa8245064e20440ba903d15be101432a853f0d561abc8a94a45a1fa050a495d257064d1a162cb85950bed050e0a1863f1411050e13e8aa72752050c5858b1104fa2a9c342836b148a24ac58490ef0e0d24ae95086f5086208445048b070ba64bdc7bc8a7710b62094818468596221a1432c8b090cc229140a18b0b25422c1c369892a8d0b2c4413e8aa70d0a1c7a0a1cb110286282238fceb90e3e1a8c83b414384fa2a9c1aa86311d9a09f45538355048a194c318871f06d6050c522471f8e3e1a7475c414384fa2a9c32986311c56216c40a8f4116123d0c0a18f369c5709f45538355219d2bc63fe8212864f26cc13e8aa714120d4c19387c704fa3b445534685848a2822193c27d154e0ad415b8a7715e20c9c3428b111c564d745874e2b84fa2a9c9d48af19c564c2c351885d15e21c0c5874af184fa2a9c15b8a77056a2bc4588935d8de21b8c1b3831b25ee0bc47428e9c95e309f45538e2b056e29dc15a8b0b10d6194c9cb8ed515e14c2e585863514113fde31887028d0b1aa47158b0b10d61a12715ca090f8e38ac5838ff7161e09f455389b3258f0d5431f82450f8e21740ba902d8e061a8c19a4ff784fa2a9c9b38e8514ee0d2c15b89b31da328240ba8ff69c5738ac42e882704fa2a9c8168acb14124b1c58783551da14b1e99793670ba640c453b4ed18c723b42816ce2b055609f45538f8315be10148168a090b220914985502d8cbe196c588935d161138ae522886b0f8e09f455390fd162219841b5902d258e38aa988c3a30dbe07c492c92290c2a190c2fc83f107214b1e13e8aa702ea26ca165c2cb04a23bb2942c2c50dc60c6c1b082f09fd71b6c887492b9fd624aa886c3630e2924ae77f87230e423d0456f86610dd22c245228f0715e124a6108920684ff196c13f427d84fa29dc15f900f148a4e640b98e3b0dc624ac49492e51f3a2c449888af084fb282413e8b0f0c7e395442d88531e324a14588903d221a3a1c56f5285941239544298f1910b618fc9638adf0cbe10142e3853902e61aac9428ee2a58f282472a885b10621b54963910715e14b1e0a286f71cde12cc2ad851b03f64ccc1d78ef7161144362588af10d564ab42ac8a45258e2b7a13ec92b12520d8c3f5912316223bcc52286611c5a38e40bd861702f200dc13e8a770e2a443213ec2c50fd62c449cb827ca21b2b2c2018a0913660b3c9248b070db20e8c92c47298cce1ca2758c63d1fb90d9604a803684fb2bc437e82bf04fa12c41b2881110d6403c9d78a4486cb0d9438a8f0d159509f637386e91612443457841438c3e1b9c58486e915e21b94495892904fa291471782110496093c1e3926d20fe050c188427d8dce2c2432986e506d60a7c9b781fb1d6209f29b7c63525ee172c53b85d3065e4dbc3414e818d5e1a9c1b58e811c554f1e0d7809b03654e7e3718047008a0bd22e8ce9d0ba24e7c2e553c5857a4e5a808c6e31c66186486c4eb78cae18c4380885b1d6e0a7c13e90111d854f0e357853aa76316449d853c183ae09529dfc6910d2603fc25253bd8c5210da9ddcdc70b3e36329dcc26b01c6099a9dbd3b50ad6039c0708268a76b03ac0728268a317462c3bb53b39c3a160c6c04e639e32398a9d8c63b10a1289e32f8661144d4ebe330871c9dd305d477453ad8dd226b29d5c36b0e454ea61ab89b2a74f091c94c539d8bee)))) (q (q (q (ReplayFast.packedGroup 6 0x2e260cc3fd09092f9e7b98bd9831606045b34a51847a2222242c23b0d0907d692a8a51047a43c433d86bd0c32188c36585950c22165c18d85f7111249b40fa83f107fa2f648a68e531e9a3d4c5eb8c17183230540288f310d2e440c1bb8be706222ee410b8485088e2d6c0d58c1ca29b186430883710d2d3d3692a831b151207d431185951ca64572528d25514a243c47a6914d0636443c94e8c1ea29b495452890f10c460c6c8878c1f1ca63d4a7a6d25521e23d34887c6190c220dc43494f4da4aa294431186cb0b2a307c95081f517c23d348a683471ea6443c5444f539ea60d6c1aa8a629e9b294492a81f517c2307c3118b4d04c6287c4f18e531e994a8618d9254a53b07d48308a88a4db16542cb823d24d9304688583ac96832d046088419182d49b61fb85f6a4d708c41094f739ee62da292ad0f1237249528aed15d1575495687892218d7a1b2c18486190b2a18442cb86970d260fec11885f6a427165c2cd921284fb0aac13e5213855e0aac10951e385560e028dfc42b07593d9e2cb859909fe0f3a528ca511ece43c48dcc6bd0d960abc1558ee1061129465288f678ba6184487886190d2529461898b2d21e2165414d831b06e22a1c5288f6714220d6c6104f67943a2ae41ad8f66a2f3150c1d6515da21e287c1a68bd6a2a718448ae510f963a079c50f412185aa04822dbc6eb0b6d43c61e490f1260d0b6e15b835105b544165f18bfd04b62d3a881c2311dc143c62cb90f10baa2c8a878c595163543be33f8bfc9eef16542cd92389ecf0adc36b824503ce3e3c7bb82da9e8b0fd426f4ef3801e42d2772c8e106113b5e08991788beb0ff42fa4e6f87f212aa28cc5950a31397e1218f6694a30c7430886230c32394c1b886930d2e22261fd8684907b185c30f8692899b03840a8818b037909f63358448845f3b2c737822f041e0b140a290410b424a7476b86f71e2a1bf47cd905d04fa0d0c7768a5106e20dcc31481ad2186035407984cd254a134426b85190a2e04546a98e211c4e34d46bf8ca11c360fa48ec82271b9d13361078f9b0dee3bcc9368037097e0e4213ec5a1253a39bc117820f0dee0b1478a8f9b20ba4f140a28ed702f21424779926d006e146c0ce84cd09920e4420592531a3634d46bf8f45194108be7378ed7045e4b9c1b1827c8a3312cc36f905c84fb146413e883d257e2cb241ec51904fa0b147378ed7045e22240b992e70b424a740a286f709664174371938706e64afc5438a1d1caa214c78c85c715da156c28a851b0366032c4a645198b424a74368910e84fb09f41e490ef058a39bc76b822f111205e40bd817325ce0d2c2d086f71e2a05149e2938706e620f42ad81b30196021c1de852b0a3120f6373859303f6397c5758a1b080a18d4974886910ca20c4428858f107a294c29f9395041612bc98880369cbf1b9c32c8631220509f687786e70cb239bc76b822f25ce168494e81fb0dee051487884b321ba4174772827d0dbe14ac8d283710d3211c472f871ca1e339bc37b814503f643c2772c517075e3b92878c51d1dca0ebc2598516906b0fe441a50ef96420b147378ed7045e22240b992e706963c843824ee59e823b9477b4ffb9abe321412d8d629de71bdc107926d26093ae66bf8e210aca386a489cdcb1b42096c64e4889a0960b2c109481d8c1e48822d0c913028a0b142d09041255a3ae40b98ef31112224c44a881d1e813bce2d08e431dae0dc47794f9d969e2dec0c58bcc9de73bcc4898145058a16848208eb900e6010c011804900f21bdc37e85b9079a3e7425990dd0a3606a422486191ff640dc2a58f0f11353fee307861d088210fc255857d0aa216049614f9d828a0b142d09041004601e42dc83cd1d721bdc335844903523cb2779c145058a16848208e431dae0dc41b98ef31e3e22ac0f389389e3f011402180471a0a32340c58d5e9de7011c02480791de63f549144ef3808e012433586430d2e1a2c4a049139de6168646288ab278a3b5c737822f1dc201d403980790b42180c7f5889306b22392301c35b06be21ea2d0ce6f1dae3e744898f1f004208bc109860312b64f144738e5510b6209431f824300ea01cc03c86df10c241dc0f385a1255224527ceced71cde08bc7708fea9e870f8c7e449139dae0084737822f04263ae40b981450dee3c7c35b86df1e86045428d855b12253d0e0b9903512271b7c3308f43122624f420285c72762203a7a2c18b02453c7e7378ed7045e3b848874f0f8086011c6d193171b9d3ae676b82c5028a412c1a1837300e600744d980d50359399e83f8e669653183c8df4b1f9c3a38542238cdc95f32be49a94b159e822ac257cc58f1e563c343508fbe959701c456548e38cd20164029840911c52b9e2c78ede95a332746a681851a2d2b2e03685369567101439d4aa787de0fe4232492b9e3e24ac9aa4a7f86ba3fda53bc047237129460a2855b1dc60b2c129926b1f364cca50ac05500b2146a504c6f7058e1b3a4dfc4e91a6d26ce2ad81ae929b01648f1494b88e6386a1e4c9bf0792252c3f58ab302ea1ff44d98b1f10263d3c50492b10abe2b9c32d894c92972c9c50a881110ba26fc4a58aca942b0f2450a8ab3136605cc7a28f0e936726cc1e44a15879226fc0ba937115ce15647938af8879326fc59483c9156628547748b27137e0f2455981751652) (ReplayFast.packedGroup 6 0xec5c490670aca301c1148b7f178630a402887430eca42340d38b8e9787031c6128597109e142c85b8b8e96ff031c0c58c25188e44e48ac80e1014e165c6008bc318523ab42318b7e9787041c8ea4bc1984a13546234bbf928a443c49b4bb7847a20b25dacb3922c62cfa5d9c0551dcd2ec61f284831b26148a59ec0e701c22cf25c6c051009e2faa5c4c15902ae30225c0c2151dc22f425aed29322f9242e0748b5c8ecf00f401f8b6a8b0731048bd8c2e887b04247ab40c7818e10f45e644df847a3a7a21ecb6103463132100d0ef18a107f61f59178818f309448580c703fa3094100858309be13540b2859708863ab42ca87670c2218842ca8599075a10f407a86bd0c321b2c78a8e5a8b07165c2218ead07ee160a5b4d3992265137e365859708863ab49aa819d0d921af40d080c100921b0c35a84df1e2a3e7a26fc59708863ab426f8c110b074e642c144df8b2e110c75684df26a91d9e2f88583a26630dc2238c2e89bf131c31086110b2a16641fa83ad087a068407a816d00921d9c35e86cb1e29080661282010d9244e435a84df0b060fcc07e8b8116d12e160a490809703015c35e86cb06212da636486b509be05b402487678ece021a44cc08b22951d9e18e91348b070fcc2c191bf0332015406080491f2e050484d4201984a46fc06080490402015408581991f2d080661284cf0b2a16641f983ad082a46fc07e859708863ab435e86c90a2e08043a991ed0ece2d2a100cc25099e165c2218ead07e646fc02488990401267e5f88918840330b45a58201187d226626785971d5a1b2435e851707e603f43b3c57b09563d842b0420181b200ec0b280fd0096030430c862307b61d9c912874f1716458c74b8b83170a074c1008bbd047a0a4c5c4808704b609dc44c4201970a1e4c5c682008ecf059407e85950b36085404380570ece25ce0f98bd08ecf085434241fd8b2e110c75685950b322efc2238bc1178e0fcc89c91bf075a2cdc20a91ed0ea61d9c4b984cf17861e4c59b80d90076012c06091df17922ef49098bb5176609dc10c81fd0e9e074c5db9163176125ce35e86190d921ad45b484df211a15dc5c084fb272d031e48580c7184a16542cc897307e646fc1d68415133e420c5a2499f8b2a16641f983ad0b2e3ab42458415237e420c2f89133169925ce0608c250c3218842cb89731d5a213c2ad846a92e7188430c80c108d21654612845f07ee165c2fb80c10c32188c11d823117ea2fac149827712e5117e30c86110d224542063c90b0182309430c86210b2a165c1d78f45018e117c5e28469186e26844cf85d52732268a572cae5221e2b825e2c5950b320fcc1d6841521063aa24eec14926d9117e2ca859907ee0eb420a83af0182186431090831d5211a45a3843313ba220422f823b04622f145fb827717d93aa68df8b4e978b16542cc83f7075a1864310862308d22d1c219888113ba25cc5e2845e977b16542cb8ea88e9f0f6c90d40c78b2a165c2cc8bc107e644e48df83ad166e105401d808b01b202c43a9874f0eae031c1378bbd22062ecc13b8bb51d531a3c7544bbd8ece012c5e483dd23be2f0c2678b69211a2e045de8bb702a608a43a34bbd85fe2ecc13d8bbca3bf0f743c9804b0d921ad428e921909be2edc8b18bb1044648945c082ff177a477c5d94f45875e242c06086190c4211c423489a497cf3d141d64bc584620a4a485cc2526a6242c5f38bc50b2a166421983ad00fe02fa5f3cb3717ce13545e2490ba6a630949b78c4709aa242a9e4c3c9275f31448778c3a921730940608c4716fe242c9d786212272186423486bd279215d49cb53c996ee06145a553af96fe131c35e86c90a22068428b4ba98d7a18643954b7fa272012430c86210d921b2c2cb80591d5a213c7cb846b09aa142c08e490b984a311c89c8ba5098e2e9c06080490d7a186431086c90d961b0c35a84691746111c26a8ba90a2e3e7c4858b7e975306845d453a989d23d5a9ccc6190c221a424eec0490d9216542cc8083010201b403d816d13ba0eb29b7cc2501ea4dbc62353978e5615824eec9dd0d921ad41d284df02ca46cc096536f886602fa9aec6190b2a18442cb85f1090a1a5a8dfc5950b320fcc8df5353a6a631329aacc35088e30b2804c5950b320254219900923990d9602a811306c94d4e0ce8bcc98231b242ca85990d6a0fdc60847598eb202ba7b3c3ef1ecd4c5e35e86c900aa016428b530b84f2452a982c16925d30fe429b4ee782163b9a958c61125614b9e0d58516a5bf0b3c89752c3885e48aa958c6b50e1d4aa618d912e86cb166c2cc804306c94a9611682871dc14a863c4834923b7054c8ed529d8eca42ca936c0931f55495610d81fca4271864311829522052d6606d80e716b1222630c8611242622248818692911318444a08f3104622222887c5d50791218e88780570c32188c431910f8d96443a7a6c7850379263e4c7835d069e2aea4c7c9c906a2263a5c6cb85172a16cc5c6496f9e9a25ba8aed14d1851419e83383e907ce30ca833d067188144e62ca85992271453661b85b317d92fc66288bf10b6630c2887cf73209543c66288c250b3e2f8a7b9c17902f63b9a7a6cf4d15760d7c4c74f4d86aa0d4c4e441f58d6a43c40fa87111e9a495411e888922993d4e3d0826a9e9b18643088693221e46e260ec0f72362)) (q (ReplayFast.packedGroup 6 0x2cc43ca84e916920fe429147f783522d2a3cad1d110651d5600285950b2e011c497859f1671149e1b280e101b62cbc0d58b4a86cb036c1b28b608a4720ac89a448388b2120a285c6c909c5120e2cb859923fd0eee1fd8bbc875b0e1c1da406380c604ba1b2d26d012507f63ca812e8127039c0748b59167a2fdc049916717f1070e10a82270446142a002cc25000a131c62341279d9e1d940fe40c781c242cc3aa888e81770f742dd4005984a311c89c800507ee4d72002c005042a031c1dd80ba818f2f040028215024e3094623913920ce031c2ca859b0b32070c111848308660eb41f5836505fe07cc5b58bdd17062f6c2b281052751120e0028365178200140e18223024e0854113850b00ca0bfc241450b8b2a166c0f98bd28907165c2cd821304de4a941dd8b6b16722e0c5ab937b1cd245d21ddc5950b3607ca1b2c2150b2a166c4b941c39782001410a8127184a311c89c80c70b2a166c8b08b7903e601940638c2517a22e045f0826f043e0bfc5fd8b95254a45d45af877523ba1d745d5937b20122d3205dcc4104462f7a002cc25188e13540028b75018e45c409383650a4630946239139186603a48338767174e02ec8048b48817700140638c25188e44e48b88b75186603a41b2803d188230ac84987890176070a1b2c0bb018e30946239139000a30cc07481270626419c2ca85970b323ab41f58443075a13542a18415086645c45ba84831692200c0c587f7110a1d1a05dc005184a311c89c9067018e165c8ac80bb16920d94427850b09aa2e4485b915686cb049c05d800516923094623913920ce148c0638c25188e44e48ac8c3301d213548b89157216e1d9c5c881a7180102ee0638c25188e44e40028c3301d2049c83385950b321354219917122ae0eb403f83eb0a461d9c8428c00800b30946239139018e0eec06380050aca049c6128c472272419c1b2852302b216542cc80bb007a1d0c0348ecf0eca1f5429383ad00fe20143b38c01121642145a3490b985242d485b8017171e0ee417f915c8a4f30946239139018e159420a8433168e062c0fecef3016102ee0638005184a311c89c84d522ad017e3a18ecf111d00160938c25188e44e483383650a4607f406381590626001420a84d5121602ec401874700be1e242938b3116ca2ddc0d38bd9037d149e29181590626200c02f8767175a2da40c58b4509d22ccc0d38b4a8177311c612913920ce049c1b285990b2a001420a84d5121624ec1d6807f0a46031c0ac900920aa02ec0448527007a1d9c3a38ba316aa1d6c8cc452782b22dc45b38b53236a149c3ad493b8a46031c0ac8c25227220145b9803d00bd242e6129139018e242c82a9164800b30946239139018e0eec6238c252272419c0938365000a148c0638159062624ec4a48803169e1d0c767888f167e13545b84b3fa27213545b98b67088e2d4c0d48b769293309489c84d508662dcc5b8844720aa2d4a49dcc47184a44e4833812706ca148c0638159007a39e20e1c18b0385223e0c091c6900700f401f803b176a2cc2291cb8d05fe450a002c0c702b2309489c80050a46201424187f70a4f200c2934805818e05646129139185201442748c35171e069c5d2876709aa2dca3b3c17f177d148e6129139018e0eee06b890b22ca024c8e6400582b2148c40087dd000a03a4073890b18522fdc1dd92a5229900162918805176200146144365984a311c89c80c70b2a165c2cc8ead07d6213c22183ad09ce135420a84330a861d9c8b283648ecf311c61285950b320fac1d6843309aa44e406391590aca455c5e18b4686cb05642918bb10ff62d1c5b9803b0316221403441fd818e05646128c47227216542cb8599186e458407481fd1d5a0fac4278443075a139c20a8bb083fb031c0ac8c25188e44e48b08365169a07f461b80e920ce30bc028803b1e710d966178051018e30946239139186e03a48b0815920ce13545bc803d06c9049e6128c472272419c06385950b322e2444781270ece310461b8b4d22c203a426a843316f20eb401e83eb185e01441b2c05f0e86160c3b2836521662eaa3b3cc25188e223c09380c7171244e483385950b3213543b38c09180e2cfc5b6856501d210cc01e83ad07d63014028805f0e8613a43b28b8b21660d945ce4767984a311c89c84d50ece223c09380c71712419c49d8c47184a135489c80c7129230cc5ba8b4901d240245bf8743253a30024a4cc47184a135489c80c7036e25242b29157168e10cc804905522aa30044858bbf820e45ba4a4cc47184a135489c80c716fe0c9c074890b0a8641545a347678c32165430885970ece3ddc34a8bbe9277309462391390c321654308859712762524348910e96ff311c0638c250e8601a43b287fb24222dd45a490b320122e9a447c88f044e08a41118bf31eee2f52447cc0b044a08845fd8f7717c107f60638c25031613545bc4127824e031c5c48c25188e44e4833888f03fa13545ba41fd818e038401d8c250b2a166419381fd09aa39e40288b70911f049c06380e100762e246128c472272419c0c5888f1e71049e0638b89184a311c89c90670b2e45648b08bc122ae2dfc6048229024e30ac427850b216e2e42093c229018e062c070803b0b2a166c02887430eca049c8f082cf03ee2f7a5bfc0c7184a311c89c91611782455c0c5915901c2) (ReplayFast.packedGroup 6 0xe543308243129219141b182550df20ffc43c8ed911990ffe31d8043008e01240f38b331b1a2f8c1ff9117087514a61ca82430cc2233c4748f8f088b0dac7a38798872b0e5412b8143118e0d9c49d839584ae22c40a188c712e622fc1ca81e7112d0e5612b8143118e225c12b8043008e0e5438a88b7190e21d21cac25700ea01cc00f801d008e01dc03c8363116a44f40be81751a850b76023804925210b6e72a923d26450a061b588f082872234140814310a63c6477488f68503050c4298e310b420b720a1c1431fea011c4828e591271050e14082db0c6219ec0398043008e01e420a84ad028611fc6d08c9d072a216c383826311550e56039807905020b6c33d8415095a050c23f80491c0a011c6d086530c62205434085d30b3e2d620a1c2810e32050a140c2db0cf6011402180390046011c024807700f20a041ca854d088a13742948e59087217ec23884890aee4ecc1e58e291b4a328c68e8e0b02a2385411180e1234d14a61408904888b0e542a6828105b618c4329854310fe23fc43386e91e7a05d41ae88e916da233a1cac281072a150c48243958dc62cbc1ca88df1caa22aa1cac8531c620b7616d86531daa2482140c2db05ba0a0436890ca85bb0b741ca82818a9a0a0449043958dc6237a16ec88d05b6194c9c882dd0d6e095c22283951171111616d865327220b7435b885b0f3a4c8c45183958a5220ea16ec85b0f3a0b6c32982570a9a4e4445c88832646228a16dc3c916a6095c4628949114e0b6c45082dd113621cc2d08fcd11450b764a4893900ea01cc03b80790c06228412186610806111216dc8a10c7a0b6c1ca889d05ba23b21cace891efd0b762c886610c7a090c41c8f7b10b62334412879d10460d6c0f38e3f082e09aa16dc8a10c7a095c01c886f1162225c45f88b506b639540f38245056e216c42c88250f3a1ec471f903127720b6c16e83950452054c75748a78da61b545b948a19182229c44f804300924ae44508b531675229e46088a691e3091c58748c19292230238fc3550e3d23065ba825716ae23045b886611ef6214c4788e310b423b5448d4b57920a010c02492b916ad2dd636a88de96e72d4c46b4b7184ae23040238f7b1caa23c494288da96db011402386e306c239b25b5c145060d2da63298682968b3c440b98f2693bb0a6c2dc490f809a2772439c35d10e520e672a870306aa23322a6c045009212cc29484e084af20e412b8b45008a01245b4854512a6100c775863d121e0a0449084b30a524cd42a684e1128e1acc36885930cb214447df83af10b620c44118ef7048207ec90342818dd212c49c882810ca61b4c1e48b5312712da641c8257168a2cbc4908b6912722d4c5b24b6984ae2cbc4908839168a2da44a990e916c92da641c8257165e24843698fb496cb0f245aac653272120e612b80450086011c024807700f2241472c85431272137421c8f750aee17ec41c8e2895f30aac2dc4929849a24a212bc25716aa2d14193890516ca254c3698ff510a638c457c8473121e3ed47a089211e0e251a57ccb4516aa095c1938b6512a624147fa88531c623c643698eeb1f6a2be47868f41121e248428e84af21ee251a5b2cb55120a2d1419382570db6100c5b283c90ca611fc39d892109663d7440c88170b1e38c47868b678d4e3cda5b2c88d115602b4021804726ce237c5afc1e71919095e5af8b55168a01cc0218047009201e41938939120a1b7c2d78b530c5a0f2425688ab0ca611fc64e8da11c0a30e4340841704ae49425afc0470092174c5acd22912712d565a28b5916a92cee59d8e5696b3174c7ca80471cb2010c024893912a61b4c5ab92b9221e251c81a910712412d5e7ca8953008e39645ab893896ab2d147ca80471cb2010c0248b55257224e44a98b57921e18dc72b4b5580ee01e40238e590bf62d140228043194a347c49c83c90c5e194c7ca8953111a06144334b45968a255a5a9c04700921b7c5a6c6430b5d21262c888489693079c6434b4596922d1442b86ef80ea011402480790d661bba5a4cb4500ea0114023804900f22d244a98b4d096614dc26e8921121e3b7c408885d1fea24e472c854a969b2d3403a8045009201e427092ad0a6d2d365a489530da21b7c9568921121e24e425893a0895312a47974b4b8962436a5a2c04500921ffc7e086b30d7e2d142b884e0969301d4022804900f21b6c3ff86ef8d7e1bbc29b84e0968f1b342714b45808a012459fc6b30d7e138a3a4c7490a752cf6056817518f523ee476897311f52cee31b863f11491d6604580d90eb24dea59cc05b1e612cce2c8879f0f323e3a597c045009214a426e49738db24aaa4a4c2bd06364e7a49dc6e3057a4b62497c6f71e59242e07892dc910b0fac9a4480582f20b34825480381e60fb422c918507991fde01d804b229d1ebe33f83e70f5d1e5603e8081228202e23aac0df23c9149e11683068a47052c8a3450b9dde06f2241c4c109a21b3a1b2c00507261ad42854285a2ee0012049c3772269019e03380d7000a038406d809306ca459459783bb254a2d3459d8483168a0e1c2d9852716661fdc59a81090a460a141dc846d22890a162418b45000a0e4c31084e916962d2422e857707f2132c142452386ca03842938b3300ce459406d8b2f01264a9459d83bb169a120c5a285b30eaa00141c3805301ae))) (q (q (ReplayFast.packedGroup 6 0x1b8c17b487f809a34da103c2a7040e0a3a43ec61d263d11f632a847c8007053c001487b87f6487243cc041234d21d6176919a883310642d6487386be0d6c4c148718c1e185423448459e5e3ec4422486f848a0d5481642f58dc60bd2430c01d20fe3bea417c2bd105d20ee2f58f6a907300748e2482f8dee40da02fc03b00bd1f3e06d8b5c876b054c0c592a11d4d004e3ae87d7018a004c1da47ab8076036439b479b81c203a464e436d825e1f3c1b646ff8dea1bdc35f86b3109e0f441f784da8ddf1bdc0a285168d0701fc03e85f88b6b16d4417844a8c070c1c810830a8bf7034c33b8f628b5b038444745a1807a00ec62e42db8caa20543f984751fdd0b468b9813284cf18d4121829f04cd095e688818b192901e6017803302f901de079909080eb0f841cb4073813605f2024c03f20a1007e0c0801e808f053c098404588fe11d454b40438f8e3d3c408885f1e5214fa01cc24d0521008e00e80551eb500863238665093217a4348401f807603848d7401d9292007c12b80430042008c00e88c48043011c02485ad248616aa00ec043004201dc12b801f0ffa084c01c801c8087007c3fe82d100ee01e42fc40399bfa09ec6de4023803e1ff401c89470baa24e200ec01d00e6095c02180d5199e008403b8257003e1ff4109801d00e6010c06a8023008a011c65d8cb5194e09d416b82d51986332c1b88cc680730b441e4401f8086008c168801f0072256c4a789150daa0b6c496847b003e00e44ad863104ae232432b90cb10b6205403a868685bb18a421d42db8072010c48a82db10a63c6416e44e5853e492a16ec0391dbe437449342db80720b444a7801f12b6008c36a8a7f1129010e01c82d1207a253c01182db008624b4456801f0072256c31882571192195c72a924110b624fc40a86870d0611fc2e982dd12110b6e01c8257119201d614f88ac8087007c01c903d12b6095c464802300ea01cc021804900ee01e416d89090912102421d88ad0c960d6c1218e55247e218216dc03905a240f44a78023003e00e44ad8257119222b416d889480470b4446d803911ce01cc01180790b42139446a85fb11a6215c3fe84ab11a20f2c46c847b0766383a2fdc039257e239a272c4e50b4300e437888e689cb00e439688e685a31394168834b003e00e403a807300ee01e487e85a112b622b444a824316a621840f385fb12123ac491e8e488bf700e44568243003e256c31f801f0072256c02180492572245472a907710b5168601c825721fa2322272c2d121fa00e403a807300ee01e42728b5310c113960238039115a007c4ad835b1ed90b4601c90fd11cd007e00f893b11be007c272897304ae01cc00e8021008e012403b807905a236546f386f121fa17ec3fe8de50e5637cc10986730b3e36cc06a88bf04f63332168c5a109ca25cc12b807300860074010804700ee01e416b8c8d0de243f40c885fb0ffa1cac6cb8da7042619cc6c380d5043a0acc65b8d8d04f2022c16887aa8b43007c2728973008a010c023804900ee01e46898d0518da344413190fd0bf6347c2cf88a48a9b370c64782631b19007e1b3801e8a53062c0bf8c70872b1b5c80f401f869613943f5807500e6010c00f801d00ee01e47ca817d072a21ec466889b167a233a1cac01f09ca1fac00e817d072a1bbc7ca888d0a52139437f8257116a23ec474889d08064924331885711d514a64b982b70a9a168429489008b43153415b804702ea14a444f81e71a85153612b8247048a225a294c17526e60cd2272c03912ad111637190d8872b25cc49c8257118a43a401c85910ac62c2c3178657111a3e5486989050696100c87188aa85a718ec599414386d6091c272403991560e5401c8949088a15340a1852903ce0b4a2a6c8db053e226a222c03902862524039825700ee0acc02180470a9a226c6c68c8f04c6370c1b18445119e1524787454d91560e5401c8143129214a4039825700ee0acc0238f488a5301cc12b8077056625cc0228043008e24cc45288d7053e36346848c8f0a520b546e18dc106e6221c0c58d628a530114021826305ae31821ffc1851a89050e0a189528073050c4558039129223941ff80390286224c0228043008e34146468f1f030a350c0ce8da487ff079c2944039807222ac1ca814300864d9c16883ff04b632541b185a103ce153447d45a1872a010c466854d86d6325a1ffc8ab00720b4e16880471b2a22341b18043008e32340228d05003e00740c2817d1a850b4602180471f4900e6455803907fe0d341ac887d115600e41ff835906960e54021804705a2153471c924f05a60b5c6c68c8d06ee357c0a88ea70f0a1dbc8ba8d2705fe361c13d81a5196d0b4e0228043008e34141318c6c85a3011402382d105a634122a6c045008e364416b8d0c87ff00e41a5893b07fe23341a583950cc238e40b985a1261e234a1ffc039069624ec455807500e601dc03c835310f500e60a183ff007214a65a9893c882f0adc83c403982860ffc4a488e510e20e544558243008a010c01c804703ce3e3c3cd87db1c7e40c41f184171b1a3414646837106ea364478f8d5f02a608a499f4417808e36521ffd10112e624e41ca86611156090c4a483630086011c024863b07fe14a422281e71666323420b8d9c888b0e54121866110f22334222928087ff095c010801d1156) (ReplayFast.packedGroup 6 0xcd43e48f2695e333ac69d818b18e52b7e0bf8d1c952f15946a64a8d88fe4e3253fd24d11b529360c2818119ed292e0e28170947b03c40434a1181c6039c06e8c8103463162397ccff19e631b43978ce6941335946ed85651bb11f6e12287da93e3128c08049d381de03c41c049b1881219bc234499d80aa015c1834983a22a06d40d780ef010d25ee02b8231010d25ce68e817f1b01256e3bf88651e8117ce0ba834f24ae17ca4abc4b1271912560cd837e891f1254247808692ab42b470e49538ac2068c438494f88fe11cc4d1494d8312328a4a4c9b1132611d44ce49478b2224ca131c2630b3e283a4a2c07f010a0aca022c045151a11ec545493f9a8a353433f8d5692670d4c499475984c61d6249ec041007e00ec644493b82ea4c3a0fcd19b03f20a9c148493982ea22aa49bd1b1236605f2499c2450c8218323bfce4d0b1e05d491b853b0c161dfa496c49b1f9d24ae1a78416924f0b040f94921941a1c1a48dce9d05e92456123836b0665202e2b5880b0e0d243686f880e92171754818471386b227c204bd00b0fd6025c5434639859a05e41a140979f721fac58d87130a921fac56a863903ce0b3c716825103ee0d8c31c87eb012e321c4e346398e261fac508859106c638b48278e43048205cc4e9890b0a9227d431c840324ce195c8808a18921707d42588feb140924060418ffe855b08dc11e82f4819b125c15680cd10e21a5a47fc63d1d7a3cba105c92b0c52104410592068cb3196430d48499cc6214a3e8c2b710911f1e10887c68f5311542b042a38cb2194c525400184b2037410f8279054600043d4472f8302148a090c10702410e6e02691eb07b63f2200cc59307661cba005c00b003201a43e8839a91573fb419848138d3a1a9c45546ad901e204c7a786ac8f5f0af417841fd844e1eba008c21921421d6c061800f002207f2413c82b25111f1e3379069078a034c14c824f0496235c01b813f20811d261bd823305e10cc61988df88e4b0fb422c92028e4313dc2b045f382ea17ca354ca5d13d640c455545f390d61f1c72543318e4221ac9d28ef90f8e209c2b183c90c8a242c9b386db0a921c441a58363120a0cc435485f315461c8c3a493588be717cc0ba83328d5329345588e4714f90cc6388836306964d9c3228ef904de0aac4a085d30d524bcc3928ab112021abc19846a98e220d8c9b3890506961aa447f86af02ea0cc2354d3670e220d2c1b188ff120a05d435447258c8a29342a48f31159e26ec238938d14251c86435904310d621743904723a6c24d6a390cef91dfe1c84391869d0bfa19843808724921721ac82147258e4a2c82484c36306ce2972482c96b12fe0cbc4c64901956205d44bd832f12cd23fe5568a5f206227b23a4ca5f13da174c8188aac8e4b2bfc5298f0715d51aa63a483330d521c9247dc0cb039206ca47bc1ed1de123d6115929491bb4f1c46b48cb892e44fa461ce69237917ae10485eb1ebd222e9c3880890531b6c27047e787f612b21e3c1451c5e08443389041078e235c06792f48fb73cbc0ba92348f4307240e280868f3f0a7c938463b825a00c40f845a3806a151e45c8390884718c4766930c883f03dc15942618daa3f320cac547128a24dc130891f15be255448f819512a2164c32c8fc5120618f42d187e50fd238c442d8ef91e3218f42018fbf0f3e1c1c35086d5065214fc46e88f502e61daa130c547126e25140ca895104c2243478e89030c7a100c25888fb0b450986375865b0766107c48185431f7a174c25884050b6a0984238851d0396163220fc65b032a25442c9863d0802107c3f287e90f3e216c4458eb111ba108c454441f8c7a107a2d1c03b008241222a3c19512a218dc47b88290f421f6c42c88a9032a254401d803f1caa2374211826b06be222a211c245048623d480788c2832b00ec01f80411f6e24dc0ca89030a8e108c75a88dd06960d8c4548e3f11ea18ec41482451ea506567db89370c72434c7998ed10696222c454803f00821f9c3ed88ff0b46065446548ff807e010436b85a28eff1abc19a41958d461a8401d803d02ea0654803877e91f71f9478c8538883f00ec020841e91ef00fc02086d30b4523c60a688a322e63a320bbc10902ed018e08487570ede018c8be401d803a2eca41ac01d106923b600e8ed690c7007443148eb803a3dca474c01d1299239e00e8e6691cb0074800469b803a1a6a46fc01d2709236e00e936491b3007499d41c7803a071a46bc01d20fd235600e8f1685870074161482b803a20aa469c01d1d05234600e8bee919f00747f948cd803a415a464c01d20c9231e00e9044918b00747cd42a9803a0aa2460c01d1f3d22fe00e8f968ff300743fc4809803a2022426c01d1099104600e84108817007420548b9803a3c2245bc01d1d2d22d600e8e90806f007401b4087803a021a44fc661113d22c64f289f906ae258a456cc9504b63652209c0a308251c5e00e871691573eec29d48a7a04a2bc2452c01d07f23d42451c14d025d22862aa92fc90df18fc437412781c2049a291c1090a451d3e028874e913f1ba4919475580961d5244ec3712371226e2cd8a08912f1b5453f48958cc23a021d6c3d70759224e143890a842f085c8f3488f81b645f2446c6f123f112e625c9318910f194c51e42f38dc60bca441c6e31ff10bc637182f085ef)) (q (ReplayFast.packedGroup 6 0x15e42b88ce507fa33b2677c4d1195d33a66478ca50cfe3272634c5290cf615dc63585f509a21bec3788cae9873409461c45298a5231a42b8867b19d114a66788c6919de15c433d8577098e157c67a8c8d1f8e33dc82a85290ffa252267bc67b18d215c463585770bea33c425e84c90df60e0417ec2fd035933d62b887fd215533c6634857119de131c14b867b0aee05b44808bdd1fc6157c7e380bf19e225264a48bed1c3d33c66058ad099d733ac6844cef98d215c42a54c698aae31a2674d025186d31a633d8ce906ea15dc2af927718d2331a480c579213515de1fc8577120214da676c7fd1faa0e02675cd1f0cfe345a674cce90af215dc299867b0ffa0e047ea8ce499d319ec14b8ccb0ffa42ac672ce1b1b9e19fc7134ccfa776374a665c3f9095917d633d85970b2a17d49d74cc79292386a661cd090cfe347a65fcd791a2e05fc6a64c6998d235fa65dcd1b1afe05fc6a94cb1927e32340bf8d16992734240bf8d44991b3a3c6b14c819902132425e84c7172a1b3a640c365191931e62048fc28023053400842dd8c2e0b7263bc29500b60b7263ac40d014931861938c5d15ca1b4c2b48a0f155a1cfc9634b358ca219544d047538ea6324c0c08d488ea7060c63b45298a521d4c33f8b349237246c97b4b35966a31d46784529996214a40c08c6098eb062c63c4c6791260c1a3a9c75318ea319c0c08cec98eb05fc0c58c748ea734f464081850ea52e063088621086d0bbe1778e9a8d43102c3508546924f448c31c8b8085df249c1774cb5a24600da61ac18b12912f460268bd085830b0417a4c2b985630d46c482231b7d177617085dc98d33e1c677818118d132c62948ce898d702148544bd982ae21e22b7cc5d064e18c42b78706966b05fc0c08c6a96632f64598817f166932be24182e3022132ae11d8a3c98ef063c63b4c839906062469f4351938a26341a8897e994f30941834ae58cf63174193938b15c9301e6538c0719f9329e687818f031a31a2603d27d19052fb633d9130929f2fb460349498cf625244a7847b1321325e1f783d0991b12fc21c4c6582fe3192088c1690221322615e82f4990f2e743b14c7d933a44ac0434c73859a00da638c4c9097a0bf22a3c547006d31965e98eab2165317e31890f918b131769ca8b2098b31b547fb4c57a0ea08cc7f386ce985f00f4020803b18c917760f881d9185d0bee17d86cf0c4617725e8c05117a1301e6038ce1029a33d2615cc351855315601e803f0076317a093c1270f0d2c4e1f78f928bbb0a5477045d98bba17645894c418abe457a5a3c6b9168d30fe30b93bc98731bc43014c37928a2cbc29b4bed82a22fb23c6c14b25da06f205ac3e30b3e1e3405a4c35844e087c1128c2d1b1d1d4e67c84cb1aed02be045803b0e8e1eac3a9829f015d30ae6168c2a985f166c3674c2d842a44a45c64c2b844208a46c54c29807e167c1f190a28f571eac3ab907c984b015c11680868fa71f4c68582231a011f4e11082291a051e363e987528a2f1e3428b47d38fa60e725dfc229177d304607280e91909302e33d8c0996fe0c9a5f5c0e917d5301e0a981510292348251ec053147910666a28c8f0832371a602c057010d0c5e08483169803300470f83dd1c1d30061f383d91c2d2fe606c80e5197d2fde119823905dd2fd62088e7e97bf2f7c65780d918f92fce5f98bf501ca037c62a4bf5990203646584bf381c203a406d8c5897df22e4271811d0d412fb60ab814b19c503b602980ed010d2fae06d8cd890df08cc11c82f4908718c434388431c9a3cac7bc8a0f10de2ab25efc0e101b6315a5eec3fd0a6d2f6e5bf8e1c8ce319c494b4bc782a22f1a149c24f1f460a4a5eac05907d6021a5e9c1510379096e2ea8a12816b096c05a4bd1809632aa5e4c0dd01c631525e3c1550292348a5e2c0c50eae3d325e1c14b02b233925e0cd1f176234e205dc05101752efe1f4916a977b09e45c548f1821223c25dac01524a92ece37882bd06111f6632393768ecf2504155805a801b054485987670ed200343ec8396976314dc2738bab906641648464ba787de13fc5d2c1630a6d2e8e0208fda923313a448c46c78d8e1aec1854b9d8ede45d23a4c3210e912e56308862108752e4622391b5171f1d841d640b181ca1cdc3a387570ea646f423980b0971b2e345c78227043236c25c7cb8d1b5208746df4b8d843608a41128dac971706f477e80c28f6f0434984478d834e14420f4c221230e1ed43db876f0f1a07a40974b8994b229d41b58a20970705248c591749703404c01b4b7f879211fc23d8abe96f31bcc28b42779c5e491c7f2803524b1004613b801096ef06040bf8c6c96eb053c8354b73998a111c6e44b7198b6111c64d48ad9952111c68a47ed844208946c6454d8a9a3e9445643ff87fe323a350c39f006d198e31f8243080a198c3f68823101e216c74386a120291fb6355869f21f51a0623d8655080a112c3f690ca883718cc40a87e908364d2c3404b6d8dc6165c37a908a907305ac07e88388e3f091438f42e18dc60b825aec63f1c552d66259852b09c12d5e23f84030d0e210c2c793451c6920d6029883496a7075c0f8443d87ca10f21dbc447236a1d841db44df80b20fc426f4b3d885648aa59dc0f300a605bc41c4b33850e488a597c08126352c3e23a938c961719dc9be47c982ea) (ReplayFast.packedGroup 6 0x31b2733c22701ce052c419890f0ede0f8c3c28ea7193139860de8e5b8f0a1e1c3b78ecf235204c270fd1e507c6387a728c1090a1604c2726cf5908cd1d463a88ea69c9713dc6184e49989233ba723c64b25052ca67ca86db09462ca46654e359a7625ec77a4b298e1e03cc5944d7d89f63622508c0eb1421331e051817c919719a446540cd8cd6033261ac14b02651e7e31a879e8a4f0c742934bc3829242f259dc151178523b602988ec8973103c25c45b5896a4c42214c03d1ff90d9632d85b480bf038402f41fd81d607f20ebd19f0171032e0eb80cb06e60ba426884cf225e468433d8de3035e156c27c8c2d086e415408cccd9198d032e0eb8373019503b66b987df1ae1032e33d81d70a5612cc08c805302de0d942149033047a35f40768087019630d2214c1d7023233941b2c67b09662cec61680f3199640d420a8d7d2186049e9608bed194a360c68f8127099904660eb83731c6a10a46f18dad06ca12cc0eb867b0232339481986df18921b3a71ac42924ca378a214d2c108513646221903517da36446524bbd83664984089803688531cbc6fc8ca11a3635fc6e78cdb02a22ef20ebc42903ae13446248c47195d36d637c92b1195d2fbe0d08dd0895b3e5482a442989f2389211fc6130c4a10fa0ebc67b1b6a0e040e481d7028a14b4295830712f633920ebc3650a5614b42598e2b095a156c6be9115010e4dfc22c819f01a23cb499986b30d761b0459f85f117de10a422981db03ae08fa716c6db1fb21c3c27191ab0c1e22142324bc197da2f02715c3f91bfb03f42554de3835a13ec0d84dbf8d664b126ded3c506d1362e68e8d8b1bc136e603c83cc9b6b38940ce83809187328468d8cdb1a6a230c4194db19a522e146844c2d81e639ba615cc2d185536b627c8501036536a635c825c9b3b1bf480d4d998dfa0cec47586ce9b2705140d94bbd81162ef2630ce0d18c2371a6c8d08319bd363e65990831909362e16a8da49b13387484c8dd08983130466d4d878cee4bec90f4d7d8dbe431a6bbcfe924623a748684b699ca22da26a8cb6d225d2e0630786170521235e46b92a2886f2e0465786130c4a10da64fcc9f1aa206046be4c739fe23bb2438c40910e210da3e9d12f03590b8673088cf1dc5076610a87d305c20762161c2c306d20b2c6394d67a1921a1a317c62f0c6a283a6a4cea3061534fe31c876b025934f67f8834499b335fc65081811aa530e661c8cd89a770ff492e85f0894f0fe42534d2b87fa36d2690cc931ac5343e264928a9a17037c0758cc4917f186425f84c9117d340e2a18588800300043d2425b84b6283a680c0e301ca372a5fcc0e317f1095e12b8d6899fb34046464cf59ee22dde5bb8cf519e5129e07984a699cf31bc0c58ce699f318c4319899897bf088410d8d868e5f1cbc5ef4cf1831e06346364ced82a2052c6734c3787c60f746ff4ba99aa6346c0c28ca0808b01f484b8cf080032ea437880450df6134465785570cf6000414b8c6b033a1ffc159837e8aef2d4c3154045800215dc0228571052e3e9a022c0010cf606742ab912d186e0114000857707ea14dc0b78cb0986f155c0008297210a15da5f3d025042525266528d830316347a2bbc5770cf6155c896855f052e33c481d45778aae19ec000819d19da1ff467c8c370aee157c03c8be7098e3f1c4a48cfd181631a267cc67b000206742a5857719f13406674818b19d533f66058d7897cf1b6c7ec870f0c1e1cac35f8be7167d33b63fe83fd1b6a33b261cc7ed1bc530de2ab867b0aee1ff48558c3902de14dc1fa87eb0a96339459f87ff186d30e600087fd034e31ac61c4c5b81b6038462d4cf98abe30d2661c18b191d32c690a8380992f35e4634cc9d0316345a61acd7f1942386c61a8d1a8003155c0004c618cfe3812620c17f031a352a3a8c7510b592f260a481531a552b96204921e920331a46e948c1991a24fc658817f19851db635a86cb0d922302397c0e7179117d61d5864b223112f63978cf71edd0bf60c281871929011693a8b3f0e55000633d912d008a33e4022867b0ffa42ac7de855f192e0bf4000912d15960a5c7ca84150a3a12f41be882b07ea17d468f8d571b06385c7068151020e05fc3b645f597da2b9462e8327197e1b4c23d8ae0897b00040d0837718d60b5e3fe8c38800319ec896804519f2409437880450cf61ff48558fbd05fa4134635912d0bea0a5c2af8f950df614743958cf118820dfc1bd81b712020fd493a84bd09921b3c18d81d918c200046f98d1f05ae369a000cc611be6374c6fe8cdf0002369a67cc4cf099649d481d42fd8de20bf267bc72f02fe33d60c58c7a818f329468f8d83018e355a66ccde31ba6387c70b8e0d1a720534075887885fb011466c87ff0cf644b463582970e560bf4159838099e34e0c43e42fd8c321bec0b7853707ea110493a8c41099212f417e4cd998d624040d083731fc630e2630cc6117d9320e69c8d290cfe34c2634cdaf0b66372245fc60f267900466e58db91bb234c466c80dd002114a6020803f1b3113068418ca0808b01142b884c9098214a2022c557098219ec2bb855f209a37e46f78d531c360cac02247538ea6320c6b345298a963d2c72244c198d214a42ab837106ea05a429b8fe3159631ac2609277117e06ac61c48bf835a44bc08588bf088931a633d857718d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c1ba8d92808b14ac29691b0802f336c7098e1b088e230a003c52b001e02d41b88375000e274c02984e7008a13ec27c84f7035214b41548c251956457c7de85cf002e132c26884cf086d005e5e08017182212f2022c00f06e20dd400389d300a6105433d852d055230946558a3d22be03549648fbd008a026c28085cb018e132c07340c7818e2fb4093c1df1ee103b668e818b1945005e6bc8d310f3631a43c640078a56049c27c84fb001e0dd40d69215000e133c265823f19dd001e0078375016a48545f984f709f213ec278841506e219ec273894f0402005c96084c9098e3674617844108a603b42ee92b319020e6432583d9000e1f7c916873703b1005e00b8d8e84032fcc7f0801718d222b40c58b70824f003c1ba81270365070e3188f3e824f003c2808375016a06c490a8dbd0dfa0cec6778c80819718c475990ce816b14b405a40739f7a10540d98127021a3a541b08072816b003c1fc80b506e203fc65340b5801e19ec1fc90a71f2a13ec712800f02c6015445282330a0213fc89388d307f202d427d84f5242a05cc33d84d906ea429c2048443082a11c414d834b0a3a10b421384cb0b5600542648d9d034a11bc2d0864f1086317205ac0cb016a19ec00783f909b20dd410081690385080600783f9019603fc612800f06e20c1a0e1ccbb0ab6423a065c0b50cf613ec27f8b290195039e2808e488197003c1fc80b50cf6136485380ff01960da407382c518e5039e37e850101ce0b1425f40e7881210fc30b8ee28197058c612850125ed02d633d800f07f2429c2a4867b001e0fe48538427085a3e8426c8375082a03fc238834b0a3a1324259852d0996309471a80c71dea3ef42b7832717da06ec6f1855b01a64c5467b8803189e14040a080b50d9d003e00780e70cf60e5c9d783f901963e842ca85970b360d9c0fb8c51220a096a073c0cb001e0e5c9d783f9099619ec7d08201000a16542cb834b0a3a1d840738c51169e070c1f1856f172e42dc5bd40e78cf64ebc1fc8fa1098e186431084e709f63d9c47690c508de10547158bfd18a22f345bd8c3102a2039a3b0c67b001e0e5c9d783f901963e8410085950b2e0d2c28e84cb0e8a2cc42b793068e8b16542cb867b17da4c1a1cbc67b0196003c26386b50c22165c69d42d585aa3632007c00f07fa0e5c0b681c912f60dcc5b5461399a209d413c8cbc8bbb38143ef8e0e8a3337046948b831a110ede1ec83b687ff0ffc684445784120c1a229c6130c4a10ea1cbc0cb098e12cc264800f0cf60e0481993690de60e5c18d851906d10e5e37c870d06ce4b5c36741df95be35520a4c38707ae0ee205ac421084e30b4229839101a2077c01b4017802e06f2059c18b192102be6618d08802f1e143c3876f1d9e005c8f68e5b1959005e636883318dd003e065867b06961474273814908e20fe425984c7001e06dc7159209088640d42ad8415085a3ef42a4856f18a638343ef8e1709fe13f422b8459036a48343a1400f81960524007867b0ec2152c37c84a3206a110c66580f301ae01f426384b309920fe42658fa109ce005c2808ba70bba02bc3a28ffb04b5005e0a4800f0cf6128c2ad8ccb01e606ca00ac56f1b05003e06584c70a5a12cc264814907f2132c33d8fa10696139c20a8fbd0a920054255909701ae02cc3798145002e003c6378d391a5234bc5cc8ce7016a1774693400f8cf60fe47d0800e81670524065852d098e3ef4273814507f2132c33d8fa116ee005a00ac41507f2132c33d8fa108e214742738443206a02cc3978d91072e15bc05784ff002902ce20a83f9099619ec7d08459016623040d28b7797820056673800f801e0052460c0c716ee2fb23b0c4c71f8e152a39bc18b1931005e00b8d24872f16846c14149828a032c265852d0a560e5c6758c831762052482d92531181052606584cb19d6052408284e710661dc43b28125059e1dbc3ba852d0a562ec4026803d098e33a467e8185127e066c5fc87610e6e31821cbcd7d082a032c2738c831b1213dc6158433099633ac4198c0118c21dc43e58397070e383c70b867f1b9130ae6c48c83019633a4295852d099633ac6158bb1033a30de0c2893e9857139c6418ceb10661dbc3c28ce9099a3232487d0c31f4e06d23eacd0b0b751d861b98c2a8e6f387c39b474389923674687464d9066004c3ba40b3991a19ec616844301d901a6028874300d21f2c3ea80b2815f1d140578c8f1b92371c3268cc48e8b329470b8e0d0c9a337a057cc2f186e089c057800702a231b46898ca90c9b0eb404587610189001e0048747000e1cdc3ad87dd018a0eb466940af8012345464d804919aa054405745a1994a347c3268cde8733326c024908319a9039e61b822701ce014461787370e861f743e580b31c1507fe64c818b1a2502ce1c390950771012668a818b1935005e2d0804d190a33fc6c18d631ae20524419822701c63d0a00ac14b009a34246478dd31b8e20cc070818b07c61dd46d88049121e0b3c6c6821d05f236ba007c0e70296105433d8fa1001e329468f818b1cc1003e073814b009a19ec7d08427185e10541138e671cda31b468983e30e8a1d0c39b87971d9e1f2c3b78131001e005400b80b3231e0e6414f8d050baa3a740ff8d069cdb052c026883303161dd48f48c989ccf039c0a5867b1f4210542138e671cc2) (ReplayFast.packedGroup 6 0x1ba47388a3889df1ba47388a3089d70c6c1b4447d86d6245223cc087101220ea227c32727122b9a124c3b30cb61bac2c984b1080a2e04407880d0fe620c42a9844f089611f442384eb09de19f423c85db244a4e9c953875b0492030a1d0c3a1170130fe1a7834b0396409c5354ae795ce2c0457f8c3f15422b641ab80b4987f18c461f8e57152930fe1ab8c37816a2b6a617ca8718b20f22616c8651e564332615cfa910ca163c5c0492b950a24ac5294ae798562cb43748c2d153a197c573871c985b30bc574865f185930be3298c2d8dd21c74432858f17022baa615cc2b157230ac1e483570c622d2c5764c2b982239dc54d4ae795ce2192608c3c90ca624ea603c1750a7617fc29e4bc58962301c74348838c962f123e0ce3b119e220a29dc70310a63c640ba853d0a76182c35787c09817214c73e82b702ea4b82603c81125c52ff62028edb1dbd0b7637e848b1f0648047d5825105b90e7e25a900285bb00dc1cf82dc97f319849c84bc587561b7c92c47f581be1fd48364311a4d20c425e0c3591cbd2efe0e482b297631b548834b2996523c4216dc63305b50d961d983648f9305d43e48605261d2e761558f311c5e0844392828e970305d47604941855609fc42381fb0ba62e044a04b958dea084497b42018556034c97f82071cf608025c1c3bf2535237646e830696ef05a45894b719a2235a40bf8d4a96633e346b14915922a4cb22fec5fd0e0d2ca60b985ca95e3132c7124a4d95e2293463f817f18c525ce4b98d54922b393c48a4adf815e358a554c4cb1bdd2a5e2e1918d272508fe930823e8f57012c3d54a7984f209ec6d54a6383aa22e252ec669072e296c553869a94b7185430e8690947b10442a34a0b8a9637ba4eacd870ac1075e05f843503ad274e6758c3719d126d669a8ddd1b9e23c46a9498f96762f1c67d497d98b60364659460187e218044bd496d800a0e4c5ca4965846a0c1a0f8c23503e12556041807b0955253e54b8d40926325546c045ef8bde17b404348ed811e4c2a475c48b0cd246ec89b43f787ee25ea470c14f02aa056c67148dd83b60a0c12a47e781fe1a3c3f348cb8c2e187c34a48c3a22e128a452c0e901b6335a206d1ab0819004e00983268f7f1efc452835f06ae27a2452ca0b06a62aa2426c31b25f21eba3dfc9b523f62592260c7bf09820d6c7aa47bf94f2296c1aa89da8983282c1a68aa881f303e4260922a8f53010401f8d5880273ae41bf801301fe0df411c92a900460fcc26e445d847622d457282b2802738942b08013035a117475c44c19fe20c3a009c013034e3892009ce251d7213043df856103521ea4221837d22360dfc98e83d5114a004a3dfc10d012a494c0be912311962134350839f06821ea461f44c19c4a15840d484430f7e10544618c070981230e9328eb88f7f3ae43df8561088606a43d48e211a6a384c27488c28f7f1efc75c48cba24618e401b48c189d219323c5d19b16a6481a009cd7f1c42336c69a8e1302b2036c0de84e900261e2a100c4910401136e35f84da881b221420648ad931627041aa8968914b37bc6bf818f1941226e4be898a91331acc8fa484392fa27ac1ac8a5c906718c431a896c8fbf263c531835715111efe07c90848f4701fc9b1479b84220c1a3b0c6e321151d1606d8bc48e87056c5df473d8a422c0239bcb9d0f091c3e1f983ed0721005e31f80168bbb0c7c18e80868bb30d7c4ea45cf863614222e5c653261d127624e8499010d16ae39e91068b43294c1b58ab68adf185430e86968a03188c36588eb1dd913fe86180bd2456026423544f59a3a328c0c58d808993127408044bf8a96131c95c4127824e132c64f44bd8c8a1c3a25cc227043e08646c244978cca0ed49ce44658c3218449ae8690887f385471485b31b7510de1fe83f90d291036334846e844b089c1128dde876b0ff41fc869887330c741c041198c8e04621cbc05300b2119a197c20f006d096e2208690847f23741854201892e021a0efc6472599076646586151f0104662208696816b1cf43d1870480d309e444c40178c6e283a00ac65f0c820914197907b1e9e1a947d6400f97e224c2003c00f000e3ddc2ca85970cf60d2c1b88375260e176400b8015188d005e00280410cf6139c5f18c0d179a4c1c61d822302ae019c193847f00d2392c62640158cf6165c695851d08e20fe47d090a709963e542ca85970e8a1efc00a40078232156c0038119016a005c7ca86db096614ac3878e2d0c1e18546da84fd08c9005e33d800f016a04641ba84c7002e224c02984b901a2218208cc1d9000e003c33d81190db614b429584f709f213ec27886f906e23f64387922d0c1e267444d83070b920aa4470411983b2001c2a4800f0df213c43858c0b24ee13e46578375016a0dc41b38c57023102ce0598d0c83b3003c1ba852d0a56076428081df24c20aa20efc3752591076600783750a5a12cc2958a15055205149644119993a35e468b8dd9076a3682073c54b19b1031e20680d480e730d469a4007800e156c7898007001e14ac29680b506ea005c655903501a23eac2ad84b30812427423284ff09fa06bc03984c708a61d0a00bc55b1c99001e007837506e202d40039277002e274c029852b0a5a0aa406a809b0a96046200bc00f000e49dc1ba80b509ce3d646d680c709f6152c7248016818f)) (q (ReplayFast.packedGroup 6 0x992148c73522b509f688393910daa1b4c5328f1d14f5099652a8bb11445078e37a8597064a195c0f19107261e1b440b982e083c7195c37a8631150e0e8450e835d112e3adc121829f0196216c1b78ec30f3a1f341f39323276a1f820a1c32727120994596814303f2403c0f142679f7a12220f1c26503f2050c19381e304ce280c539866b049a218c99582ab04fa2b2414890c3019e02b48cd8b5f0ade2bd2133c4b11cee0aac9958a6b13f22b04786938d101e11c44128f310d32190c2e9903115c5078e1328aff04ca07e40a18e7716522ba20a1c1f9064e125c132832704ce2c0c52b814315de3b7c40784050962257450f824327622c740f1839915ad078e320938d254e11c4592414396562bbc52b8b0315123b7c407879d0aa6287c0a181e315ad099e1328aff04ca4c9c5598aeb04cb07e4132900f03f2099419385850a7e2c0476f881110ba2a1c133932b1caa3ac44fa45db90ba099c78289e28a7f2b7453689fb0a7e39522c2c5851cee02d42d0c35d06be27622c2c26503f22b6c29f905f201a275a29fc8531e322d12132c1f9064e125c19382650a7e161453a8add1486281431f8e550486216c4298b11253116162c28a2514da278c2028edf0c7e203c408885d0bb516161ae86d50b0a3b7c7e6881110ba39544fa88af0731161648b89fb073239544298f191e5e2b0a29fc1cb0b0a29d456e8a4315fa0d7436a84050c621c0c42d88530f3a3c642d081dd10a21aac5e581810a7d161657684051dbe203c408885d04ce289454186310bb6278a133c85d1caa3f743188a1884cb0c9c1338adb04ca288433189d884cf161473b826712220e62133c6e90962441c73186d510a6299c13390ce8b0b39dc2c245db96121a7c4284585957e29a42c282608adf1b7c3218b4d24f63c8a24bc1cb20550b7e42c87b110b61e740f38f8f27723c2c16f43998936072c2a1892d0a6a43fc40486b1073215bc7e184968bab3c1481f89f28b43395c50e458586be27da2a9ca8906b2287a133c35f06ba18c44f18e5713ad0796867885b0f3a0a7c0ee8267019602ac0f287e283c7099c27281e31cb22c72276ca7306b2280a1d0ca870daa2cb2132c35d016908161998ab083f3010c01081f9064d07f678c8e7d109507e62aa85451f2a0ce430784ff1da215540e58587039b4b0488e8cd880870084193938f008600840e6832683bb18d414f824304d10736874854503963b448698f951f6e0ce41a5860f0c2e07344848a99156a2a3c55088f311de27ac555865f0742100425880ad271a079c9248edf08e228ac407880d0b1a07e4412879d0aa614746ad86a904ca13b40a581fc839b3e540e6811395462a4408989ec839b2a7c54a8b551515010e0108327271e010a089c4b1161d010e1938021008643a41e44043864e00840218f951f6e2bb432a811280870c9c01080430ca643a42a281cb1da23e5419c81cd040a0774277c6a5158e24cc50042058a8a43a40e58f95067207347688204895b0adc50784b117021b5c30444a78492284a102c6e903bb3edc31783391f2a194c2a2871d10d220540ee8cd9197612b43e941dd8352494c02d92c10536447434384710b0907362c385890a664e8c253805a82874c8c1028e6a808743a476890d31f2a3edc19c834b0792221c021811395aa28744a38b1a8087221c0898adb158e290402184010d4e050a089c887272230ac277404383ba105c4e78a33128e291a010c021207a010c0898021064e2aec0e6927915262a942588f0d102221ac1998b14839b010c089832700422aec5178555039616840e68a928b432fe45524113804240f408944eb9ad232540c08d4a82270c9c01080430225122662e8b26889f0d3c1a989e08227113c2aa81cb26724bbc930938100f2044c20887c71141113e57f8b2d14a616840ba889e8087008481e8042872f17a45c140438042010c19381d9892615540e5858b072e14cc29a880914ba07641cc88da87431ba4551404380862ae41d083c886671bd419943a19546108c151c35f13d907362448d0280870084021832700421bd419983a1039a13ac52a41cd864e0e8460883c90dea0ccc1ab8631050243345108853056e05d473e8335048a272a021c327089e0a8c58083c914aa195c123863106ae2c8c2588175039a164c37590cf00864b84306885b0d462b544188f1d1636175476944eb86ae30bc6058a8685470a8c1e483570c620a0452042a3854624ea227c5550396498499c92ef00f2044c10543a18dea15540e59261057a4bdc8fc9387041e0824247813f08222392199c6710f8d07361ab84b102ea010c1994021889e43f4227832700424cdc275923a80430c9c22785db07422aec0e59327145e2a7455281cd057a0c6c1c089ef0486008455883b31dbe203c40887f3106221ac80e827f04f64cb2010c2af11fa1bd49c3888b11aa00848738a93155e19042c88bfc839b2a942588a2f153a19f40e68ab10766211c40787f31062196a423caa51dbe2a720e6c8fd0cca211c54980210d6220241b481cc908f10147868847155e439c238938d13dd211e40793b113dd19f625886e925950e862ed8b2d064e2bfc99386e9074228ec61f8e708bb7176c55c867d152a28a433189e68cfb289c5598a9a8cb709fc13d901c8bb7176c5808aed1dbe20449638a1c8bb70d5c05a8adb06ae) (ReplayFast.packedGroup 6 0xd7436a8c071535099e80688531e3240e47934205840a29c41028267012e29ac73b8a8884cf081404b8a690b56025c1028a6913c60ae431f8b4a840b081457f8097040a2c041ae8c36840b025c13382051cee2baa133cb2d040b1b548838097201a214c78c8edf15d9078e4298f191dd1077e36b829082f30a7c06541378ba6099a04bd03d012d04767c182b1055e4cc447186fd0a0248041298ff125724aec41682dd119e13540bc82cd026e047204bc09703be081413589d91c6e29d40f1853f14b20d4c4ad826884d708141358f951c6e0b165808aa3158e100c2b785f30e3613ba135c205074209ac71b89e684d728140ba895b1ce627f419989ca840b08145384269866629ba102cb01040a28041ac910d154605d44ad8e7315ee0ccc52042059602280410283c915462b1c0ba865308061ab429e420594023ee41b192d3224607dc5638b4915e5077e04b8a7103be025c580839914022bfc4928205201a2be442d8741148220947a0866115ee103c1cb86f5158e0b14445848b26624af42e9903115e5077e04b8a71012e28041cc81df040b2bfc55186d50c7e14ea0efc1e3012e2c0450081df15fe0f2431f865310ce05cc1658f11148249044418af283bf158c1cc854b1bde0da49698ca1140202b45634097812e077c102834b2202078c135826907430d2c880426986b20d2c38a8b6513e50816102809703be0e847ca86450cd21ba425889df04d229921d0c20503c6025c0ef826b8962277c1e48a8d0ca6299488684ec840b078c04b81df04d608141e48f950c8a12c41df89ed092e2a44330938d260628b2102c653261a21a4412879d102a0e8439d893b0bfe27b42a4844f155a1394485820514590e8632984b684d73ee41b1826b1c6e0f22135c653261a18bc434886b0f3a1cfc38a83a10ad2172c9c8873b030227cc566860b03ce09aa1d0c5210a3e4c34435873f10d21e74412862f0ca64e4439d890313e6241c566860b080e40c471f85df276e3f6a0efc1df07420f16542835f13bd0e860ef80970dd22a14125c3c5096221220efc09703c6158c2a9835907420da424780d31416102424083c90556150424581df259e092c585888302291206986842310ca1dfc55b43a18aa60d6437e83a1079219a457c84810812238c24586470a0218ac128824109021ba42a984b11cc620843cc8853201a220c58c90311f1e174c14d88ca8aa72ec450d44818dd212c473188530baa294c5fc8ad28743194c986886910ca1e747958c591436172c9c8873b02e62b4c30582cb11062c642728f8f13ba294a16fc3570bb1025e04b8f95150e154c04b85a103c6025c2c4803b0572256459683a1143a0f2461786310bb6204439f8f271e6a05cc0c281810c160b2c40585691106120439e82df1635168637e81f524024cc412885d3165a287472a885b104a40c44418b1a8b130ae45968a1d079239542ed885b10221e7479a81dd0c1629544ee8e3c812f162404b82d485230adc14842d595aa2a1c55c8a1d0b0a0b522c4c2b915aa23fc5964585a6be1c4a134c0ad0c82398c9c68fdf0f3211c443286970e3a0a6c30282688adf0d6412282b702ea39d419a448f8dd22ec42474553950e1f7c55c82b7165a0e8425881750e0a204c303453f94b228845c48175112a22aa27fc34f077d13b649d8a5e896f24ec24bd3911521123e4958ab6889f3ef487a8c78881f3ecc79e43c58bfa3cf21dfc2b70f910e662d084ec865f0b842278a6085c30d641a7835d13dd0b5615b87da857727fc51f8afb16ba2a8215cc55310e60d744f1429182ea12c43048f2684fb0b546e04265888e1fd2106cf11147d07660ec836303f102f605e9375017d082e25b82c883cb00b444141e3864e076479981f883b302a481e814281530c9c0fc84970151065633490c31f0a13fa054c14303f20c9c0ca8327028607641e48327028607e40548b2d03c6076476582c50aaa072c93085010dfa19bc37a938704ca174c0f285d10f4602e41058b1715022bec50b903103ce20846458d5d1e320604793420b950a15540e59261058a1bd49c382650ba6294c50d8bc1163107962aa81cb24c2179c2f2848f14fe021c2c58589078a2a5c47d8c7111ad078e5428aff09624c344348865104a163c78681e3149e274451a890b1e3a29220f1c4b1261a21942c78f0d10d2205450d8ad30f3e3c7462e419592520652072c035079d02a6193814303b20f2419381f90286076405481e303ca06540728a7083cb15540e59261066607920f1c32702860764054865304f906562aa81cb24c2078a054c14301522c040ca83c8815307e419385550396498405481e3900a034c2dc867704160a9c73d840f091e11aa0cac14303f20c9c10681e281cb1b548838a410792403442d879d140249049918af31e3a2b1a054c327150e2c0452a84b1201a216436a844316464a1c15d82b90cba403442d88150f3a214c1ae83c9032a256450e863104860a7c99081dd0f3e47f434380a901ca0f9c203829083cb16842218b01148229c448f89231402194c36a8897053e3b0c065885b0ba60f9c3ce932303ca051c132420d8aaa072c930880501a617ec92d820d02f62ef41e28bf483c70c9c0a181e303f1099637a8ecb2536468c13283bf041205e409f898284cb1bd494d91a3078a0cba0f1c55503964984337844303c6))) (q (q (ReplayFast.packedGroup 6 0x476162811d078a010a170c0590392071445a87a107da1a620e3c06900863df41628381038a072408e837b06c6066c9bc84b31f2a0b841e185a104622daa034c11d00860bec88e83bd00b20fbc03484ab101101a608e8381058a0bec1de804309fa13cc1bd8f7d00b20fbc3d081c7239608540cd867b0a96373c66d8ca100d237e20e3c05907de1e840cd86471f0a20ec1e68f91038e00bc2cc833d0dfa0cec6cc91c9117d0ef602182c5125d0bee162839900850b862898059081e12cc80284e10a2a0e241f586f310120b84240853f077a1032162c11d0086069c0ce838106fa0abc15882c506c60bec88e83c3895614ac49b42fb823a06741c0804306fa0b141b182b105560abc0d383c3023a010c16286450df23a5425986db05f50f0e5258577126d0b1608e819d058a0df212dc64700b213dc5258bd5116a127412d43bd8bde23aa170c4b3091e12b20e3cf831b71047602183f7055e0aac158845700a6430c08e8375038a068c0cf87a10786071c8808496838f04b4295802b0a260ef406a411d87ee115c02982af008604742a881c711b206ba08ec3f708ae0aac021811d0df219142b78889028a26cc8c086652445047602183f708ae0df4861836901ce014c28086fd21860aac323811d244602743328689213a3bb417086c10d9a101a2c2c2df09d5115e1fb82b105560abc0218457038a15bc0a28c250aef4c9422c449785be076222bc27300850fde02184970b0a15dc0218381092e0dec0e581c9038a1c2c259856f08ae16844bd83f716b1168632286990d2619a49ab84a507e620a22c4cdc9198a371c5c88d448b0b36a425e45779f2a125a2b7cb6b0085154e30b8f648a7f19a440e8696892f010c1178854890312cc28a86f3081e144c7c1848109c2125c24c83f10d31147e0218381039207142ad81a104ba1ae4135427d8a3209f468444ff975e06045a844ef87b60f846ff44ed996a05f21e2c22f078908fe021822f0dee05140d78079047d13962e1926a896f12cc271411189f20442256c40f200912ae2968a4a87870d0c360834504a63c9488a81b507860352254c5ef1f79113e2cb8665089d129e86e854a892f44bc26591211fae144a247c481081e1382240c4c71d7d116637b860288af47bc890433d8dfa0cf2227c6f7045e4aca1a7cb3b069d0f0e8918639006e23141e144418a260164464440f8d661adc28a4407a5ce14421f3c4fd1ed10d76079835c878b01e40a286f7047d050693081450dee05021a7cbc7131e053c670432f865e0d3c70c83e31c010efe30085c30d050d661ac8d7507c235b21acc3e507be35ba197c3e506b10b8675680c7087601fc7c84141a78e050216fc32f05c20b7a1d0c07f00fa16d41e643998dee0bf21cbc44118ed031e95b80c708750d7622c820c86b30f7c1f38e06869f0f841f48e0282834e04464814102f90bf60a2906304b90bee04181a70ab61bdc1178307226a1bbc95980790b8a0f3216ec31d063e2f5437742d5a2da2ee2166c359069e210c2c289e5012227a2135c4b30dee1bbc6a4826b09c10b2637b831d11ce218430c82fa858b010c148c22f06d109ce0a281ac84d73ab422b8bd484d3159421e426785922182106c3ed095508166438bc2830b34346a38185192107660ec8d4a83cf438411b864b0aed076617e8d10828715846f841138b76032e3ba88a2817b11fc254409188f615ac40c88170b1e3992021c04321fa010c06580911c6e3e5453882c51401025e7ca84a28087024404b80bd064e3ccc02140bd81223e5404b80cb0286025c06581130ac6128c70e81df017a076464e8deb031e06246bc819d1a99077e0ef8cbf20b62b420efc19d24a6325a0ecc563012e128c04880cb0226386c386834b1c3a30ec3f586f9017a32740ec8d4d030215ac40c877f154507660ce810d1d2a14241c093090cea2cba0a1c1130ac615842b184a31c39044e0898abd08fe2b62089c47b1589032e04880cb0286044c2588f9514ca07644ef41138122050c0ef90fd0ffa0f2432a87eb1f2a044c2028edf02ea1ab445484a683bf077c04880cb0ac6025c2b08f9509462f6a0efc0911c6e02440658143012e19142b190f31f2a0d2c10281e705aa197c37481df092e11cc2588175271a12b20efca9103be2b32102c64521e60d2c7ca82d5040a11cc422895714250816567895b1521079e33286450bc6439c36c93bf07e6169a0ecc4732719050e04b8a690122050c7ca87eb012e2a6c55f89f7056e0d3c3ed4143812e29a404b80cb0ac615840488aed028613fc54d41438ac63ee41b18e3715c2448c38a81f713ee079c2518b7f1b3d032e04881d921a60c9a048c09114e202445428091040a025c0a180cb041a3b7c40787f30572101432a847b08960ecc53e420d8dda3d841e48edf102221741e290ce8197025c534809184ce2bfc102809704ce2b6c0a1809121fa40344298f190b8e05cc9b88269041a2a82048c40506ba1b5432a8631112e11ec34090db1016216c62f80cb0d5606ec0dc87f3102a089c411844d04e60244061875b123e424a134c66313fd099e102809704ce09a40a18edf101e1fcc1358291057343f41e44291880a195423d844b07662c82135c6ed1ec20f2440a87f3080a195423d844b075e47c42e9934f0c6a286a134cbc504cf025c5758205012e099c80688531e32) (ReplayFast.packedGroup 6 0x110637a929505e9103e15e84451766267453182f48137026c30f86270c2e49bc2064359804e0c6c658409b804e0d841b3834b06b210341b8840f19ea0bb42658441004e13140ed86270c2e1b8c167830716da0c9c0d5825709aa16bc2f8809b09122834383885d0e7e24f45ef800903be10a43a1916b1c120f7c2b34441804e13140ed9315059e024404e81ad02ba1354404832707aa095c004893d17be077c8b5842982ae056c6bd41df8376077a210c2b10c3e185c40485ef0d220fcc975440f8c3e189c30b920d034e2372206d39b004d101e9e28560879b069c44643a18a1a40da1acc35919b10d8e750930486b3009c96083610c4e185c30f87b6862300ec3a142fb85d20e02170d1f90d7e442a160ccbf02aa0e9467f8359085235ea12ad3c1058209520edc627045a0a0c0ed8b6d042507c60ab81f083b313ec0ec42d185a23a3216ec2971d710b3607f845b10fa230a0f4c1e91bb90b2688b84210a950a962458499084e158449b852d1f1107a66d18d351afe052c0f440f98cce191c07c926f0d2d09ae27b934684cf2d3c5e68181175907c60a6815b1a45076621b8ba4839b3e0c2a5419186220c2a0c3c0fd1d2505ae1839125042505564a78d4e82332dc40c3840719fd04462178b928203274c1e440c98b8217c204dcca51b0606046ab40918122152a04bc26b09d5025645c83f681234ae426a92ba8067116c07c4027806607240134043924e05ec01b402780d205ac0138043028a1bdc18e804589663cb447485148067011401981cd004e025402140458066132c0218069004e0114048816f012a025c1b1870b063a364c41a8145278e06bc93086f9096614ac49b807902fa032413340978086009c0c88095a186364a022c04300d2009c0198045012305bc11c81450dee08bc0d781b3278e03c447484bb0a3501160218145008a010c04882910929024601381ae808b009c0d940338086009c048803301360112048c09119ea009c89781ae8123009c0218091012a01160a286f7045e0112048c0271e06010a019c043004e00ca022d381088100ce117814104e5009e021822f008615442ad804500d205bc01381a9033a14242958033063a24dc048809706e2064204bc37f0202025c1b4409180860114295806902de009c18e893701ae01ac284938103e2067401981a7035215442ad855d0e4213c403c867b05620dfc08083690df21b6c322844f059212f404480a1098e15043459269012102ee10e80ba8123315456f861309720a948a582fb0f5a335466f8ced2125011602180690aa2156c0138509033a06a4019809106d20dc402281d91f2a27c2022c06901220da4021855b004e4e0402240c3899224dc03884990d322edc08c40458c8a1be428484b303b21b6c02286ef089e0e82048c069004e067401985090321011625988291f2a22143774033a42a494c1bf80319f2a0da2013c043045e01a401880450086156c2a8855d006606dc1bb8373004e030c742911122020242061c045006200cc013806906e6125a013c04300d207240b380270a561772019c031008a33d402280430222132c1b487528063010c11780310186010c2a8806906e60ddc0db80450ab6157418e80331d0a44440aa809083b312cc16e8828812307642a68843059a276c4f1809113ad055638882e10d6e1bba019c069018600c41b98045092d00c606180430aa201a40e4837306ee068c0b5804502ce12cc69f80330062009c01585dd0dde0b7443083c107da49a402d839721e6152c16f8dee8187011467a8043045e010c03484b302ce00cc013802b01861b6c37c855b0aa2055404b88e7043f44ec193415591ce222443040c3808a0da42c24045808a01a420683730e2a416a022c0430aa2156c2ae80c30e42103407a806906e634f41e682df078603d41b991c9004a416c0b590c3258610d42958045116e08f441390730d3619e46108c23233d030e206905b1f2a01a420691c9005a07c407a83731a7a0ddc82d8089079a0b7c1e1841521864b0c2198ccd1bca34446e18ded1b2a37ac6f3827901be030c0aa83e5043e485c3ad440d8086051486181ac879b430c034912f02ce00ac8e481ac8237046c94643999abe360c10f8c2885fb08841148da683ff07fc6b8403d807a0104689426b84d64ca46a0426b8306063c63d42579aca351c0c08c908167095c90a80b31ac909764518e6922f9095e7c58d64847f0c1c44981ac830f31040c38d408323095c6788c85032233fa0efc97d190901a603483990086077c0e281c9028a1bdc18382fd0a5630920efc23f00d309ac12e836307320dd4021855b0aa201a42598f95094605141838893035a01e41e68c0903bd0f3618386f7022235243778083165e08441e64407830633ca135c043045e0da412ec39900860514183822d04ba1ae44ce855b06fa07140e4826b0f410fde1d586df09c10fae26a810d198e10ea1ccc0690702072c021837b0732001c1e4439980860e641bd83810a3e010c0e5800700d20f221e2c88510510f0e68d8d53030e37ba135c52b04d50ef62c48dca874b15949808d4e82231be426884cb2562044217dccb30ebe3582162cb7d175e05fc5e741c789fe2f3a034c043028a01a208ec4b30a56145c359909f16b20e942a54069858a010c03481c7055e0ac408e81c506ea1c4420788e91b7d)) (q (ReplayFast.packedGroup 6 0xe4c308859b046a405a085c00507be0f846194107846e0bc2080c4e9172103e6897913481ef45b416a8b3703122e6a073c5630aa207e206fc0270006409a064d3c5004d030e01791ce8157213418d86430dc621343d791f9060e1bd447b407386361eba001c003034201ca051d0f1220a283a033c6190c220762010c6190c220084349405d80e201bc342400b979a2dec0bf818b175a48545a740038006001402083930d7a18642ca85970696009c167836700ba17c405183711eee1cac0fa8bcd260e30345f190f100ce12241f182fd02ae002c506870703d6214c3c78e31100e3d042f040a380e6017400180a3188e4b0c0d38266814716542cb809b8be24f22039c02700061af48fc405d8006227401ec6190c221a4c1c0802194a21a5a001c027059e0084001837506e606745d78bff181e23c40d08b9880230af47528441060d000e010802706e6000c37b87610a0a3a92001c0210006009c0d0888c800700840d1856106960084013836706ea0044176837300e60b8c01e86e3098a1b3c06f84cb0342152c20a811f039206dc26a8e590006029c96184351fe2075c0cb8e9908c21e0c2f8885f1872248424440039cb2110c20a8027059e00841ba837303420d9c04d80090dca0c9c1b081b7069624f402e8003256e0e5c48989531a160f9405180ab0186320c630893f029e042409887710eea1f2c2dd839d0542333a061c2bb15f902ae2df85f08147026c004852101460f2449f8c83018641ac6644003888606840db8471030e121c2b588191e561e044ce86f51e0a065c3d085f1026e02ac10a8e17000634e202ec34b13da283c064881910ca15ac23892b7072e18b402e86d30a7503261a5877e8147148418381151bae1fb48b5405d93da27448298a1e807b06840514011804207140d0807306e60dd4013836706961b8c06480e70a96004417081a1004e0b3c04d88e10a9600240e481c5030a0ffc01e8ad1020228441f280f718aa017207bc5610b4a29dc4a992b6807b0684371842709c21afc8fc40118ac210240048327034206dc01382cf0a3a426c8388c6b17ba2c4c263856907aa2c2c4a989b1256e00f440c80a723921e040c98197005a041c5e4812504261da45c687d50021039e03980c900420dd4013836701bf07342b040c9804206841b983750147009c16789b48137353c6998ddb11e23732039c19d004101263788ea4806737d42b28df6804301240108033004e0bb462484d509960ba403981ab038e4b0c6228bcf181e2f946138c3d0012056c5f5822122fe15940e040738d7647e4013403380e60084013804905da0b8c174809b0066131422280270dc6131436784cb082a0b3c12d80c921864b0c21990bb086a06b400490af0a1a0c9c6a883050ac2282405185f117be110c230832f01be056c18a916b0f6a06ec3ee8d711ae6360c8ca8d6081bf35ec7048e11114a2f62064c257262a13141c08027059e4f145b68327047e042c0d5830509aa396463a800903c22f7c49e85610be228f491381df08520cbc8b54033804e01241748381004200cc87e8cd901ee409496e8bb2806701cc010802700920b8c66c90c3035a03241d083270ac200cc75c40c9804e1b8c26783631d422ddc43885608147010401f85290f5215946cd40738042009c1b3807324ee039a039c02705f60122010c027034e2234024802706c206a417682e305d2026c1b38073034e1b1c0104099855e1272010c3811962069c08680270dc6008426284cb198e1b3c26a8e590132028c5f98009127a009c1678327141207c4061c30701920cbc17e916a8147009c216862b08b6101a04cc2c90c8e0faa010c3811962009c04c8439099e3ae49e2802081330434061817d0146009c37182cf06c60b34984864b245e00246bf8c5b0131030e323817d26121a249314073834e012401381a905da0ba41b382cf24a6152c6508ddd1a6a35fc66d8da303d202ac0a591870f6a1dbc85280730886139c2b040999942377471083111c4d012604d802706c20d9c02480c30df6157406f811b01f210341b88fab005a026465d90bb0cea0af4227411b8a9602fc915811c81bf157437d80270dc6494c7d3926502361c9c85d811c81870124861809b004e1b8c16780c3258610341b8921524ee3eac0d6843508660a9419381ff001202cc1628cbf007a0b741d28d7b1966037c16087430436360c2de8d6085bb31ac5d3841f15ca15820ffc0270dc6430c21982a5084a430c0d692c3004e1b8c0ff8ba7268e1582152cde31f1107fe2b0929f2215047616e8326818701241ac8cba8093009c1b0836706964b0408e82a505ce0dc4190832319ea1ff42a58e590aba157c0d481a700f24e04061872f204a0f4c5f385f117a22b7c4a48613097212240248c970cfe273451b863f169628fa024c415084e4ba41a781ff073221e402442a5804e0d9c960811d0a96026c152888d081e06ac63a42a5823a0f34013411d804e0c6c013811d25820d9c67a854b034e0a941c0444f85ea21bc91c85f505650a9615e830723f20bd474e86bf0dea0fdc6958fbc823b4b04013836106ce04741b88321064633d4061c54b0352030a08ec11d19e9096e0139201080d0476960802706c20d9c371854b0352069c20682af05620a9408e85610cd2102425f933108d205c445a411d834e12ac12d811d126d) (ReplayFast.packedGroup 6 0x2c408889c900de150c08f84a70926269c32f809a823f150c05881111392129c09b89c08223150c03785730242044409080b100de271c08f84a1093e124c9d689a5135a12c4965802f0bba4cda090c0b1045e0482058c5430161001600281e68443001419e421f800a0f9a0ebc00503ad07fe00287c083ef00143b041f5800a33ba0f8c005052507ae0028b3283d3001498441e1800a20ba0efc0050905076600291b6839b001447341c7800a0a320e0c005244506ee0029200832f00148cf4193800a445a0c8c0050a0d0616002844482ff0014187417d800a140a0a0c0050d9d046e190832311a901be2a1806e822b0d2c71c411182824a3a07cc387077101be07c811500de046c2c589c70222047a037c06f0236001426984c320ba04844e2411fa75a0f2408f88651e6d04868158997135a25fc0908260826f194c04d411f8b1e047a098c6170c3e1a4208dc11b00de130c0138557202104a61ab82a2824b0e8c0f9411d8ac6154405440f786c20bca037c0f721fa01ba07bc58b0aa2046c4e2806f023603dc088c555138e4eb44d6811f134a12c440792cb106200bc4a082ab1376154c85f40f780de046c4e380f7024204444ca811d10a63c6408f40f78dc604a41b080f7205239741bf84b50c2e187c31482b109c21a4426f83908223190c36f902b24b20b2c0b98110824325ac1ad897e823f265c79789ac823b3de438186d512f1046e2b180a9022b15442c54043a246010a088cf210ba9042e55b8353143501be1e480f900de02c44e48653094e026a037c0f900de02c407cc5570b1503de3b5836102f613b2037c99700de271a058c563094e02a2052cb691e81026e4cc9391135d00be4c6836b12e900a60178028812706048414071814e25f2037c7a71f663cda036c04b016101ae3198b5680d3036c5c5405d829e0e6a014c0290b4500f601a85b4804b267446b40218c7e1c7a00ec2210241003e1678742800b311c35e86c9000a01c4029802500ae003c01e857f213628540ce91c911a1003e002800f003a008201ec005262e017402c805700aa165c6218b9717e22464618402180b2015435e86c9142a2b2c5b18924803b00f40028025003a459c010403d91220012010c00f000a01b4035806f00e2188c365800301ee0d0449b401d801e001402e845f0006087c265809b06fd003e2a2800500ba016402b80550d7a1b242cb800f142a00742be8b63133d007630c800500a6188402c800f08de1b2435e8a150ac61cc45b0935501522202007c573000a01742b8807108ca00749d7805900ae3ddc007401da62e017402c80550b2a165c48e89351286443c2c1400b8e2217c2002cc4d003a00140d08092800b002c002801c8017007400586cb004e00847bb82f0804300f48b1806900160084961811c80d3008422f800b0c221ad4722803d001601a40bf403d807a0074005802125863ddc08e406781fe019a01ec01d001600f404dc6cb0b2a166c013923905ed002e00e800b000600160108f77000a0e4c2ca90f1136d019e1fc882a807b117c010c01d0d7a1b2c2ca85970be200841bb88890611008600e86110d6a0084722848507e20eec60c810b0016188c365913b050a01a41a387bf182e30545cf803d01ee046a01ed277218610541328b5a80430074005837518320eec10f401d807a002c30886b5003a026c722401d807a00742cb85950be200849b380f8807b029401e8067004e1af40d091f8814b16542cb85f100424882034c00b103e01a2051cab112ce0d544de403d807a007400584cb014a019c1c1916302224b0c05141118c2218643498595275e44ec5828b0d140e0d7c08f40a58b2a165c2f88021070501a64b6854a807b002c01e8003026d0076034801d22a501a60be82850262002c30c8611014a10dc84d80690d2a156c0ce8111024901a630c86230d9616542cb8685234a0ab411b823116de01a48b4855b1302257c4b8866312ed02960be85950b2e17c4052811482fb04c4142800b0c32188c3658611000604dc21b819d1dda019c3658685055a0da209bc5950b2e17c403340a58d9616542cd80a503ed04c600e837e822b1b2c17b802722662fec60f8be120c209644af401d803a002c04dc00300cf1864308869322a1007614283fd0d0a08c400585970b2a17c403391a50619002e00585731899002e00e84cb003a026c60c857f0c321844348800b22a1026e08a8619003a15fc30890b11f3a026a08ac01d0ae215fc86181b10a86494a052c1151d35026e2ca85970be2454200ec131026e05f41428199225e007435e86210c461b2c052831b01364a94184417d82621af4365809b06ee0c2a09bc1310a86416a098c13702620a14897809b1eee01ca09bc17d02620a1489a9163026e04720bec131050a207c30c861102fa1a448a8817f979a30840c18bac82fb16542cb85f10c3218442a192da826f165c2ca85f10d7a1b2c308859b1e620642098c58b01360dc409881a7226904c6098828501360dc42c591350c42188c00e81ab014904c62a18130813718642ca86110b2e026a098c6190b2a18442cb927701371a5c04d41258d7a1b0c0d181a10ed9047e0028bd70b3e307a007c005072616542cb90f1001d04760028595184231445a7826317c5028e00283930b2a028a08dc00507261884308843b13261efc5a04115800a)))) (q (q (q (ReplayFast.packedGroup 6 0x9c45987970f620cac846821705b101b66e8819d03460174006806d00b21e82036cdd10346372c6858bef1a5206746628dc9077a096c1ec864d059101761fc83f507de0ef2007cdaf051e09ec45d400d801a351413e82cc801b00346b18bef1a52042408182151a5205348e0400d801e01b4006842f1b9d003602e8cc501b6003c0368053064e372c20a82150aca373c6e684331b8e0f7c265800d1a110176861800f80da10540b98103191e003c6b18b3102ae1d42007c077191e01740818215198a02046b18bef1a520534084800f0fee032a007cbef1a52053406c800f1b960f7c1f28dc71b9a41ac2218fe509ee3742040ccc50012323c036841500ba040c10a808100fa014c0ab80932292017c22184771b960834323883b1d5a371c1f183e11ba6373443d8dd080db0174081807d010a014c0578cc5022601b425284551ba101b66b1815702e6085403e8dcb03a602fc6b18c8f166201b2089c0af198a00245f78d290212044c82d8c8e8227040c11b80d90076040c5f78d29029a085408981d387be0f946e38dcd098e373a057c0af00ee358a057c05d00a61c946e59055191e08546e881ab1a520a848ec405d80fa074c02e80bf191d01766e8803b0206372416e8d63015e35145f78d2902120b7c3ba875d03a608540d18cc501b241b48da805d0886372c8d68dcc85bf2fbc4518d2885bb02bc6e48051020608540ab82dd191e3e3401d80e105be372c1ec87b885bf021403e8215020637240e980af1a8a0b746478f8d1b9e0b7c6628053240a374216fc0e10076055c17382df1b950b9e1ec806c85bf014402984a5088641b43ad87470e9e0b7a170c5231a510b760e9807d017d02be6e782dd03a6372403e9085015e09f46b142df87ae37342638dc6815f323c69480e105be13a46e684cb1a1202bc09142df820634a40a68215186a1e343bb80270f7a474a16ecbef059b040c18992f11ac50b262678d08855b33140d58dd083a7074c6e74237801e372a0e9cdc900a2040c10a81d3191e00ec11b8d6317de34a40a682ad1b9634041ec85bb04fa1dd46a2810911450ab608182371ac62fbc69484151b92109c6e383d7070e09f46a2810911463f443b8427d833a374211bc1d3191e10546e48103042a055c07082371b96109c43c8dc6846f372402883d900be42e46a28757046e46f4015c02b198908de0158b7283a710546e48103085e10cc6e58dc703a608dc6b141d39b92040c5f78d29029a074c03b8d0a84b701dc5b9423782ae03a40e9c21510f104b66478d63015e2cc40c791a11b85040e18e8dc0811b3514015c1a91ba1003e0078c8f23e6003c647802b17de34a46a28109029a085409787770f7a0c54167879480572fbc6948d090592048a007c02b17de34a40a682150102021407e800f1ba608dc4bd8d8d1b5e02346a28109025e1ddc3de91db1a1213546e7408d86262fbc694819b198a371413e825b059e4de2007c03b062608545f78d29025a35140cd8cc501b2003c6848519055a048a007cbef1a5201342679379001e3732015c21517de34a46e3802b1ba60f8c0468027059e040c18b8d44820700ec5f78d29029a01340cd8cc501b245aa046c3e300762fbc694814d042a01340968d450336331404680d9024645ac0818d09059e4482096cbef1a520424046d1c31a5101de0d18dd08057020404280fd12f636bc5f78d29005604240828d451a12066c9bc8cc51b8a0b3c12d402b97de34a4040808501fa25ec6d782371b1a074c01d814d042a013409787770ee21e5c3de821723b60c541378d09059e4de40968d45005602346e2873304f60e1c66280771b910b261ff82c5a586373a156c2cf004d0a961fd897a80a7373c02982c91b990a8e0fc80a92016009a02ac2a30701014e0298d2900aa1474152806e80a7373c0298dcb0ae63742029c2c51b9a0f940298cc5055a373c2b1806f00b2372427490c11ead0b1616284cb1b9d014e02982cd05890b5626a8dc6859b0ab46e784cb00dd0b161568d6301d2052c2b18d09058a02bc39b81be858b0b146e68dcf059315c46e842c59a120ab46b180e91b9e14741f290c300de331402c8dc916e62302160c2eb23350aee8c18fe5198a342c221906c855b373c152c5751ba10a8e17f81a51b8a36bc662828f04f625d2146c28d1a510a861f283d907be37346e48dc708c613dc7f242938712421a146c1a71ba10a160ba893906621a9c3578811066e48da0bbc32b02ed01b6045804b01c200ec0368f3884ef09e4034426d85be0d42133c5350a662022132c06f0b0d098e22a91fe84c31e2c8cd8233259d090e1ab8e8b048a4b1c19a88112785026e2f58f31173a12740e2831f23c501ae3fe89bb00d6026c12290fd079240ec33989a5257e26b400c82468137090c03590250135090e87e896880d71fac55887eb12c243f44c586511f2a261481d90250c1e25d419c8243053e01ac4c4409b92ea25ac31a809b048f3e544cb409b81363cbc95f89ac8137100c123881101361ff44dd425b829a09b413d87b50ede1d345da88a282530c6c013410b8252042a12bc0df004e155c0739109023908fe9d689c683cf14bc298880882f30ff452d8aa6826f15c403741218cd211aa00ac34d0029047e32b817882230ccc13b409b8b2619743a5406f8a8a01bc04d85730f4902c637583648137) (ReplayFast.packedGroup 6 0x802102c0930bdd080e049931c8027024c00941f5812612720eac0930bb9074e04982c2839b024c2a341bd81261a820c6c0930399060e04987168283024c46f413381262352096c09311a50476049882c822f024c46641138126231a082c0931189040e04982a881f3024c3fc40e981262022073c09308210396049840a8197024c74f4037812600da043c093010d03166998d250aca34c205fc027017e402c07340c18dfa078205fc557023902be0ba82428127024c18d899c8127009c448408d8ca6359a040ce23137e385203bc6d5160d01d6006828f0c2625d2036c63f050225d2032c6552685018e36686c500e60c6c0fa82f480af192c92e40558eba45f2029c575026d012e407886916ce14e2019c02712fd00ae0198d6a80371acc26d400f809e3f4a006c04b198a02340258cc50056372c0078d6300ae323c070801b1d9e00346e680551a52052c0298109030216b420a87251b92017628591908057015c00d8ecf001a373402a8d29009633140078d630056351420c826909ce13a46e891831b91015e0068dcd001e358c16280648057012c015401b8ee2003c6b180551a52012c662801b011900366e784cb009633140078dd1035234840078d63009633140068dcb1ba206a46a280e900aa0b82006c00f1ac60154694804b198a003441a81691a1245d43b78785099a430c6474055855a012e02e80571a8a003c02580551a51012e6e7804b0996342402e81228097012c27380571a8a37440d38d29001e358c02e80db0f19012e02b8d45001e358c6e780631b96483c647808b1b9a056402e874500da015c6a2800f1ac6373c0318dcb241e323c045803b1ba237140d38d291b9a056402e804b001a014c2218561204a25d43fe827b244e36bc6e4821309d2074416b89a9026646841d887711a120414399406d801e0dfa031c00f1ac6018c6e6405d80ae3514146800f1ac6373c029805d1b9a132c684818d1b86000c6e8405d80ae35140078d631b9e01746e0812d241e01966e5806380a6018a02ec00f1ac6052c01382cf1b9e015c6a280db0096014c02e84cb1b9a018c6e5920f191e063c6e182ed0fda1eec8bf82d480c71594193405d804e0b3c1028d0880b3139c728405780ba01640b980c1001e358c5ff8dc5035a09ec6d7830505fe37040ab80631b9e009c02b84d7098a1ebc171814080c7003c6b180db011e05cc06081b1035a01646e2827b1b5e018c3c28757018a110c3c880531b8201940a285610e320dba032c00f1ac6036c02e8173018206b402c8dc504f636bc031878906920cac6e188750fda4b7c18a4063801e358c17f8dc102ae06f202ec173001e358c06d8d091a4201743b2878717a50176684800f2166358a02cc00f1ac6223c3ad877300b2006c694405980b2003c6b1888f0eae1e140b980db0182014c0d882ff1b82055c08b81bd0006370a02cc0c1051e36bc0078d63111e1d6c3c982171b1a25d402bc173001e358c0138c9303060bb46e1401b829641ba007cbef1a5237440ce81a31a8a33146e28109003636bc147827b001e1d6c3b98793114645d410b8dc11a123634175803f804e25d2007cbef1a5237440d1819d1a8a3714007801b1b5e00fc6e6816d198a09ec273805322fa342c9748dca807f331413d84e7029e13a48378dc90eee1dd43cb875d22fa019468582031b9616c4913401b801e139c029803f0036426c6e6401b807e006c00784e717de34a46e8819d1a8a04240d1814f09d23724108812f07a21dd43ae8058807f006c137800f17de34a46e8819d1a8a04240d18cc5007e37340a784e91b920fb46e58d0b21a900fe6e881a30036409400784e700a60fe41f789d4803737440d18cc5033a3514006801b1b9a00fc10985b100ba0fe41fa83ef00ad01760b6800f09ce014c29b403f803637340b6800f09ce2fbc6948dd1033a351408481a3198a0134029803503a207546c6803f041e4e4c6e48537011e0fe41fa8dcb1b8e46d41c38fca80af37246e58dc7070e0eda00dcdd1033a35145f78d290212053c8eb800f09ce2fbc69484e91b92006c6e98dd1033a35140d1800d00a61d7402c805707da372c68591891b1a075402e405780ae0176453856080b33314221845520da342c6e54057806a083c1e7401b87e213942e180e4801f00346e8819d1a8a2fbc694810900ba373402387750eba068c662800f1b9646d46e480591a163714047919d1b5e45f4137801b0f420fc41e08dd311ea46246c6401b9ba206746a28bef1a52042402e8dcd008e1dc40078dcb087a068c66287750eba023c68580c508e611ec22191b51b921f2c0a782bb1b8e1d5400d83f11ba61a6411489ab0252370200dcdc71b9a0f2c1c28074801f37446e281a3198a018c00d8057001d006e00d800d0f41006e0318bef1a5237440ce8d45021201746e680470eea1f5c0d18cc5011e0134006805307aa0fec1f983ed1b8e37240208387075a03e400d84430b6224040e88be70ac1018e02e806307da12cc37740639ba203f45f78d29033a3514084805d1b9a053c6e281a3198a00340e287a1180a36bc147827b10ee05d41b6405d97de34a46e8819d1a8a04246e281a3198a06dc006805317fe14740b6805d00da11c407e8087180a36bc147827b117a22ec03181350ada13e42788763133a3bec11781f70eee206c18982b511f2)) (q (ReplayFast.packedGroup 6 0x8e2026c01f004637ac07e8165001e34b40268c23184a08b41f68de9070e08e439985b103a2084c144828302fe48aa020c08f001e34b40a787750eba1dc4084801f004637ac07e8165009a45f4137805d1b8604b46f991891b2a08cc04383f307da379c6f48041070e08e405d87330b6236cc0e8821280bb003c696814f0eba007c0118deb01fa059402691971b660a946f983e9044e45fc3fb8de7167a3252011c047003e003c696805d1a96008c06b80fb01de03d40068ccd192a2aa46f6814f07ca017c22184471bd23f946f3807b0ee21dd4767875d0fee464c14e917c80f701746a58aa91bda003c696814f20dd017e0078b751a59008e5548ded07ca003c696804d0046053c02f8c9521721dbc02e906f1a95017e0118def1bda003c696814f00ba352c08484d51bce430c666875523ad008e6f78ded00ba352c00f8165001e34b410a84d51bce008c6f988b51bd2040403d8df0804708a40118dd480bb015c00f4047803e011c02bc19d1be1011e6a580571bce003c6968109155237b41f0814f09ce011c3bc87fb0a49007e00f8059955237b202bc4d51bdd008e111821d1b2a0b046d9401f8a3a007c01183271f324b0c6f7401f9be2003c6968d69029632540708def099613546f68de707c2015c7cc805f1a96025c08480590116007c02e8de8803f0034913801f044e08646f985c31b65007e007801f1a59022e02c8def0996015c7cc8ded09aa379c1f08d69192a03840118df1001e34b40a5804d01fe022c2748de908aa0fb42ce83cb040612946f983851baa10541148ba28117016402f80971359016664a805f1a9635a40078d2d012e03840a5805880bf37bc26580571f3213546f38ded09ae131464a80231be2003c6968d690296308c08681a9199a022c02f80b9016e379413b8dc301fe167404a8de907da05f4749883f094a191c3448193067e07a205cc08b001e34b40a580b9028637943fe8277244e370c6f4859d0129017e0078d2d08aa47dc02f40b98286061401340b79be2008c06f405f888611548de8b8f1bd1015e19380239be204dc6f7400f9be206846b480b70172030c2b180db1bda3e646f7805706fa069c6a58de5035605840ac8ccd011e09dc6e18023025a379c6f98041019645f43ad800f00bd036e0d38d4b1ad202e46f78c6509963442061cd69016e308c1be81a71a96379406181ab199a036c0a881d91a21036e3e780cb84f6017a061cd6906fa069c6a58de5017202dc6f68159037e1e143ab81ab199a023c8ce805e8173036c0d58ccc816f0df461181a7023244bc6f78301098a07da02bc3e107d20f6c02b8de71be637a46f88427110a115413187e725e6128a04acde70a1e01346f98de709d2053c1ee80950fba20042924095812a370c1ee803b02920eb42d885b30bae110c6d9904723020364666409587ba00ec0718227208d020e0a3814d010e0c746ea407b8346333202fc2ff1b65015e1ed83e11bd20e246f3400588121b7c1d58fbd1e3a001402f86c509c20ff403d92b9091606548618057268e02e427b80c280f73ef400286df0756017c36284e107fa192c88f85f880bf017c041807b1f7a192c36f83ab223e17e495c8ff10375017e32586df0756447c7de8e59012a4adc02f8b53110606ec01686830171017e1d5864b1f7a1b7c88f8095256e430c0028e59081207b402f807f07fa0fc47f883f7243e045c35f92f680bf0eac3258fbd0dbe447c04a92b7000a017a04ac3fb091a021a02fcf1d010e02dc04a80578c964adc861840900ae0a5c1358194800b192c36f83ab223e00141d392b903ca085c60e8f80800b09c426585490c961b7c1d5911f1f7a396420a827f07f6123421780cb010e051c095815d02ca220c8cd80050dfa2e1c1b4938104da306c5dd8c0317d2304c5d08b4304360f8402f40059cb23ef41fd864b0dbe0eac88f848d010e04ac0b280cb0812001433b920b070109fe1d58e590c961b7c88f92b703ca18ec7de82ed05d61a0c861845d06f5079603d812b03ca02e2138c64b0dbe0eac88f8fbd106e1f641fd85f88477109c03790a6824b00d40924239a32211b42748148804708e41f980ff0045047611d811c84170c140ef41179de2082c08b40198032271c4d282a91dd6271200cc2a90f4a2694161867b003225d413889ad04fe1fbc2c78f2e84ff100432a844b075e0ecc71789ba84e310542a784a3064e152c4a54019803215744d640198802195431982c5137600641d9844b0fe21ce43e1884104fe09c434342c58dda19b416d880f1e5d0aa603589a50586271c2008655058a0aa44db42c592d6164420086551c82012c93f898c856f26344b58033136e091415b8a4505a61ecc14d90e507290b0e23a89a4831b2db42188e2f031a0ccc1c79244857718f431b899b1f7a26e2021c63900850ad62c0806e855b08bc9d642a98836012a150cc2d261909962a88264851b25fc4db89ad131a12c43e8427d84562592134c1d523c508de2a98237107906360a29040820b04140c640938cc24eaa029c09300a5099e0498266826f024c09b42658126099212dc093078d026e049809a8237024c08d41e78126079a037c09300dd010e049804280cf024c03342438126108204cc093013108de0498838812b024c04a4217812612a2107c0930f4107fe04981fe841b024c23c42018126) (ReplayFast.packedGroup 6 0x2dac00f919b1b1502de9e2829081570dcc04140a9829a0b42052c28f01561d9a00ec01d033e002c14781a1015202944ba802703321dac51681751aa902ae1528b38803b02dc897802701560dcc0cc81a12336007205bc1a1189e02ac1b98199034202a40cf800b059e003466e82790606378466e8d5501ba45f43ad83491d1a056c0a98e2304163472055c2ff008d02a60d08dfa81434be4644405983de016404340298dc61c4405480c100520afc02387490646046c050800b046e3972050c1f5014102a615f8f610e52011c3a4911b0d7e18a419180870e1e010a052ca79197209d466040a3824a405a050c54b00250266314825304a2073204bc23d020d00a615f86e30dfa39740218629012e05a426581df099e00a410f83f90a6e124c37f409787f20afc3718e9b05ee05bc11a8087026620d407e85371b5a044a04ac24f03e2071c14a40919b120f22047c50902ce043c1a140538016095c7128091011e002c02984f4812714b429580e88123002c029921512e6023e013808f00161dac048856300de079c0fc4091a6ce024c047800b00a60aac04a92c30d1a1a240d8809103810256047800b00a60aac1588095036213542a58647018d025600590c30361024e0058053189d023e0059215099601bc04786f90a96009c26a812b0132114a047c00b099601bc90a80530556023c0d292c9004e4d9c048408f8016132c03783270b9e002c02984cb1262043490a817325aa0df401381b32052057404780e901321244651936706960aac04980ad03c228cc55f8ad5158e11f4548405380a6037a049c9f304820d2c1b089ed012607f4429409386c227b43718a1b0c3e0dc41a582ab139e49dc0058f79141e090c0958255014229341b5854b1e762872047c931198e064a039c073167e009c37184b7011e158c39680a8811f009c37184e30d8a12dc59f8b4709ba023c0b692e8811f009c047843924ea47cc8e4819707860dcc325891a811f416c5d4808d833a3892045c06f0b19020e0a290ed004d01a64c683551389001600289c701164b9400289c7010600cc36a8543064e25ac72a885b10a621743f98f190e7e0ae4034808d134a15644d64069880a11ec331938b0caa14f4226856b011e0564034408d810600cc72a88531e32022c79381730596220c78889b7248225d2045c549138a00144e3898d011625ac31f8355011a26b45a589a4811b4ab44ba86631349022e002903d138d0016041800512d618fc04589751cae26344d286fd049a3c440dd817303860f22045c6610c7e219c0b9898d01161a7408a861a8117441c11789ac810715244e240058a9227140418005002f0d544b54005811626b400288531c62024c7a089750306096c4d040058e0e3c14867801712d2258c968800481171ba412540838a920c9473b80b5135a4f14136407b933200644e040738dba009a02ec4ef1c120f5c708404d86d20132028c051009e36da02cc6df0129015e15e818c809315f415a404786f60df4005c00b06ee011c0248026808f002c1bb804700931e940d08048808f002c035837500b20132005c04706ea003c1bb81c50016009c3718057060e47e403986bf0dea076c47a82870512020c08540578dc60dd41bb9123201e38ec15f874905e22efc12192388017011c1ba800f06ee149c44c830700f601747428faf0e22015c42682f924ee224c44d826f0f36002c5f68da719be1d64652407ba246390c0b5405d808e149c10781cb064e0dd4007805d0a4e0dd407d826d01560aca02ec04706ee0c1c0fd8375001e0a6c155879b115a09b44b780b7014620cc32990ed0dce26b4986808d10d211fc41885b70ba61b844cb404786ea003c0e580fb06ee0a6c0af807b00ba022c0d0819f03320c9c05282a70556040c456826d12de025c419814508624eb40468d551bf638a4023847f06562fb480c8984816f09b41ba8072814b01ec0cc81a106ea0ddc0528073225e0072052c233041e01ec0cf81a106ea003c02e808b02be03ec1bb826d056640bc119809704da1b8c172809524723a7401a802d014a0fb46278a5b0322048401283d2814b173421f80a2812f04b445a8467163e269c4c38355116102561d4820525d5022e1ba81991c71017603d819903420ddc1ba808b00ba3a14763801d9aaa34746f0801d1b49022e1ba819f225e1b8c811860f0c2e01cc041c3751d0a08cc74e829900ad01ee1ba800f03320684013808321ae49dc03d405d97ee0172041c375001e009c0cc876b021501ee4a68d5480c30f244a88ab716422bfc1248aea80bf12cc29583c116f1017674282ee80b33b740ce904c80af0dd43888bbe80173a14005404d84da003a023c833053604745ea83a91aee028c5f680a48047430c6a98ba919b232840c48023004e0b3c174819f06ea26d2020c3fd12f5007e75190ea801f007c007902f004d003e00f8d11001e048c696401f803e008c02b8d4a8047003c6968109003e008c6f580fd0082011c1fc8083025d011e00f80231bd603f40238165001e34b46f691911be237a42bd83ed244e11540c384a50c8e0832020c0590082333400f81a31be101060078d2d0212007c0118deb011e010403080d901ba32546e1804d1bce10ac82d404d804637ac00f8165025a37cc3bb87bd0ee2003c696804d1b6601746f483ed01f20c646ea405d8b66))) (q (q (ReplayFast.packedGroup 6 0x2d1c8f98c7280bf002c03e8ce50791003e036806921360fbc0078023004e0fd41ea816d17ba4ba46358415039200740058073001a017c2048b0b0046003c008405f8ac234745e48e1d1c16385443f822501d6017a039c047000638cc487909c80db008c034909b07ea01f403940698af215fc712400f8396003c1fc801f2135003e00f816d18d60a5c474909b00160dcc1da800f025201d40348e390c72448c0bd81bc80d30dcc0b688e900ea38e40cd819d0282021a032c551035d018e228838b0825005e00b89ac80c302ec007404b80a60aca017c017278a26b200bc0b5002e139c017823f131a271c4b5806d220e1b540198b950cb226ea00bc98d002e02d2017d0fd079202d49c483270ffa40f44c68631166a26944dd847b0b26012c5a5832d17f9008600380b1139e18c44b5802f143a018c010402f800e25ac01786f103fe009a017c00712d602c431880c313da1c1c4298f19207a4dc44fb402181860a044f6400780c200bc03b802f00c2019404a835f00420a7c33d8327001e0034001811f0016251459784711262001c29b4065805e00840308065018601a41b58077001e000c6fd406980ca01a405540778ac603241514069805e0194061801508464f1402b4065805e018e0328026805f008432b8061005e02d45ae898d045e08fc031803300cb0c6c1b0804680c702d431a8076805f01844e3402180c20084516806310a638c452a8653045e3b5402b402180c22954329809b064a008401780c90542015a031d0cd01350186030803f01361bc40ff8a2d015e25d2030c6f100c2018c0ff80c300d1018e019835b00c501863fe86f100ca4bdc03088f52509019632b829f27120c9c31a803300c6316442d879d102a07743cf80650d0e4d040538471271202340138bed132e00c4723408d804e2692031c027016901863789389064e1bec33d831b23f207dc97b88f51912018c2598857098a0074030811f08e23ae2030c0610169015e4d68057207a2b6c0138185095e3aec0474057815a2c0402b8aa303c6026202bc027015a015c4328f2b0119015e37e8b011e822bdc05b8057148102de330871d0dca07fa04cc9ad011f02b4046d05f140101fe4a28b2f0a6e136475c40419caa25aa011c02300fe05940e785368047072c0118041099e059429b83ef001e011c03a8639013239740474075863602da020c02306e62bc426590710346067400580750082003466d8df91c4e354c6ee8ce5045223b2011c0230252011a011c1cb0996023400e8023000606d2011c19b0996008a043cb1f00d501361fe816f010d005600a804c80d300540344061802a018203dc01500f5030e00a810a8183005467c40bd802a20ca05dc015098102e600a81d2816f00541a840b5802a2712058c015143502b600a8afe8157005455b409b802a294a04ac0151659021600a836880fb00542a5404182da0102035c9910032268a02fc3871745015618d8046809710141d9890d2225011633a8448807b0fb48444031817600567ca8e41007a25ac4c68245132e190403589c700aa0c9c00a840300960d9c022803300620f2403e890506621f147a7881100be21b479789b71df226b439189ba80fb0804017405f904a49cc818935112e9012e8808e85079226dc3298a450095011601e806b138e015419389970db6263400a834b06ce00cc2ad823f135a105c7978975101a2044069828d10d60984324930d0e124abc1e48111040e17b4427820f019a09a201ece41004e0154193805f26ce4d3481183c90c1e18b4022807d06a600f42c88403010a2874142865300960ca49b5408580be011402a832726ce0f24811860f0c5a01f41a9847f256a28042588ec9031e02f203ec47f13da02b4201841d0fca1fa478c804b1e5e2ae495a8aa280bf2a444f98353008a009a02aced1004e434c1a590e907923edc7688f3300d6265c4e3865308060ada022c367001d00f64db8353141d00c620186530096312c9b54015802a02d41e44015a6ce00cc32286f90ac639040358f950db626944c689c7132e11cc200896b002a00bc04d82ab0cd63cc499789bb012a174c1fd9313016201f407989ad0bee00f492f8104803f007c02380c90062007c007800b001a139c00e81c900ea25ac12c805f033a02148e48089008a365c6938cb71a8605dc13c80dd00aa1df2042c25f1f4a31bc8cd82c1059e2e14636405f801a01d44878fa5008b4f148cd4031838a00c404281a3003a072437b8044806307240ea401f816e068c0ce81cb01560dcc00e800b0062083c00f800d00be09bc05c80bb800a152a05ccd531bba34d466d810901ba097200fc031041e02dc0d180ab06e6007400581c503920d9c03a919b003e017e02f8458803f029402d80b9096614ac7ca801f078a1bba05cc7090db217942d440b58032091a018c0b70346156c05592bf006207240e2800b010a072c193834b036e01d44bd869908e212947ca80b9016a269205cc9c90576202a05ac0b5138900c604280b70346156c0e580ab257e0dcc1a5801d001607140e48dfd006201d44bd80b91346270c05a89c08173139c6418bab003e33aa018c0b70ab600c41b9801d038a1b6c2598b6b003e08243778ead1f1100c60e58007079202dc2ad8373001607140e493c5045e2dac0208699006246b205bc1c5003a0dcc05b83670066) (ReplayFast.packedGroup 5 0xabc0058267011604cc24986890d1a0aac011812b02ba021437e81c10359008e15580530016004c004826701161a2415781330092161c347837102e2137484f8f1b05261724011801705963b92011c13d02e1004e011801300aa002c012802b01d204ec4d9809d068a0052015c0230556004c1588025012612cc273805500a6002c992802d00ca26cc04e80d5068a0224377880300c205547cc802b018a05dc084877b0ee604d2016c145002500960118013001609ca011c02300160df40128053002601540498509002a010c018838909b90096009809300160992011c013012612cc005837d004a154401140258a260c042884023804601540868167008d008e00980930966145c009809300a600c484f40138562002c87e8023004a004c0458047093e0752012c053001601bc018402380a6005c005837d055e0ac402680670262394a00fc04700120e02008c01104fa3222007c699012100260078009003e0aac029800b205600cc4ba8661055a1c744328f2b008202d2007c01f00a600bc0424009801e002200fc009003e003e001800f138d007e1e480090006003c1a58653003e005c11f836100661c744328f2b18b202d200fc55b016a18c472b89a4801f43f400492bf207a002c00186f1064e1ffc018807e8013002c00481b306e23894018805318cd0026007832706e2002c00f80231c4a00c40d2921519460024038803b004e0b3c4988e25027204b401281b9031638a46f082290e8645ac68c83e309aa3822012cd651af61d0c6c14023834a48540b180231c4a00c42658027057a21bc14b8ba717ba300407680b300962c7c6428cff1966360c137815304521eaa011c16325d1007e193800b0362008c0b18931003e0aac344868d004a313c0e04025864e002c498868f1c4a4cc403e401f803e2552011c00b0362008c193800f06e200dc01a802d058e224c01283090d76017c29b83cf1c4a24c40288fab04760174027405f801606c4007889301e20dc41ea89451c4a034c14581d707a60144027cd551bc236046dd8ca302ae086c02f4037827e002c0d88023064e003c1b8804f0c2a189430e80e5013e039c0f581c1094600dc153810312620e3482a83d517ba049c6f08d811946028c17e805102ae00ec99f404f801606c4193800f009e14dc7128931047613641ae80d10399013e00581b106e20f544a28287019e35546f08d811b76055c027821b1f56328c02fc03b03024cfa011c327001603a4011809d1dc6003c0298016804719a424881791261007e0698b2e801f38940648030800b007c011800f002e01a4005816d052e426c9748bdd07ea0ed402f80050872)) (q (ReplayFast.packedGroup 4 0x6c9c08022800f000c1b98005003a0c1c041800b000e36240128008800f000c1b98027000a066c00e830703920714041800b054a001c176801118fa0082008c3ed0013020402b4007838a007418381c9054a1b8c0058c8900220284115805b0b4e0fcc1074003817e000a000c0b5002a015c00a80170002004c00380091daa3d047d4864f0cc225d42dc803904222682004c015002e00044328f2b008200cc18d8008800f000415c89c68003005402b80b500024c344328f2b002a005c05e8019201e001a000c015002e00044e34015845e4f1400a4007800e25aa00cc0190e01007e18d801e804725ec011926a801300241e440018cf60002014c0a50791004e00983c8804b19ec1df40238bd20f2200dc6990791006636a803280130d8415f8e3b0026006c4658097224603dc1bc82f102ca072402c81f280034e241e480230cea3c0480792ad004e00040048045019e06a4792904b069600c435c80b9073e0062004d3890011008e01186f103fe00fa00cc3c9207a009c95a807b00d6030400c8b4b158d008e97293890792009c004800d053e25aa004c0091d89006e1b0802880270abc005801306e20024133808b0d1a1a240998023011601242c3801b034e05c200dc08b0092161c24d812b010a0cec110806300364e1a011c0130012) (q (ReplayFast.packedGroup 2 0xc00f80268007000c3d28076800b009c167800506e6002c001800d010600740e281c923f20c1c37a8007001237840078231116a02040548d36801300740da803d0011001e1b98003004e0d84002801d23f21bd404180070022015c0408079079d001e1b9802706c2066c00581c50392001c014801d060e) (ReplayFast.packedGroup 0 0x40138055000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28970 : (runProg 6 (evenMask 217) (s28970,get4 s28970 0) p28970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h60 h64 h78 h79 h86 h91 h95 h96 h106 h109 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s28970 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R (R (R Z5162 u60 60) u86 86) u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1874 53),Z6494,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z7803,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4008 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,Z5413,Z1155,Z1155⟩,⟨Z2047,Z6787,Z2047,Z2047⟩,(R Z2880 u64 64)⟩,⟨⟨Z384,Z4490,Z384,Z384⟩,⟨(R u91 Z1377 91),(R (R Z5815 u60 60) u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2225,Z7084,Z2225,Z2225⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨Z654,(R Z4797 u78 78),Z654,Z654⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6174,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2495,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2495,Z2495⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z5199,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,(R (R Z6566 u64 64) u128 128),Z1952,Z1952⟩,⟨(R u117 Z2747 117),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4146 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1195,Z5555,Z1195,Z1195⟩,⟨Z2076,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2076,Z2076⟩,(R u57 Z2917 57)⟩,⟨⟨Z461,(R (R Z4610 u60 60) u124 124),Z461,Z461⟩,⟨(R u96 Z1431 96),(R (R Z5866 u60 60) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2249,Z7191,Z2249,Z2249⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u79 Z738 79),(R Z4854 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1744,Z6256,Z1744,Z1744⟩,⟨Z2582,(R (R Z7556 u64 64) u128 128),Z2582,Z2582⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R (R Z5282 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1976,Z6682,Z1976,Z1976⟩,(R u53 Z2763 53)⟩,⟨⟨Z281,Z4238,Z281,Z281⟩,⟨(R u121 Z1270 121),Z5661,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2166 106),(R Z6979 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z532 79),Z4692,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1495 u95 95),Z5990,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z7306 u64 64) u128 128),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3341⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4899 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1799,Z6326,Z1799,Z1799⟩,⟨Z2648,(R (R Z7642 u64 64) u128 128),Z2648,Z2648⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3880,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1091,Z5338,Z1091,Z1091⟩,⟨Z2020,Z6736,Z2020,Z2020⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z345 4),(R (R Z4303 u60 60) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,(R (R Z5740 u60 60) u124 124),Z1319,Z1319⟩,⟨(R u106 Z2186 106),Z7038,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z4754 u78 78) u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1527 96),(R (R Z6098 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2448 u109 109),(R (R Z7422 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3390⟩,⟨⟨Z859,(R Z5086 u86 86),Z859,Z859⟩,⟨(R u4 Z1833 4),Z6394,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2690 u60 60),(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z952 91),(R (R (R Z5175 u60 60) u86 86) u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1900 117),Z6514,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z175,(R Z4030 u78 78),Z175,Z175⟩,⟨Z1162,Z5417,Z1162,Z1162⟩,⟨Z2058,Z6798,Z2058,Z2058⟩,Z2895⟩,⟨⟨(R u1 Z398 1),Z4510,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z5844 u60 60) u124 124),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2232,(R (R Z7117 u64 64) u128 128),Z2232,Z2232⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨Z660,(R Z4819 u78 78),Z660,Z660⟩,⟨(R u65 Z1689 65),Z6186,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2504 u128 128),Z7501,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z5226,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,Z6630,Z1962,Z1962⟩,⟨(R u117 Z2751 117),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z236,(R (R (R Z4177 u60 60) u86 86) u124 124),Z236,Z236⟩,⟨(R u96 Z1216 96),Z5570,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2080,(R (R Z6900 u64 64) u128 128),Z2080,Z2080⟩,(R u57 Z2922 57)⟩,⟨⟨(R u106 Z476 106),(R (R Z4662 u60 60) u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1449,(R (R Z5870 u60 60) u124 124),Z1449,Z1449⟩,⟨(R u106 Z2269 106),(R (R Z7237 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u79 Z746 79),(R Z4871 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1752 106),(R Z6282 u47 47),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2608,Z7567,Z2608,Z2608⟩,Z3545⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),Z5301,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1990,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1990,Z1990⟩,(R u117 Z2784 117)⟩,⟨⟨(R u79 Z315 79),Z4250,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5678,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2174 106),(R (R Z6991 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4699 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1499 u95 95),Z6010,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2391 106),(R Z7358 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3355⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4903 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1808,Z6342,Z1808,Z1808⟩,⟨Z2660,(R (R Z7672 u64 64) u128 128),Z2660,Z2660⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3884,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R (R Z5370 u60 60) u124 124),Z1100,Z1100⟩,⟨Z2026,(R Z6744 u46 46),Z2026,Z2026⟩,(R u117 Z2835 117)⟩,⟨⟨(R u4 Z352 4),Z4374,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,Z5748,Z1326,Z1326⟩,⟨Z2198,Z7056,Z2198,Z2198⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z4764 u78 78) u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6110,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7452 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3417⟩,⟨⟨Z885,(R Z5108 u86 86),Z885,Z885⟩,⟨(R u4 Z1838 4),Z6412,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,(R (R Z7753 u64 64) u128 128),Z2698,Z2698⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R Z5182 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1913 117),Z6538,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2738 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z187 1),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1177 u95 95),(R (R Z5529 u60 60) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2062,(R (R Z6838 u64 64) u128 128),Z2062,Z2062⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z4544 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5851 u60 60) u124 124),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2236,(R (R Z7136 u64 64) u128 128),Z2236,Z2236⟩,(R Z3206 u128 128)⟩,⟨⟨Z669,(R Z4838 u78 78),Z669,Z669⟩,⟨Z1706,Z6214,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7521 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5247,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R (R Z6650 u64 64) u128 128),Z1966,Z1966⟩,(R u53 Z2755 53)⟩,⟨⟨Z250,Z4190,Z250,Z250⟩,⟨(R u96 Z1228 96),(R (R Z5578 u60 60) u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6940,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R (R u57 Z2929 57) u61 61)⟩,⟨⟨(R Z515 u15 15),Z4676,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1470 u61 61),Z5958,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2275,(R (R Z7282 u64 64) u128 128),Z2275,Z2275⟩,(R Z3263 u95 95)⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4885 u78 78),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1777,Z6294,Z1777,Z1777⟩,⟨Z2613,Z7586,Z2613,Z2613⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5307 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2005,(R (R Z6710 u64 64) u128 128),Z2005,Z2005⟩,(R u53 Z2807 53)⟩,⟨⟨(R u79 Z322 79),Z4270,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1299,(R (R Z5702 u60 60) u124 124),Z1299,Z1299⟩,⟨(R u106 Z2178 106),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2946⟩,⟨⟨(R u4 Z557 4),(R (R Z4721 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,(R (R Z6028 u64 64) u128 128),Z1507,Z1507⟩,⟨(R u79 Z2434 79),(R (R Z7392 u46 46) u47 47),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3373⟩,⟨⟨Z811,(R Z5071 u86 86),Z811,Z811⟩,⟨Z1816,Z6350,Z1816,Z1816⟩,⟨Z2665,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2665,Z2665⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3967,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1130,(R (R Z5387 u60 60) u124 124),Z1130,Z1130⟩,⟨Z2030,Z6767,Z2030,Z2030⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z366 68),Z4406,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,(R (R Z5799 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2216,Z7066,Z2216,Z2216⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z595,(R Z4768 u78 78),Z595,Z595⟩,⟨(R u96 Z1643 96),Z6142,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2481,(R (R Z7467 u64 64) u128 128),Z2481,Z2481⟩,Z3424⟩,⟨⟨(R Z911 u86 86),(R Z5114 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1854 68),(R (R Z6446 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2713 u124 124),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R Z5189 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z6550,Z1937,Z1937⟩,⟨(R u117 Z2742 117),Z7835,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4124 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1181 u95 95),Z5538,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2068,(R (R Z6862 u64 64) u128 128),Z2068,Z2068⟩,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z430 65),Z4604,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R Z5860 u60 60) u124 124),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2240,(R (R Z7166 u64 64) u128 128),Z2240,Z2240⟩,Z3211⟩,⟨⟨(R u79 Z732 79),(R Z4847 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1735,(R (R Z6232 u64 64) u128 128),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7540,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3527⟩⟩,⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨(R u68 Z1013 68),(R (R Z5265 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R (R Z6669 u64 64) u128 128),Z1972,Z1972⟩,(R u53 Z2759 53)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4218,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1244 57),(R (R Z5585 u60 60) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),(R Z6968 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R (R Z4682 u60 60) u124 124),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1478,Z5974,Z1478,Z1478⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R Z7292 u64 64) u128 128),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3331⟩,⟨⟨Z771,(R Z4893 u78 78),Z771,Z771⟩,⟨Z1789,Z6310,Z1789,Z1789⟩,⟨Z2636,(R (R Z7622 u64 64) u128 128),Z2636,Z2636⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z5331,Z1087,Z1087⟩,⟨Z2010,Z6725,Z2010,Z2010⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z335 4),Z4294,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1309,Z5721,Z1309,Z1309⟩,⟨(R u106 Z2182 106),(R (R Z7026 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z4727 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1517,Z6054,Z1517,Z1517⟩,⟨Z2444,Z7403,Z2444,Z2444⟩,Z3384⟩,⟨⟨(R u65 Z845 65),(R Z5079 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),Z6370,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,(R (R Z7722 u64 64) u128 128),Z2672,Z2672⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3986 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,Z5401,Z1137,Z1137⟩,⟨Z2036,Z6777,Z2036,Z2036⟩,Z2857⟩,⟨⟨(R u68 Z373 68),(R (R Z4412 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1340,(R (R Z5811 u60 60) u124 124),Z1340,Z1340⟩,⟨Z2221,Z7076,Z2221,Z2221⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u79 Z637 79),(R Z4793 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6162,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2487,(R (R Z7478 u64 64) u128 128),Z2487,Z2487⟩,Z3430⟩,⟨⟨(R Z916 u86 86),(R Z5146 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1862 68),(R Z6478 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2717 u124 124),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u27 27),(R Z5163 u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6496,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2728 53),Z7806,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4014 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,Z5414,Z1156,Z1156⟩,⟨Z2052,(R Z6789 u46 46),Z2052,Z2052⟩,(R Z2881 u64 64)⟩,⟨⟨Z387,(R (R Z4501 u60 60) u124 124),Z387,Z387⟩,⟨(R u91 Z1381 91),Z5816,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2226,Z7093,Z2226,Z2226⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z655,(R Z4798 u78 78),Z655,Z655⟩,⟨(R (R u96 Z1658 96) u128 128),Z6178,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2498,(R (R Z7488 u64 64) u128 128),Z2498,Z2498⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z5205 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,(R (R Z6568 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u117 Z2748 117),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4154 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),(R (R Z5556 u60 60) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2077,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2077,Z2077⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z462 u42 42),(R (R Z4611 u60 60) u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1432 96),(R (R Z5867 u60 60) u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2264 u42 42),Z7197,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u79 Z740 79),(R Z4855 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u106 Z1746 106),Z6266,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2585,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2585,Z2585⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),Z5284,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,(R (R Z6686 u64 64) u128 128),Z1977,Z1977⟩,(R u117 Z2780 117)⟩,⟨⟨(R Z302 u15 15),(R (R Z4241 u60 60) u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1271 121),Z5662,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2167 106),Z6980,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z535 91),Z4696,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1496 u95 95),Z5992,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2385 106),(R (R Z7319 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3351⟩,⟨⟨(R Z784 u32 32),(R Z4900 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1802,Z6330,Z1802,Z1802⟩,⟨Z2649,(R (R Z7651 u64 64) u128 128),Z2649,Z2649⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3881,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1093,Z5339,Z1093,Z1093⟩,⟨Z2021,(R Z6739 u95 95),Z2021,Z2021⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z346 4),(R (R Z4304 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,Z5741,Z1320,Z1320⟩,⟨(R u106 Z2187 106),Z7042,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z4757 u78 78) u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1530 96),(R (R Z6100 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2454,(R (R Z7433 u64 64) u128 128),Z2454,Z2454⟩,Z3412⟩,⟨⟨Z864,(R Z5087 u86 86),Z864,Z864⟩,⟨(R u4 Z1834 4),(R (R Z6398 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,(R (R Z7732 u64 64) u128 128),Z2693,Z2693⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3735,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z954 91),(R Z5176 u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1903 117),Z6526,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5521,Z1165,Z1165⟩,⟨Z2059,(R Z6803 u47 47),Z2059,Z2059⟩,Z2897⟩,⟨⟨(R u65 Z415 65),Z4520,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5847 u60 60) u124 124),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2233,Z7126,Z2233,Z2233⟩,Z3203⟩,⟨⟨Z663,(R Z4822 u78 78),Z663,Z663⟩,⟨(R u65 Z1692 65),Z6190,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u128 128),Z7510,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5231,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z6634,Z1963,Z1963⟩,(R u117 Z2752 117)⟩,⟨⟨Z242,(R (R (R Z4178 u60 60) u86 86) u124 124),Z242,Z242⟩,⟨(R u96 Z1217 96),Z5573,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2081,Z6910,Z2081,Z2081⟩,(R u57 Z2926 57)⟩,⟨⟨(R u106 Z482 106),(R (R Z4664 u60 60) u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1450,Z5871,Z1450,Z1450⟩,⟨(R u106 Z2270 106),(R (R Z7247 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u79 Z749 79),(R Z4872 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1755 106),Z6286,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2609,(R Z7575 u47 47),Z2609,Z2609⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z5303,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1998 u47 47),(R (R (R Z6705 u47 47) u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u79 Z316 79),Z4257,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1279 121),(R (R Z5690 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2175 106),Z6999,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4710 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,(R Z6018 u47 47),Z1500,Z1500⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z7361 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3357⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5064 u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1813,(R (R Z6345 u64 64) u128 128),Z1813,Z1813⟩,⟨Z2661,(R (R Z7677 u64 64) u128 128),Z2661,Z2661⟩,Z3606⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3885,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,Z5371,Z1101,Z1101⟩,⟨Z2027,Z6746,Z2027,Z2027⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z353 4),Z4378,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R (R Z5750 u60 60) u124 124),Z1328,Z1328⟩,⟨(R Z2210 u47 47),(R Z7059 u95 95),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z589 68),(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1568,Z6114,Z1568,Z1568⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z7460 u64 64) u95 95) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3418⟩,⟨⟨Z888,(R Z5111 u86 86),Z888,Z888⟩,⟨(R u68 Z1848 68),Z6422,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,(R (R Z7758 u64 64) u128 128),Z2699,Z2699⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R (R (R Z5184 u60 60) u86 86) u124 124),Z966,Z966⟩,⟨(R Z1919 u109 109),Z6540,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2739 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4042 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,Z5530,Z1178,Z1178⟩,⟨Z2064,(R Z6844 u46 46),Z2064,Z2064⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z424 65),Z4546,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R (R Z5854 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2237,(R (R Z7151 u64 64) u128 128),Z2237,Z2237⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z676 u46 46),(R Z4842 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1712,(R Z6222 u47 47),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7522 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R (R Z5255 u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,Z6654,Z1968,Z1968⟩,(R u53 Z2756 53)⟩,⟨⟨Z251,Z4192,Z251,Z251⟩,⟨(R Z1231 u86 86),(R (R Z5581 u60 60) u124 124),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4678,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1471 u61 61),Z5962,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u106 Z2279 106),(R (R Z7286 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3319⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R (R Z4886 u60 60) u78 78) u124 124),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1782,Z6298,Z1782,Z1782⟩,⟨Z2623,(R (R Z7596 u64 64) u128 128),Z2623,Z2623⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5310 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2007,(R (R Z6712 u64 64) u128 128),Z2007,Z2007⟩,(R u53 Z2808 53)⟩,⟨⟨(R u79 Z327 79),Z4278,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1300,(R (R Z5705 u60 60) u124 124),Z1300,Z1300⟩,⟨(R u106 Z2179 106),(R (R Z7015 u64 64) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z4722 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1508,Z6030,Z1508,Z1508⟩,⟨Z2435,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2435,Z2435⟩,Z3375⟩,⟨⟨(R u1 Z814 1),(R Z5072 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z6354,Z1817,Z1817⟩,⟨Z2666,(R (R Z7687 u64 64) u128 128),Z2666,Z2666⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3978 u78 78) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1132,Z5388,Z1132,Z1132⟩,⟨Z2032,(R Z6770 u95 95),Z2032,Z2032⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z367 68),Z4407,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,(R (R Z5804 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2217,(R (R Z7067 u64 64) u128 128),Z2217,Z2217⟩,(R u121 Z3039 121)⟩,⟨⟨Z599,(R Z4773 u78 78),Z599,Z599⟩,⟨(R u96 Z1644 96),Z6146,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2482,(R (R Z7473 u64 64) u128 128),Z2482,Z2482⟩,Z3425⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5135 u60 60) u86 86) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1857 68),Z6450,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2714 u124 124),(R (R Z7768 u64 64) u128 128),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5190 u60 60) u86 86) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1945 u46 46),Z6552,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2743 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4126 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R (R Z5539 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2070,(R (R Z6868 u64 64) u128 128),Z2070,Z2070⟩,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z431 65),Z4606,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5861 u60 60) u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2241,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2241,Z2241⟩,Z3229⟩,⟨⟨(R u79 Z733 79),(R Z4848 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1736 u42 42),Z6234,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7541,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3808,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5266,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,(R (R Z6670 u64 64) u128 128),Z1973,Z1973⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z277 u86 86),Z4220,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1245 57),Z5586,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),Z6969,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z526 79),(R (R Z4683 u60 60) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1479,Z5978,Z1479,Z1479⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z7298 u95 95),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3333⟩,⟨⟨Z773,(R (R (R Z4895 u60 60) u78 78) u124 124),Z773,Z773⟩,⟨Z1790,Z6312,Z1790,Z1790⟩,⟨Z2639,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2639,Z2639⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3877,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1088,Z5333,Z1088,Z1088⟩,⟨Z2011,(R (R Z6730 u64 64) u128 128),Z2011,Z2011⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z339 4),Z4298,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1310,(R (R Z5722 u60 60) u124 124),Z1310,Z1310⟩,⟨(R u106 Z2183 106),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u4 Z566 4),Z4730,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1518,Z6062,Z1518,Z1518⟩,⟨(R u79 Z2445 79),(R Z7407 u46 46),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3385⟩,⟨⟨(R u65 Z849 65),(R Z5081 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z6374,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2673,(R (R Z7726 u64 64) u128 128),Z2673,Z2673⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3988 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R (R Z5405 u60 60) u124 124),Z1146,Z1146⟩,⟨Z2038,(R (R Z6778 u64 64) u128 128),Z2038,Z2038⟩,Z2859⟩,⟨⟨(R u68 Z377 68),Z4414,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1369 91),Z5812,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2222,Z7077,Z2222,Z2222⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z639 79),(R Z4794 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z6166 u64 64) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2489,(R (R Z7482 u64 64) u128 128),Z2489,Z2489⟩,Z3445⟩,⟨⟨Z917,(R Z5147 u86 86),Z917,Z917⟩,⟨(R u68 Z1863 68),Z6486,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2718 u124 124),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z945 91),(R Z5164 u86 86),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6506,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2729 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4023 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R (R Z5415 u60 60) u124 124),Z1158,Z1158⟩,⟨Z2055,(R (R Z6792 u64 64) u128 128),Z2055,Z2055⟩,Z2882⟩,⟨⟨(R u1 Z389 1),(R (R Z4502 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1387 91),Z5839,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2228,(R (R Z7094 u64 64) u128 128),Z2228,Z2228⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨Z657,(R Z4814 u78 78),Z657,Z657⟩,⟨Z1659,Z6182,Z1659,Z1659⟩,⟨(R Z2501 u128 128),Z7499,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5207,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,(R (R Z6626 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u117 Z2749 117),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,(R Z4166 u86 86),Z225,Z225⟩,⟨(R Z1207 u32 32),Z5557,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2078,(R (R Z6883 u64 64) u128 128),Z2078,Z2078⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z464 u42 42),(R (R Z4612 u60 60) u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1447,Z5868,Z1447,Z1447⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7201 u64 64) u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1749 106),Z6270,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2602,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2602,Z2602⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3829,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5295 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1981,(R (R Z6688 u64 64) u128 128),Z1981,Z1981⟩,(R u117 Z2781 117)⟩,⟨⟨(R Z303 u15 15),(R (R Z4242 u60 60) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5676,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2169 106),(R (R Z6981 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4697 u60 60) u124 124),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1497 u95 95),Z6002,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2386 106),(R (R Z7342 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3352⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1803,(R Z6334 u46 46),Z1803,Z1803⟩,⟨Z2658,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2658,Z2658⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3882,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1097,(R (R Z5360 u60 60) u124 124),Z1097,Z1097⟩,⟨Z2024,Z6740,Z2024,Z2024⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z347 4),Z4306,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,(R (R Z5744 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u106 Z2188 106),Z7048,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z2999⟩,⟨⟨(R u68 Z583 68),(R (R Z4761 u78 78) u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1533,Z6102,Z1533,Z1533⟩,⟨Z2472,(R (R Z7443 u64 64) u128 128),Z2472,Z2472⟩,Z3413⟩,⟨⟨Z875,(R Z5104 u86 86),Z875,Z875⟩,⟨(R u4 Z1836 4),(R (R Z6400 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2695,(R (R (R Z7740 u64 64) u95 95) u128 128),Z2695,Z2695⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z956,(R Z5179 u86 86),Z956,Z956⟩,⟨(R u117 Z1907 117),(R (R Z6530 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7817 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1174,Z5525,Z1174,Z1174⟩,⟨Z2060,(R (R Z6805 u64 64) u128 128),Z2060,Z2060⟩,Z2901⟩,⟨⟨(R u65 Z418 65),(R (R Z4541 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1391 91),Z5848,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2234,(R (R Z7127 u64 64) u128 128),Z2234,Z2234⟩,Z3204⟩,⟨⟨Z664,(R (R (R Z4823 u60 60) u78 78) u124 124),Z664,Z664⟩,⟨(R u65 Z1698 65),Z6206,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R Z5232 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1964,(R Z6642 u47 47),Z1964,Z1964⟩,Z2753⟩,⟨⟨Z248,(R Z4186 u86 86),Z248,Z248⟩,⟨Z1218,(R (R Z5574 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2082,(R (R Z6916 u64 64) u128 128),Z2082,Z2082⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z487 u78 78),Z4670,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1455,(R (R Z5872 u60 60) u124 124),Z1455,Z1455⟩,⟨(R u106 Z2272 106),(R (R Z7256 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R (R Z4873 u60 60) u78 78) u124 124),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1761,(R (R Z6290 u64 64) u128 128),Z1761,Z1761⟩,⟨Z2610,Z7576,Z2610,Z2610⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5304 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2001 u47 47),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2787 117)⟩,⟨⟨Z317,Z4258,Z317,Z317⟩,⟨(R u121 Z1280 121),(R (R Z5695 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2176 106),(R (R Z7000 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z4712 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,Z6022,Z1505,Z1505⟩,⟨Z2432,(R (R Z7387 u64 64) u128 128),Z2432,Z2432⟩,Z3359⟩,⟨⟨(R u96 Z803 96),(R Z5069 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1814,(R (R Z6346 u64 64) u128 128),Z1814,Z1814⟩,⟨Z2662,(R (R Z7681 u64 64) u128 128),Z2662,Z2662⟩,Z3610⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3886,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1102,Z5372,Z1102,Z1102⟩,⟨Z2028,(R (R Z6747 u64 64) u128 128),Z2028,Z2028⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z361 68),Z4398,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,(R (R Z5751 u60 60) u124 124),Z1331,Z1331⟩,⟨(R Z2212 u47 47),Z7062,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z590 68),(R (R Z4766 u78 78) u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z6126,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7462,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3420⟩,⟨⟨Z899,(R (R (R Z5112 u60 60) u86 86) u124 124),Z899,Z899⟩,⟨(R u68 Z1851 68),Z6426,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,(R (R Z7762 u64 64) u128 128),Z2704,Z2704⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R (R Z5187 u60 60) u86 86) u124 124),Z970,Z970⟩,⟨Z1924,Z6542,Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4046 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1179 u95 95),Z5533,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2065,(R (R Z6847 u64 64) u128 128),Z2065,Z2065⟩,Z2908⟩,⟨⟨(R u65 Z427 65),Z4550,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5857 u60 60) u124 124),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2238,(R (R Z7157 u64 64) u128 128),Z2238,Z2238⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z677 u46 46),(R Z4843 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1724,Z6226,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7530 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z5256,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,(R Z6662 u47 47),Z1970,Z1970⟩,(R u53 Z2757 53)⟩,⟨⟨Z254,Z4198,Z254,Z254⟩,⟨Z1235,Z5583,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6957,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4680,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1472 u61 61),Z5966,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u106 Z2281 106),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3321⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4887 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1787,Z6302,Z1787,Z1787⟩,⟨Z2634,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2634,Z2634⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z5311 u60 60) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2008,Z6716,Z2008,Z2008⟩,(R u53 Z2809 53)⟩,⟨⟨Z330,Z4286,Z330,Z330⟩,⟨Z1302,(R (R Z5706 u60 60) u124 124),Z1302,Z1302⟩,⟨(R u106 Z2180 106),(R (R Z7021 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z4725 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,Z6038,Z1509,Z1509⟩,⟨(R u79 Z2436 79),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3376⟩,⟨⟨(R u65 Z840 65),(R Z5074 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6358,Z1818,Z1818⟩,⟨Z2667,(R (R Z7696 u64 64) u128 128),Z2667,Z2667⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3982 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,Z5389,Z1134,Z1134⟩,⟨Z2033,Z6773,Z2033,Z2033⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z371 68),(R (R Z4409 u60 60) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,Z5805,Z1338,Z1338⟩,⟨Z2219,Z7071,Z2219,Z2219⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u45 Z609 45),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u96 Z1646 96),Z6150,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2484,Z7474,Z2484,Z2484⟩,Z3427⟩,⟨⟨Z914,(R Z5137 u86 86),Z914,Z914⟩,⟨(R u68 Z1859 68),Z6466,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,(R (R (R Z7786 u64 64) u95 95) u128 128),Z2715,Z2715⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5191 u60 60) u86 86) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1948 u46 46),(R Z6558 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2744 117),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4134 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1183,Z5540,Z1183,Z1183⟩,⟨Z2072,(R (R Z6873 u64 64) u128 128),Z2072,Z2072⟩,(R u57 Z2914 57)⟩,⟨⟨Z436,Z4608,Z436,Z436⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5862,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2242,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2242,Z2242⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u79 Z735 79),(R Z4852 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1738 u42 42),Z6250,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2560,(R (R Z7545 u64 64) u128 128),Z2560,Z2560⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z5267,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,(R (R Z6672 u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2761 53)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4228,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5654,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2163 106),(R (R Z6970 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z529 91),Z4686,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1481,Z5982,Z1481,Z1481⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z7301,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3335⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4896 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1796,(R Z6314 u95 95),Z1796,Z1796⟩,⟨Z2646,(R (R Z7632 u64 64) u128 128),Z2646,Z2646⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3878,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1089,Z5336,Z1089,Z1089⟩,⟨Z2012,Z6733,Z2012,Z2012⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z340 4),(R (R Z4301 u60 60) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1313,Z5724,Z1313,Z1313⟩,⟨(R u106 Z2184 106),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z574 68),Z4732,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1519,Z6078,Z1519,Z1519⟩,⟨(R u79 Z2446 79),(R Z7408 u47 47),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3386⟩,⟨⟨(R u65 Z851 65),(R Z5084 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),Z6378,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2678,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2678,Z2678⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3994 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R (R Z5409 u60 60) u124 124),Z1151,Z1151⟩,⟨Z2040,Z6781,Z2040,Z2040⟩,Z2871⟩,⟨⟨(R u68 Z378 68),Z4416,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1370 91),Z5813,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2223,(R Z7078 u46 46),Z2223,Z2223⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4795 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z6168 u64 64) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2491,(R (R Z7483 u46 46) u47 47),Z2491,Z2491⟩,Z3446⟩,⟨⟨(R Z938 u27 27),(R Z5160 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1864 68),(R (R Z6490 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z948 91),(R Z5174 u86 86),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6510,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2731 53),Z7810,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4026 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R (R Z5416 u60 60) u124 124),Z1161,Z1161⟩,⟨Z2057,Z6796,Z2057,Z2057⟩,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4503 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5840 u60 60) u124 124),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2230,(R (R Z7106 u64 64) u128 128),Z2230,Z2230⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z658,(R Z4815 u78 78),Z658,Z658⟩,⟨(R u1 Z1663 1),Z6184,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),(R (R Z7500 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5224,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,(R (R Z6628 u64 64) u128 128),Z1961,Z1961⟩,⟨(R u117 Z2750 117),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z228,(R Z4174 u86 86),Z228,Z228⟩,⟨(R u96 Z1213 96),(R (R Z5569 u60 60) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2079,Z6899,Z2079,Z2079⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z466 u42 42),Z4618,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1448,(R (R Z5869 u60 60) u124 124),Z1448,Z1448⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z7214 u64 64) u128 128),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3254⟩,⟨⟨(R u79 Z744 79),(R Z4857 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1750,Z6274,Z1750,Z1750⟩,⟨Z2607,(R (R Z7566 u64 64) u128 128),Z2607,Z2607⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3830,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5300 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1984,Z1984⟩,(R u117 Z2782 117)⟩,⟨⟨Z304,Z4246,Z304,Z304⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5677 u60 60) u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2173 106),Z6990,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2941 121)⟩,⟨⟨Z546,(R (R Z4698 u60 60) u124 124),Z546,Z546⟩,⟨Z1498,Z6006,Z1498,Z1498⟩,⟨Z2388,(R (R Z7352 u64 64) u128 128),Z2388,Z2388⟩,Z3353⟩,⟨⟨(R u79 Z791 79),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1805,(R Z6338 u47 47),Z1805,Z1805⟩,⟨Z2659,(R (R Z7666 u64 64) u128 128),Z2659,Z2659⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3883,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,Z5369,Z1098,Z1098⟩,⟨Z2025,Z6742,Z2025,Z2025⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z351 4),Z4310,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,(R (R Z5747 u60 60) u124 124),Z1325,Z1325⟩,⟨Z2189,(R (R Z7052 u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z586 68),(R (R Z4763 u78 78) u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1539 96),Z6106,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7449 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3415⟩,⟨⟨Z882,(R Z5106 u86 86),Z882,Z882⟩,⟨(R u4 Z1837 4),Z6410,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2696,(R (R Z7747 u64 64) u128 128),Z2696,Z2696⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5180 u60 60) u86 86) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1909 117),(R (R Z6532 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1176 u95 95),Z5528,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2061,(R (R Z6828 u64 64) u128 128),Z2061,Z2061⟩,Z2904⟩,⟨⟨(R u65 Z421 65),(R (R Z4542 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5850 u60 60) u124 124),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2235,(R Z7133 u46 46),Z2235,Z2235⟩,(R Z3205 u128 128)⟩,⟨⟨Z666,(R Z4825 u78 78),Z666,Z666⟩,⟨(R u65 Z1700 65),Z6210,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z7520,Z2507,Z2507⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z5233,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1965,Z6646,Z1965,Z1965⟩,(R u53 Z2754 53)⟩,⟨⟨Z249,(R Z4188 u86 86),Z249,Z249⟩,⟨(R u96 Z1226 96),Z5575,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2083,Z6934,Z2083,Z2083⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4674,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1469 u61 61),Z5954,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2273,(R (R Z7271 u64 64) u128 128),Z2273,Z2273⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4874 u78 78),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1765,(R (R Z6292 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2611,(R (R Z7577 u64 64) u128 128),Z2611,Z2611⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z5305,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2003 u47 47),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2806⟩,⟨⟨(R u79 Z321 79),Z4266,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1288,(R (R Z5699 u60 60) u124 124),Z1288,Z1288⟩,⟨(R u106 Z2177 106),(R Z7007 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z555 4),Z4718,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1506,(R (R Z6026 u64 64) u128 128),Z1506,Z1506⟩,⟨Z2433,(R (R Z7391 u64 64) u128 128),Z2433,Z2433⟩,Z3372⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5070 u60 60) u86 86) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1815,(R (R Z6348 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2663,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2663,Z2663⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3907,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,Z5385,Z1129,Z1129⟩,⟨Z2029,(R (R Z6763 u64 64) u128 128),Z2029,Z2029⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z365 68),Z4405,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1335,Z5752,Z1335,Z1335⟩,⟨(R Z2215 u47 47),(R Z7064 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z592 68),(R (R Z4767 u78 78) u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z6130,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7463,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3422⟩,⟨⟨Z905,(R Z5113 u86 86),Z905,Z905⟩,⟨(R u68 Z1853 68),Z6442,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2705,Z2705⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z5188 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,Z6546,Z1931,Z1931⟩,⟨(R u117 Z2741 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4122 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1180 u95 95),Z5535,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2066,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2066,Z2066⟩,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z428 65),Z4552,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5858,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2239,(R (R Z7162 u64 64) u128 128),Z2239,Z2239⟩,Z3209⟩,⟨⟨(R Z678 u46 46),(R (R (R Z4846 u60 60) u78 78) u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1734 u42 42),(R (R Z6230 u64 64) u128 128),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z5264,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,Z6666,Z1971,Z1971⟩,(R u53 Z2758 53)⟩,⟨⟨Z258,Z4206,Z258,Z258⟩,⟨(R u57 Z1242 57),(R (R Z5584 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u79 Z520 79),(R (R Z4681 u60 60) u124 124),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R Z1473 u61 61),Z5970,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2293 u124 124),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3323⟩,⟨⟨Z758,(R (R (R Z4891 u60 60) u78 78) u124 124),Z758,Z758⟩,⟨Z1788,Z6306,Z1788,Z1788⟩,⟨Z2635,(R (R Z7617 u64 64) u128 128),Z2635,Z2635⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,Z5312,Z1082,Z1082⟩,⟨Z2009,Z6719,Z2009,Z2009⟩,(R u53 Z2810 53)⟩,⟨⟨Z334,Z4290,Z334,Z334⟩,⟨Z1305,Z5707,Z1305,Z1305⟩,⟨(R u106 Z2181 106),Z7022,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4726 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1510,Z6046,Z1510,Z1510⟩,⟨(R u79 Z2437 79),(R (R Z7397 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3382⟩,⟨⟨(R u65 Z843 65),(R Z5077 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),Z6362,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2670,(R (R Z7717 u64 64) u128 128),Z2670,Z2670⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3984 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z5400 u60 60) u124 124),Z1135,Z1135⟩,⟨Z2035,(R Z6775 u46 46),Z2035,Z2035⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z372 68),(R (R Z4410 u60 60) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,(R (R Z5808 u60 60) u124 124),Z1339,Z1339⟩,⟨Z2220,(R Z7073 u95 95),Z2220,Z2220⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z620 u15 15),(R Z4788 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1649 96),(R Z6158 u47 47),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2485,(R Z7475 u46 46),Z2485,Z2485⟩,Z3428⟩,⟨⟨(R Z915 u86 86),(R (R (R Z5145 u60 60) u86 86) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1860 68),Z6470,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2716 u124 124),(R (R (R Z7790 u64 64) u95 95) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z5192 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1949 u46 46),Z6562,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4142 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1186,Z5541,Z1186,Z1186⟩,⟨Z2073,(R (R Z6878 u46 46) u47 47),Z2073,Z2073⟩,(R u57 Z2916 57)⟩,⟨⟨Z440,(R (R Z4609 u60 60) u124 124),Z440,Z440⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5863 u60 60) u124 124),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2247,(R (R Z7172 u64 64) u128 128),Z2247,Z2247⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u79 Z736 79),(R Z4853 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u106 Z1743 106),Z6254,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2576,(R Z7554 u47 47),Z2576,Z2576⟩,Z3533⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,Z5281,Z1018,Z1018⟩,⟨Z1975,(R Z6678 u47 47),Z1975,Z1975⟩,(R u53 Z2762 53)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4230,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1268 121),(R (R Z5660 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2164 106),Z6976,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4690,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1490,Z5986,Z1490,Z1490⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R Z7303 u46 46),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3337⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4898 u60 60) u78 78) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1797,Z6322,Z1797,Z1797⟩,⟨Z2647,Z7641,Z2647,Z2647⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3879,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1090,(R (R Z5337 u60 60) u124 124),Z1090,Z1090⟩,⟨Z2013,Z6734,Z2013,Z2013⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z341 4),(R (R Z4302 u60 60) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1314,(R (R Z5735 u60 60) u124 124),Z1314,Z1314⟩,⟨(R u106 Z2185 106),(R (R Z7036 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z4752 u78 78) u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1520,Z6094,Z1520,Z1520⟩,⟨(R u79 Z2447 79),(R (R Z7410 u64 64) u128 128),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3388⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5085 u60 60) u86 86) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1831 4),Z6382,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2679,(R Z7730 u47 47),Z2679,Z2679⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4002 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1152,(R (R Z5412 u60 60) u124 124),Z1152,Z1152⟩,⟨Z2044,(R Z6784 u95 95),Z2044,Z2044⟩,Z2878⟩,⟨⟨(R u68 Z379 68),Z4478,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1375 91),(R (R Z5814 u60 60) u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,(R (R Z7081 u64 64) u128 128),Z2224,Z2224⟩,Z3158⟩,⟨⟨Z653,(R (R (R Z4796 u60 60) u78 78) u124 124),Z653,Z653⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6170,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2493,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2493,Z2493⟩,Z3451⟩,⟨⟨Z940,(R Z5161 u86 86),Z940,Z940⟩,⟨Z1871,(R (R Z6492 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R (R Z7802 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28970 ok28970)
