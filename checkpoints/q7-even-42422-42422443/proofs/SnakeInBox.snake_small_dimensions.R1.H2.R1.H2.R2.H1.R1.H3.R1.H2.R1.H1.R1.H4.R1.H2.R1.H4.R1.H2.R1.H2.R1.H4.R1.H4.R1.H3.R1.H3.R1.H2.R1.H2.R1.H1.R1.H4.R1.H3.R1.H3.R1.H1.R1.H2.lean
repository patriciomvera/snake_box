import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s35469 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 972865486348484640) (lf 90117)) (node (lf 1026913085091496068) (lf 1135033558861054054) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906611397) (lf 9371981937213971415130) (lf 15906611397) (lf 15906611397)) (node (lf 8389501029) (lf 8560145011103226118156) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 3416479) (lf 7969822198936891752496) (lf 13624270987)) (node (lf 855780697633505422) (lf 1080983764853276716) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122610110882003) (lf 138003608666132) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 5682272796012252938260) (lf 2056419) (lf 2056419))) (node (node (lf 118207768879251) (lf 1135006071070359604) (lf 140752388030520) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 1008908583326974010) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 140752723410980) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1153042460818767892) (lf 2072701) (lf 2072701))) (node (node (lf 14832607393) (lf 981902375437156438) (lf 122060555386960) (lf 14832607393)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1022438074980466758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 972880883940524058) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3277145) (lf 1153012775078117412) (lf 1597587)) (node (lf 1384489) (lf 1144052852273938439) (lf 1384489) (lf 1384489)) (node (lf 122609439695047) (lf 9371981942711529554020) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175194343) (lf 846759202847375374) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 98964972404780) (lf 8560145030894435418160) (lf 13892722831)) (node (lf 3959857203) (lf 1144046255204073516) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 124809469149206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007221) (lf 7305631310497920057364) (lf 2007221) (lf 2007221))) (node (node (lf 5972959257) (lf 131953610236016) (lf 17181409360) (lf 5972959257)) (node (lf 833265998702641304) (lf 1026938374999277654) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14967038159) (lf 124807187660848) (lf 14967038159) (lf 14967038159)) (node (lf 1720444884832141422) (lf 999890386807996438) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12819112087) (lf 1026940570734198874) (lf 12819112087) (lf 12819112087)) (node (lf 127007083520195) (lf 8855401038958056620110) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454227529) (lf 1130524467245318232) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211553) (lf 1153042461221421082) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1171591) (lf 3424613) (lf 1044938478649671716) (lf 1171591)) (node (lf 12416524453) (lf 123157516910636) (lf 12416524453) (lf 12416524453)) (node (lf 12396644407632502259728) (lf 124803965648908) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13577312604388730732592) (lf 7305658328797149446158) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731956877) (lf 125351036813319) (lf 140749300170800) (lf 9731956877)) (node (lf 31339638464533) (lf 9371783757939645825076) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272265) (lf 1022407286104293408) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 792714903646765076) (lf 16577781943) (lf 16577781943))) (node (node (lf 1270046982567772170) (lf 1026922978548154426) (lf 972881979022901310) (lf 1270046982567772170)) (node (lf 9224218816401005428890) (lf 1035953270835429476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490593) (lf 124806918438968) (lf 141302345490593) (lf 141302345490593)) (node (lf 17249067233) (lf 140750106050582) (lf 17249067233) (lf 17249067233))) (node (node (lf 999887088542466190) (lf 1035951066443415557) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047028807) (lf 8855473096552094679118) (lf 7047028807) (lf 7047028807)) (node (lf 16175145129) (lf 5903597691702104670220) (lf 16175145129) (lf 16175145129)) (node (lf 3506477) (lf 7969786161343779700768) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253521) (lf 3408241) (lf 8560081975002093977638) (lf 1253521)) (node (lf 11068532859376786292748) (lf 1008919572671741996) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6241853461) (lf 1130522263255973902) (lf 6241853461) (lf 6241853461)) (node (lf 958515) (lf 8117423154432903200782) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 100067638812724) (lf 8117423177522647384120) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 9371927873127721943092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 1044959918857977888) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 15638143161) (lf 140750106034196) (lf 15638143161) (lf 15638143161))) (node (node (lf 14698373275) (lf 981897977524863054) (lf 990899676335702084) (lf 14698373275)) (node (lf 17114325175) (lf 9298086856935755857978) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 17181925564) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1153049058022850582) (lf 3178761) (lf 3178761))) (node (node (lf 87650737709102135901454371) (lf 1035953267681312868) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6107553867) (lf 9371972927815693402198) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 720652911562194956) (lf 1941707) (lf 1941707)) (node (lf 3375425) (lf 1044938478381236256) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 140748226428960) (lf 548875)) (node (lf 1368103) (lf 1144040758115811430) (lf 1368103) (lf 1368103)) (node (lf 129757137682628) (lf 8486529217773582450784) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980517101) (lf 140746884251660) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 3539325) (lf 1153022671488221232) (lf 1155085)) (node (lf 1071961176731336846) (lf 1035951066443415596) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 135804653084887) (lf 1022405086409916438) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 675621313334919188) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 113261912563790) (lf 990896384243367998) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 1135009372893577274) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321435) (lf 124807187578918) (lf 15101321435) (lf 15101321435)) (node (lf 1711436586065690716) (lf 846764700942467094) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14832607373) (lf 1026938371845161046) (lf 140753058463824) (lf 14832607373)) (node (lf 8338874188302428700867) (lf 8486529196882861523002) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 140752723689542) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 8117423161029972967450) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3440987) (lf 7969786163542802956324) (lf 172037)) (node (lf 7046766631) (lf 927840484519739436) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998051014) (lf 9298240003512342544486) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718439) (lf 8117261024846317568014) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695887) (lf 102263641554988) (lf 8117450194722365145136) (lf 1695887)) (node (lf 12282405043) (lf 1026920782679015476) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1022405086678351898) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8560009907512451268628) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 138550680002684) (lf 122060556173404) (lf 12416393367)) (node (lf 32439015923739) (lf 1144031965311123542) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 96763667677232) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 792716003158392854) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966841505) (lf 1080983766262743130) (lf 14966841505) (lf 14966841505)) (node (lf 127007486173379) (lf 8412697195586731589710) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282160193960214593576) (lf 1130531064315183192) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359011) (lf 846766900636844064) (lf 3359011) (lf 3359011)))) (node (node (node (lf 335889) (lf 3359079) (lf 8117423166527531106340) (lf 335889)) (node (lf 15637881001) (lf 138550679928876) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 140752723214348) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 8117360104038119899150) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11879587985) (lf 126450682658823) (lf 999920075367219248) (lf 11879587985)) (node (lf 11363716797751741415444) (lf 8486430114392524308532) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12765696388745191374922) (lf 1022418281220735008) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17249001657) (lf 7010591491709087449108) (lf 17249001657) (lf 17249001657))) (node (node (lf 1269907) (lf 1080966174076698682) (lf 140750239694910) (lf 1269907)) (node (lf 16980091067) (lf 1080990366620844134) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764448) (lf 140752723574840) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952545) (lf 1153025968278323222) (lf 17248952545) (lf 17248952545))) (node (node (lf 999903581216882830) (lf 1080987064931844192) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5973352521) (lf 9372026966613175435342) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 1152999579327774732) (lf 893003) (lf 893003)) (node (lf 3473717) (lf 1153018272367902752) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646745) (lf 3539313) (lf 103365233737766) (lf 1646745)) (node (lf 11879669903) (lf 1135020364117164076) (lf 11879669903) (lf 11879669903)) (node (lf 12544200349672228290580) (lf 140752723230734) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 811059) (lf 8117459183229922230286) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 963869285364187188) (lf 8117450199120411656248) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 9298167918430513791028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 1022408385884373028) (lf 1810525) (lf 1810525)) (node (lf 1108019664322756792) (lf 999903580813508628) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14832378011) (lf 1026933973798649934) (lf 8560280149878373056580) (lf 14832378011)) (node (lf 4228325409) (lf 8412679170193105797178) (lf 4228325409) (lf 4228325409)) (node (lf 107598382910851810972958756) (lf 140754334236734) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293449) (lf 720660608143589402) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 1135032459349426276) (lf 12013854883) (lf 12013854883)) (node (lf 1695947) (lf 9372026971011221946454) (lf 1695947) (lf 1695947)) (node (lf 1958091) (lf 7969786150348663422988) (lf 1958091) (lf 1958091)) (node (lf 3547567) (lf 8117423164328507850784) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 999920074293477408) (lf 1335429)) (node (lf 11342766243) (lf 1135039056419192944) (lf 11342766243) (lf 11342766243)) (node (lf 1062970471896088716) (lf 8855473106447699329120) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2072813) (lf 1153049057351761932) (lf 2072813) (lf 2072813))) (node (node (lf 1155211) (lf 3441023) (lf 103365904826416) (lf 1155211)) (node (lf 3288702993) (lf 1035953265466703916) (lf 3288702993) (lf 3288702993)) (node (lf 122609976631495) (lf 1022413882503069718) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 5903651739295679725588) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 119858981978117) (lf 972885284268736580) (lf 1677910037)) (node (lf 3825639449) (lf 1008919578443251790) (lf 3825639449) (lf 3825639449)) (node (lf 15101321423) (lf 137999850012710) (lf 15101321423) (lf 15101321423)) (node (lf 141304224522429) (lf 8117288050842128351254) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282853200012) (lf 1135024762768031830) (lf 140752388292696) (lf 990895282853200012)) (node (lf 11953940559313576148996) (lf 8855473085556978401338) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 124809334456400) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277079) (lf 8117459189826991996954) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3318163) (lf 846777896021721124) (lf 1220741)) (node (lf 3825606697) (lf 1026919677798285356) (lf 3825606697) (lf 3825606697)) (node (lf 1071978770998018190) (lf 1022395190134030348) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2089199) (lf 720654011073822734) (lf 2089199) (lf 2089199))) (node (node (lf 3288473615) (lf 117656804573228) (lf 8117459201921619902512) (lf 3288473615)) (node (lf 12550856883) (lf 7600896326860307644468) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 1022425977399590938) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089207) (lf 7010501419716539875348) (lf 2089207) (lf 2089207))) (node (node (lf 14563877013) (lf 139650191572999) (lf 882809985938522174) (lf 14563877013)) (node (lf 11585104749883086422042) (lf 1080983769551077466) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287299617) (lf 1044959919931719728) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445881521099734106334) (lf 828744800177422358) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819062927) (lf 1135026961187028999) (lf 12819062927) (lf 12819062927)) (node (lf 8486430125394151096454) (lf 9371927887421373104206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 1044959922884509788) (lf 15638257865) (lf 15638257865)) (node (lf 3227941) (lf 6789149504627947126816) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187975) (lf 3211625) (lf 1153030367264423972) (lf 1187975)) (node (lf 1400995) (lf 981886979388424236) (lf 1400995) (lf 1400995)) (node (lf 14698602707) (lf 1130491476929937422) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837160) (lf 8117396132835138928654) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1812111379) (lf 131950455947308) (lf 1153049059767681072) (lf 1812111379)) (node (lf 103915996995733) (lf 8855401024664405458996) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696388194831515674) (lf 1130511269347491872) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248985305) (lf 999900282278576148) (lf 17248985305) (lf 17248985305))) (node (node (lf 12550627475) (lf 1135009369000722439) (lf 999920076306743358) (lf 12550627475)) (node (lf 8523341883) (lf 1144046258962284656) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 124807858847814) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 8560181045397803286550) (lf 3195139) (lf 3195139))) (node (node (lf 1297089471455625232) (lf 1135030260460388448) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270279) (lf 8855419057754612645974) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 846758103201513484) (lf 909355) (lf 909355)) (node (lf 3309881) (lf 8117396142730743578656) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1812045835) (lf 3473779) (lf 1153025969352065062) (lf 1812045835)) (node (lf 12819243151) (lf 1026938369496236076) (lf 12819243151) (lf 12819243151)) (node (lf 12544308438262711091220) (lf 1022407285298987028) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2056437) (lf 122055320797198) (lf 2056437) (lf 2056437))) (node (node (lf 10182836929063844724740) (lf 1026919677798285319) (lf 990893079265935416) (lf 10182836929063844724740)) (node (lf 105015777091735) (lf 9298194940028278063156) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389402717) (lf 138001327095844) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 8117450179329202356244) (lf 1024123) (lf 1024123))) (node (node (lf 12684845197) (lf 1080977169327194190) (lf 999917877820325958) (lf 12684845197)) (node (lf 175926021652512) (lf 9371909862027747311674) (lf 175926021652512) (lf 175926021652512)) (node (lf 134705543946405) (lf 1022435875822960708) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244301) (lf 1153009475872096282) (lf 3244301) (lf 3244301))) (node (node (lf 24741763391523) (lf 1144039658604183652) (lf 24741763391523) (lf 24741763391523)) (node (lf 13893198019) (lf 8855446081551400173658) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 855787292689154060) (lf 2056395) (lf 2056395)) (node (lf 3342661) (lf 7305793446681575456800) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 140752387833888) (lf 1597575)) (node (lf 15503515811) (lf 1144046255204073479) (lf 15503515811) (lf 15503515811)) (node (lf 43435743043599) (lf 9372026976508780085344) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 666610815545278478) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 98965106622469) (lf 7305766433879904206896) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 1080990361923141676) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 124804636737558) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 6493974571253223391252) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 125356540469348) (lf 140750777450566) (lf 2214797333)) (node (lf 12416639145) (lf 1135020368009855054) (lf 12416639145) (lf 12416639145)) (node (lf 14967070935) (lf 1044959919260631078) (lf 14967070935) (lf 14967070935)) (node (lf 9445872513899808129212) (lf 999889287296352278) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10805797007) (lf 1144031961552699399) (lf 140753059430504) (lf 10805797007)) (node (lf 1630279) (lf 9372026955618059157562) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 138004279394384) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195163) (lf 140747823775770) (lf 3195163) (lf 3195163)))) (node (node (node (lf 122887) (lf 3490145) (lf 855787294299766820) (lf 122887)) (node (lf 11879653543) (lf 102266795671596) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412305) (lf 1022413881831981068) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 846766899428884494) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 123151745122309) (lf 972874282441506864) (lf 5435957261)) (node (lf 12550824083) (lf 8412553066105004310580) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509769) (lf 138003608715290) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 846767999343181844) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822190145161576596) (lf 981886979388424197) (lf 1153029269497610302) (lf 7969822190145161576596)) (node (lf 103916399648939) (lf 1035951071812173920) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025212121) (lf 138001327259704) (lf 123710025212121) (lf 123710025212121)) (node (lf 9408965512754617893054) (lf 103364159995926) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966513807) (lf 1144034160575987719) (lf 14966513807) (lf 14966513807)) (node (lf 1646665) (lf 9298167932724164952142) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 138004280361064) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375405) (lf 846773497706709024) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187973) (lf 3457387) (lf 1153040262869221412) (lf 1187973)) (node (lf 12550758539) (lf 1135009369000722476) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 1022425976594284558) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731804336) (lf 972880883135217678) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10403094675) (lf 139646432804869) (lf 122058408656952) (lf 10403094675)) (node (lf 101716973625493) (lf 8412697181293080428596) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066955) (lf 1022435873407041568) (lf 122610245066955) (lf 122610245066955)) (node (lf 16443449529) (lf 972880883537870868) (lf 16443449529) (lf 16443449529))) (node (node (lf 12550627475) (lf 1144016568994218042) (lf 1153049060707205182) (lf 12550627475)) (node (lf 1564859) (lf 8265069188806141919290) (lf 1564859) (lf 1564859)) (node (lf 1876195) (lf 124809335242844) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 140747555340310) (lf 3416479) (lf 3416479))) (node (node (lf 15100813465) (lf 1144037459715145824) (lf 15100813465) (lf 15100813465)) (node (lf 15638143177) (lf 8855446079352376918102) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 1153003977374351372) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473723) (lf 103364831084576) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11476770955) (lf 3187075) (lf 1153042462026727462) (lf 11476770955)) (node (lf 12819193999) (lf 1144031961552699436) (lf 12819193999) (lf 12819193999)) (node (lf 12617969311018801217558) (lf 1022425976996937748) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2056439) (lf 999920073085517838) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1035926879402246196) (lf 999920075904090168) (lf 1237015)) (node (lf 105015642841255) (lf 9372080995515052818484) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810651) (lf 124805576261668) (lf 1810651) (lf 1810651)) (node (lf 2072827) (lf 140747421122580) (lf 2072827) (lf 2072827))) (node (node (lf 12684894357) (lf 1135020364855738446) (lf 990910671452045392) (lf 12684894357)) (node (lf 4765294659) (lf 8855419042361449857082) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 140752723673156) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211535) (lf 8117360110635189665818) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414891845003001860) (lf 1080990363332509798) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504331) (lf 9298185953719744233562) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 140750105968652) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 891800692518862880) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 990879885126402080) (lf 90119)) (node (lf 8412526037914533249156) (lf 1135033558256893959) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832672909) (lf 9298239996915272777818) (lf 14832672909) (lf 14832672909)) (node (lf 7315693613) (lf 1153025967607234572) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476885643) (lf 3441021) (lf 8117396151526836600880) (lf 11476885643)) (node (lf 1071961176731369638) (lf 1135026961187029036) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311441748167) (lf 1044959918052671508) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 5903633724897170210836) (lf 2056403) (lf 2056403))) (node (node (lf 12282175639) (lf 1144013270325116980) (lf 882809993186279486) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 1026922981836488762) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072797) (lf 140754334023716) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 1153006177068728342) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684796045) (lf 981902375571374166) (lf 140752253059152) (lf 12684796045)) (node (lf 14161584323) (lf 8855446063959214129210) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 124809469542470) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 122058408411162) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3342681) (lf 6789194542823244169252) (lf 1597603)) (node (lf 2751782949) (lf 1144052852877934716) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 9298240002412830916708) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114734831) (lf 7305586271203111387150) (lf 17114734831) (lf 17114734831))) (node (node (lf 13892722831) (lf 12214902828) (lf 1153025970023153712) (lf 13892722831)) (node (lf 3557187619) (lf 1144052852273938476) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571222) (lf 138003608682518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 720657309608706068) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155865) (lf 131953610063879) (lf 990910677894529112) (lf 5973155865)) (node (lf 1531963) (lf 1035945574254035030) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 1022421580829409328) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529086) (lf 6789194535126662774806) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966595735) (lf 1026940570868416602) (lf 14966595735) (lf 14966595735)) (node (lf 118211393167559) (lf 9298122896727891165262) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227497) (lf 124809469689944) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244321) (lf 1153049058291286042) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3457381) (lf 140750106165284) (lf 1237127)) (node (lf 15637749925) (lf 125356540198956) (lf 15637749925) (lf 15637749925)) (node (lf 12396716465226540187664) (lf 1022435872064864268) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419363561) (lf 1153012773601722382) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805715087) (lf 125353386082348) (lf 8117540266714912718896) (lf 10805715087)) (node (lf 11363716797751741530148) (lf 8043708256622689763380) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101272217) (lf 1022408385615937568) (lf 15101272217) (lf 15101272217)) (node (lf 16577650871) (lf 8117360107336654782484) (lf 16577650871) (lf 16577650871))) (node (node (lf 1270064574753816586) (lf 1026922978682372154) (lf 990896377800818750) (lf 1270064574753816586)) (node (lf 9224227823600260169882) (lf 1080989267109216356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474265) (lf 1022438074040942648) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358904033) (lf 7231979443291280621590) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 999903581619568790) (lf 1035951066443415559) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5436416069) (lf 9298194954321929224270) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 846754804666581004) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522861) (lf 8117360113933724549152) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384593) (lf 3441009) (lf 1153018272770555942) (lf 1384593)) (node (lf 11068532857727317475340) (lf 1026933971449659436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5973254165) (lf 124809469083662) (lf 5973254165) (lf 5973254165)) (node (lf 974947) (lf 1153025967741452302) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 100067638829108) (lf 8560145035292481929272) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 8412724202890844700724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029609626) (lf 1130531060557086752) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153056760913527000) (lf 7231979442191768993812) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805797013) (lf 1008919575154917454) (lf 1044942872669454404) (lf 10805797013)) (node (lf 17114325175) (lf 9371873833230728282170) (lf 17114325175) (lf 17114325175)) (node (lf 57731139018789) (lf 1022424880303865918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 6493974574551758274586) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1080989263820882020) (lf 11208532131) (lf 11208532131)) (node (lf 5302214667) (lf 8855473100950141190230) (lf 5302214667) (lf 5302214667)) (node (lf 1941675) (lf 1153009474932572172) (lf 1941675) (lf 1941675)) (node (lf 3408193) (lf 140750106132512) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 999917875270189088) (lf 286739)) (node (lf 1324080283297005574) (lf 1144040757645852679) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 120959836651660) (lf 8855464099248444571744) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974509) (lf 1153040261258608652) (lf 1974509) (lf 1974509))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 855787295105073200) (lf 9887652990688889487364)) (node (lf 1071961176328683662) (lf 1080987063388209196) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122610110881943) (lf 1130491477466808342) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 8117243013746342936596) (lf 1728691) (lf 1728691))) (node (node (lf 14429905047) (lf 113261912580174) (lf 122058542907454) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1144016572148334650) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162959) (lf 1022424878693253158) (lf 123710025162959) (lf 123710025162959)) (node (lf 14020088513050675347548) (lf 7231844335302459260950) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 846764701211852940) (lf 1035945571099918422) (lf 999920078051573848) (lf 846764701211852940)) (node (lf 1613893) (lf 8855464078357723643962) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 140754334302278) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162391) (lf 999903581216161818) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3473755) (lf 8117360116132747804708) (lf 303109)) (node (lf 3288670245) (lf 963869282075574316) (lf 3288670245) (lf 3288670245)) (node (lf 999912930287337614) (lf 9372026979807314968678) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 1153006176531857422) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 113254932512773) (lf 8560172052492199690288) (lf 1187857)) (node (lf 12550840499) (lf 1080963978207559732) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1022407285701640218) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 1153009475469443092) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877015) (lf 138550680019068) (lf 140752253845596) (lf 14563877015)) (node (lf 11585104751532957909034) (lf 1008926175513018458) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332555800657) (lf 124806381568048) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304358953183) (lf 7969786155846221561878) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10403111055) (lf 1080983766396960858) (lf 10403111055) (lf 10403111055)) (node (lf 127008023044291) (lf 8486484171881704013902) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 140752723837016) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424547) (lf 8117306070738196004896) (lf 3424547) (lf 3424547)))) (node (node (node (lf 598033) (lf 3408231) (lf 1153025969217847332) (lf 598033)) (node (lf 8560118009301034123428) (lf 139650191573036) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 712787) (lf 140754333827084) (lf 712787) (lf 712787)) (node (lf 132507057856689) (lf 999895883829346318) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 792721505079378060) (lf 126452897726508) (lf 8560280138883256778800) (lf 792721505079378060)) (node (lf 103916265447603) (lf 8855364995867386429492) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765696388745191374874) (lf 124807187529760) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16577798361) (lf 7231952420594004721684) (lf 16577798361) (lf 16577798361))) (node (node (lf 1269899) (lf 1080966174210916410) (lf 8117540274411494113342) (lf 1269899)) (node (lf 16980091061) (lf 1135033562149388390) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564941984) (lf 140754334187576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1157564759124345056) (lf 999906879482658838) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1318945) (lf 1135030259721961477) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 9372081009808703979598) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 5903624713299868942348) (lf 892971) (lf 892971)) (node (lf 3506485) (lf 846777895753285664) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646761) (lf 3359091) (lf 972880884745830438) (lf 1646761)) (node (lf 12819243175) (lf 1144027563506122796) (lf 12819243175) (lf 12819243175)) (node (lf 12544308438262711205908) (lf 140754333843470) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 679987) (lf 8560181040999756775438) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1008905279020367877) (lf 999906881764360248) (lf 1220629)) (node (lf 105015777091763) (lf 9371954894725486215220) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321755) (lf 1022413883442593828) (lf 6510321755) (lf 6510321755)) (node (lf 1153056760108089528) (lf 8560145015501272629268) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10403094669) (lf 1035941173053407310) (lf 990900775847329862) (lf 10403094669)) (node (lf 4228259873) (lf 8486466146488078221370) (lf 4228259873) (lf 4228259873)) (node (lf 107598678058756990325784612) (lf 1022425980218163268) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326217) (lf 7969714100451206758426) (lf 3326217) (lf 3326217))) (node (node (lf 12013887651) (lf 1135032458745249799) (lf 12013887651) (lf 12013887651)) (node (lf 1663171) (lf 9372081014206750490710) (lf 1663171) (lf 1663171)) (node (lf 1958059) (lf 1153018271025725452) (lf 1958059) (lf 1958059)) (node (lf 3457347) (lf 999903581618815008) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 8560280130087163756576) (lf 1138823)) (node (lf 12282306727) (lf 1135039056553410672) (lf 12282306727) (lf 12282306727)) (node (lf 129757137633420) (lf 9298194964217533874272) (lf 129757137633420) (lf 129757137633420)) (node (lf 1957999) (lf 5534689832924518449166) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 3473791) (lf 972880885416919088) (lf 1187981)) (node (lf 7583703085) (lf 1080989262411497516) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631447) (lf 1022418280549646358) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024117) (lf 6493947549655459119124) (lf 1024117) (lf 1024117))) (node (node (lf 2214797335) (lf 119858982330458) (lf 990899682778251332) (lf 2214797335)) (node (lf 1405154423310975000) (lf 1026933976952766542) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 17114603743) (lf 1022435873809694758) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 999887088273063958) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282450497676) (lf 1135024762902249558) (lf 1044957174105440348) (lf 990895282450497676)) (node (lf 15369543875) (lf 9298194943326812946490) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 15235530832) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293463) (lf 990876586591518746) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3375457) (lf 8117396144929766834212) (lf 1351813)) (node (lf 7046832169) (lf 1035926877187244076) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092016033906830) (lf 1022398488668962828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958095) (lf 8117288046444081840142) (lf 1958095) (lf 1958095))) (node (node (lf 5435957263) (lf 119852807585797) (lf 999907980739133488) (lf 5435957263)) (node (lf 12282388643) (lf 7896044232040197341236) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 124804905173018) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023655) (lf 7231862348601457147924) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 139650191646846) (lf 7969876249829001691198) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 1135026965079621722) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401323098192) (lf 140752723509296) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099734106302) (lf 8117396137233185439766) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966546575) (lf 1135026961925505114) (lf 14966546575) (lf 14966546575)) (node (lf 8486466154191170060422) (lf 8412724217184495861838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 140752723869788) (lf 15638257833) (lf 15638257833)) (node (lf 3162407) (lf 747685504442744864) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3309929) (lf 990882084149657636) (lf 1253511)) (node (lf 1532075) (lf 1008908577555300396) (lf 1532075) (lf 1532075)) (node (lf 14430134467) (lf 1022407284896333838) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014896) (lf 1153022669206519822) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1812127763) (lf 138546786959365) (lf 855787295641944120) (lf 1812127763)) (node (lf 99517816152213) (lf 9298122882434240004148) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350219) (lf 1022425977802244128) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248985273) (lf 8560117993903508357140) (lf 17248985273) (lf 17248985273))) (node (node (lf 12550627467) (lf 1135009369739460666) (lf 8560280146579838173246) (lf 12550627467)) (node (lf 12819325111) (lf 1144052856032051324) (lf 12819325111) (lf 12819325111)) (node (lf 843875) (lf 15235252304) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 1153030366324899862) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 1144037459110920197) (lf 1319065) (lf 1319065)) (node (lf 15638012103) (lf 9298140915524447191126) (lf 15638012103) (lf 15638012103)) (node (lf 811083) (lf 1153002877862707212) (lf 811083) (lf 811083)) (node (lf 3359035) (lf 8560118000500578123808) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033271307) (lf 3539315) (lf 999907980068044838) (lf 5033271307)) (node (lf 16040583345) (lf 1035945568885194796) (lf 16040583345) (lf 16040583345)) (node (lf 1761367) (lf 1022413882368851988) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 140747018469390) (lf 2007267) (lf 2007267))) (node (node (lf 12147925139) (lf 1026919680147488820) (lf 122058139369528) (lf 12147925139)) (node (lf 135802505339063) (lf 9371981916323250487348) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305051) (lf 1022421580024102948) (lf 15101305051) (lf 15101305051)) (node (lf 1040507) (lf 990873288056635412) (lf 1040507) (lf 1040507))) (node (node (lf 14832328845) (lf 1135020364117164037) (lf 999920076843614278) (lf 14832328845)) (node (lf 175926021586976) (lf 8265123232001670463546) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074085041039229124) (lf 1130522266879852612) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293453) (lf 846767999745835034) (lf 3293453) (lf 3293453))) (node (node (lf 29140078370853) (lf 1144039658134208519) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698537163) (lf 9298167939321234718810) (lf 14698537163) (lf 14698537163)) (node (lf 2056363) (lf 103363488907276) (lf 2056363) (lf 2056363)) (node (lf 3162439) (lf 882793493264105504) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1153049058693939232) (lf 1204363)) (node (lf 127005875298467) (lf 1144046255808168048) (lf 127005875298467) (lf 127005875298467)) (node (lf 12322920481182758551622) (lf 9372081019704308629600) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735143) (lf 8117234003248553295886) (lf 8523735143) (lf 8523735143))) (node (node (lf 1216014781417381894) (lf 12214919173) (lf 855780691592855600) (lf 1216014781417381894)) (node (lf 16174686353) (lf 1135033558256893996) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 1022435872735952918) (lf 135804653068439) (lf 135804653068439)) (node (lf 958517) (lf 6789122476433113088020) (lf 958517) (lf 958517))) (node (node (lf 3825410069) (lf 126456051843077) (lf 118759872987216) (lf 3825410069)) (node (lf 12416639129) (lf 1144027567264612430) (lf 12416639129) (lf 12416639129)) (node (lf 140202699612367) (lf 140752723427366) (lf 140202699612367) (lf 140202699612367)) (node (lf 9335178535360133824700) (lf 1153011674626949142) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12819112091) (lf 1144031962157006934) (lf 12819112091) (lf 12819112091)) (node (lf 56630687948871) (lf 9372080998813587701818) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 17181728848) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244315) (lf 1153040262198132762) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3514795) (lf 103365099520036) (lf 188423)) (node (lf 12416524455) (lf 113261912113196) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434513) (lf 1022418279878557708) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992432) (lf 8117306060842591354894) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 123154362794028) (lf 990888681219424304) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 8486340042399976734772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101272279) (lf 1044959918455324698) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 6789194534027151147028) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 981886982408585274) (lf 8117459209618201296958) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1080987068085960800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345490653) (lf 1022421581366280248) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249067261) (lf 972880883672088598) (lf 17249067261) (lf 17249067261))) (node (node (lf 14966841495) (lf 1144034161180262490) (lf 14966841495) (lf 14966841495)) (node (lf 4899528773) (lf 9371954909019137376334) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 17181728990) (lf 15638241481) (lf 15638241481)) (node (lf 3391789) (lf 7231916398394055458848) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253509) (lf 3506539) (lf 1153042461892509732) (lf 1253509)) (node (lf 26941055082509) (lf 1144016568389681196) (lf 26941055082509) (lf 26941055082509)) (node (lf 981902380672499858) (lf 124804099866638) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153054011597586608) (lf 990895281644732430) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12013707411) (lf 139646903238700) (lf 1044938479991849016) (lf 12013707411)) (node (lf 134702591025301) (lf 8486484157588052852788) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610245001371) (lf 1130522264463933472) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248887001) (lf 990895282047385620) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698111123) (lf 963883578881130574) (lf 891820483728162884) (lf 14698111123)) (node (lf 17114325179) (lf 8412643141396086767674) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 16846143676) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 999920073622388758) (lf 3514795) (lf 3514795))) (node (node (lf 15100813457) (lf 1035953265466703877) (lf 15100813457) (lf 15100813457)) (node (lf 1044953874296258756) (lf 9298167937122211463254) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1958125) (lf 846761401736445964) (lf 1958125) (lf 1958125)) (node (lf 3506491) (lf 972880884343177248) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624254603) (lf 3219847) (lf 846777896827027504) (lf 13624254603)) (node (lf 12819161231) (lf 1008926169741606956) (lf 12819161231) (lf 12819161231)) (node (lf 12618104419557713788950) (lf 124804502519828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023651) (lf 1153042460416114702) (lf 2023651) (lf 2023651))) (node (node (lf 1252013892092182534) (lf 1080962875541815348) (lf 8560280143281303289912) (lf 1252013892092182534)) (node (lf 100617327796375) (lf 927843790034157626) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 1022435873675477028) (lf 16980353243) (lf 16980353243)) (node (lf 2089211) (lf 1153040261795479572) (lf 2089211) (lf 2089211))) (node (node (lf 14832378005) (lf 1144027563976278094) (lf 122060286918736) (lf 14832378005)) (node (lf 5033746499) (lf 9298140900131284402234) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 140754334285892) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 1153018271965249562) (lf 3244303) (lf 3244303))) (node (node (lf 125906229436579) (lf 1080990361923141639) (lf 125906229436579) (lf 125906229436579)) (node (lf 14832722117) (lf 9371972930014716657754) (lf 14832722117) (lf 14832722117)) (node (lf 7584194661) (lf 7231979437793722482700) (lf 7584194661) (lf 7584194661)) (node (lf 3440975) (lf 7969885240535582031904) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 122056528756768) (lf 155659)) (node (lf 1026919682161262724) (lf 1135033558995271782) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906414733) (lf 9372026973210245202010) (lf 15906414733) (lf 15906414733)) (node (lf 8389500973) (lf 8117450174931155845132) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624369291) (lf 3473789) (lf 999900284157624368) (lf 13624369291)) (node (lf 1071953479747289230) (lf 1144034160575987756) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 119311441748119) (lf 140752723279892) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 6789077440436839301140) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 102266796286010) (lf 104466221760574) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 1035930181091246138) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 1022413883576811558) (lf 123710025195735) (lf 123710025195735)) (node (lf 1711436586065756268) (lf 6493974572352735019030) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832279693) (lf 1008923973335646294) (lf 127558247841872) (lf 14832279693)) (node (lf 13624729795) (lf 9298167921729048674362) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 138003609075782) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 140750106083354) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 846773497975144484) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 100067638149164) (lf 3288670247) (lf 3288670247)) (node (lf 122609439662223) (lf 9372026978707803340900) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194319) (lf 999881590177972238) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171595) (lf 12214919212) (lf 882802289357127728) (lf 1171595)) (node (lf 3959840803) (lf 837769598329110580) (lf 3959840803) (lf 3959840803)) (node (lf 9076770979996205891734) (lf 1044959918186889238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 8117288049742616723476) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 131953610252400) (lf 122060287737944) (lf 10268893333)) (node (lf 34638576115739) (lf 1080981570527821910) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114587343) (lf 1022424879364341808) (lf 17114587343) (lf 17114587343)) (node (lf 1720444884832141374) (lf 846773497035620374) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12819112079) (lf 1035947767908483077) (lf 12819112079) (lf 12819112079)) (node (lf 127008023060679) (lf 9371909873022863589454) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 138003609223256) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277089) (lf 6125057710773940551712) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3506533) (lf 7231979450987862016036) (lf 1368199)) (node (lf 12416589993) (lf 126456051843116) (lf 12416589993) (lf 12416589993)) (node (lf 101553901350691461298454544) (lf 138003608600588) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192074417) (lf 846773496498749454) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456911) (lf 126450682658821) (lf 8560262124484747264048) (lf 11879456911)) (node (lf 11363716797751741530132) (lf 8265069185507607035956) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1008925627905540248) (lf 1130494776672829472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249001705) (lf 1153018271562596372) (lf 17249001705) (lf 17249001705))) (node (node (lf 1270064576834265106) (lf 1035930177802911802) (lf 122058542022718) (lf 1270064576834265106)) (node (lf 12685107381) (lf 1135032462637760612) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441441) (lf 138003608961080) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249050865) (lf 7969849206241004863510) (lf 17249050865) (lf 17249050865))) (node (node (lf 999903581619568782) (lf 1035951068658057312) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 5973286981) (lf 9371981930616901648462) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 639588118269378572) (lf 909421) (lf 909421)) (node (lf 3375413) (lf 999895885037305888) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646737) (lf 3457393) (lf 8117396146029278461990) (lf 1646737)) (node (lf 11068532859376786243596) (lf 1035941170838618156) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6241689621) (lf 138003608616974) (lf 6241689621) (lf 6241689621)) (node (lf 974931) (lf 882783597659455502) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 837768495663366196) (lf 1153025970560024632) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 8486511179185817124916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224362949183415074970) (lf 140752723378208) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153056760913526968) (lf 7969849205141493235732) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805797005) (lf 1008919575289135182) (lf 8560262135479863541828) (lf 10805797005)) (node (lf 2089151) (lf 8043744288718243676218) (lf 2089151) (lf 2089151)) (node (lf 107598678076773038304280644) (lf 124807321092158) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 846764701210902554) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1080989263955099748) (lf 11476967587) (lf 11476967587)) (node (lf 6107521091) (lf 9298194958719975735382) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 7231916387398939181068) (lf 1958115) (lf 1958115)) (node (lf 3473729) (lf 7231979448788838760480) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 8560262115688654241824) (lf 548899)) (node (lf 10847144904496058220550) (lf 1144040758250029158) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 129755929673868) (lf 9298185957018279116896) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 1153042460281896972) (lf 16980484325) (lf 16980484325))) (node (node (lf 1206973497100812292) (lf 3383707) (lf 882808892869345328) (lf 1206973497100812292)) (node (lf 1450033) (lf 1135030259721961516) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1022407285433204758) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 999881590580625428) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7896026202252887867526) (lf 117659959074902) (lf 1044939579771912254) (lf 7896026202252887867526)) (node (lf 1515577) (lf 963883582169464910) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 1022425978204897318) (lf 15101321431) (lf 15101321431)) (node (lf 141304224719037) (lf 7305631311597431685142) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990879889287708812) (lf 1080981567373705302) (lf 8560280160873489334360) (lf 990879889287708812)) (node (lf 6778560579) (lf 9298185936127558189114) (lf 6778560579) (lf 6778560579)) (node (lf 9076870068535266394310) (lf 124809065988176) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211543) (lf 1153025968546758682) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3490139) (lf 8560081973902582349860) (lf 565253)) (node (lf 3825541157) (lf 981883680853491756) (lf 3825541157) (lf 3825541157)) (node (lf 1071970524325265550) (lf 9372081023002843512934) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1958119) (lf 6493974567954688507918) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 113258623778860) (lf 1153029268558086192) (lf 1140973581)) (node (lf 12148170915) (lf 1135007173736103988) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 1022413882771505178) (lf 6510288983) (lf 6510288983)) (node (lf 8523800663) (lf 6493992585651732906004) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780629) (lf 139650191572997) (lf 17181687996) (lf 10805780629)) (node (lf 11585104751532957909018) (lf 1026940574022533210) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555800609) (lf 1022435874480783408) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358887647) (lf 999895884366217238) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12819062935) (lf 1135026961187028997) (lf 12819062935) (lf 12819062935)) (node (lf 127008023109831) (lf 8855419053356566134862) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257893) (lf 140754334449752) (lf 15638257893) (lf 15638257893)) (node (lf 3178789) (lf 8560027928508030550048) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335897) (lf 3424615) (lf 7969876235535350530084) (lf 335897)) (node (lf 1400875) (lf 927843783054671916) (lf 1400875) (lf 1400875)) (node (lf 745555) (lf 1022398488803180558) (lf 745555) (lf 745555)) (node (lf 141303419347121) (lf 1153018271159943182) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1204243) (lf 131950321729580) (lf 1153042462697816112) (lf 1204243)) (node (lf 101716973740181) (lf 9298086853637220974644) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388745191309338) (lf 1022421579755667488) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16577667257) (lf 7305739396888977145876) (lf 16577667257) (lf 16577667257))) (node (node (lf 1532059) (lf 1135009369000722437) (lf 999917877283455038) (lf 1532059)) (node (lf 138551150198964) (lf 1144040761404145766) (lf 138551150198964) (lf 138551150198964)) (node (lf 1153045214564909216) (lf 124807321976894) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162371) (lf 8117459187627968741398) (lf 3162371) (lf 3162371))) (node (node (lf 6509830169) (lf 1135030260326170720) (lf 6509830169) (lf 6509830169)) (node (lf 7047159881) (lf 8265123247394833252438) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 6051198665889813790732) (lf 909411) (lf 909411)) (node (lf 3178809) (lf 828750297735561248) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7379454317793767374980) (lf 3391859) (lf 1044938478783889446) (lf 7379454317793767374980)) (node (lf 11879637135) (lf 981902372551442476) (lf 11879637135) (lf 11879637135)) (node (lf 12544308436063285182484) (lf 1022401787740766228) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 111830139851395718072385586) (lf 1153030365788028942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3556941843) (lf 1008905281637974068) (lf 8117459206319666413624) (lf 3556941843)) (node (lf 101717107957927) (lf 9371972909123995729972) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1022418281489170468) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153055660596461752) (lf 1153025968144105492) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12684845205) (lf 1080977169192976462) (lf 122059078893638) (lf 12684845205)) (node (lf 3825606689) (lf 8855401027962940342330) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076771388835266596) (lf 124807723745348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178765) (lf 8117288053041151606810) (lf 3178765) (lf 3178765))) (node (node (lf 8338730055520019054755) (lf 1135032459483644004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1794251) (lf 8412724223781565628506) (lf 1794251) (lf 1794251)) (node (lf 1859787) (lf 846777894411108364) (lf 1859787) (lf 1859787)) (node (lf 3227973) (lf 8560145022098342395936) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1153042461624074272) (lf 1204359)) (node (lf 15503532199) (lf 1144046255204073477) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 9371981940512506298464) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 5903624714399380570126) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 3506559) (lf 140750106263600) (lf 1171471)) (node (lf 7583703081) (lf 1135032458745249836) (lf 7583703081) (lf 7583703081)) (node (lf 118211661586583) (lf 138001326981142) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 6789095454835348815892) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 119858982346842) (lf 122058945560644) (lf 3825410071)) (node (lf 101717107974297) (lf 1035941176207523918) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245099727) (lf 1130522264866586662) (lf 122610245099727) (lf 122610245099727)) (node (lf 9445872513900345131196) (lf 8560009908611962896406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282853150860) (lf 1144031961552699397) (lf 140752388325468) (lf 990895282853150860)) (node (lf 15369576645) (lf 9371981919621785370682) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 16846143568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326231) (lf 122056126103578) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3408225) (lf 8560118002699601379364) (lf 1613957)) (node (lf 7046897705) (lf 1135006070465789996) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434569) (lf 1022405085738827788) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 8560009904213916385294) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 119855693643820) (lf 8560181059691454447664) (lf 2214731789)) (node (lf 12282388627) (lf 8043618184630142189620) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 1022435873004388378) (lf 6510288921) (lf 6510288921)) (node (lf 2023639) (lf 7969732111551181389844) (lf 2023639) (lf 2023639))) (node (node (lf 14563942553) (lf 927843786880041018) (lf 8117450202418946539582) (lf 14563942553)) (node (lf 105016045559987) (lf 1144034164334379098) (lf 105016045559987) (lf 105016045559987)) (node (lf 1585320401323098144) (lf 140754334122032) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 9445881521099733975230) (lf 999900282412793878) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966841499) (lf 1144034160575987717) (lf 14966841499) (lf 14966841499)) (node (lf 8486466157489772093574) (lf 8486511193479468286030) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145189) (lf 140754334482524) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 8560036935707285307424) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384583) (lf 3359083) (lf 1044925280483409956) (lf 1384583)) (node (lf 1400971) (lf 1026922976333217836) (lf 1400971) (lf 1400971)) (node (lf 14430134419) (lf 1022413881966198798) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 855787292823371790) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3422773267) (lf 138547391594540) (lf 103366441697336) (lf 3422773267)) (node (lf 103916265447589) (lf 9371909858729212428340) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610379350171) (lf 124805307826208) (lf 122610379350171) (lf 122610379350171)) (node (lf 16443580633) (lf 882808890990297108) (lf 16443580633) (lf 16443580633))) (node (node (lf 14698111115) (lf 1144016568389681157) (lf 1153042463637340222) (lf 14698111115)) (node (lf 12819325111) (lf 7896134307331279798330) (lf 12819325111) (lf 12819325111)) (node (lf 811075) (lf 124809066807384) (lf 811075) (lf 811075)) (node (lf 3260675) (lf 990874387568263190) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 1144037459580928096) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 9371927891819419615318) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 846759202713157644) (lf 811051) (lf 811051)) (node (lf 3391803) (lf 1153022670414479392) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1812062219) (lf 3252619) (lf 990883183661285414) (lf 1812062219)) (node (lf 16040468623) (lf 1080981565829988396) (lf 16040468623) (lf 16040468623)) (node (lf 48934106488855) (lf 124807187431444) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 999917874062229518) (lf 2007251) (lf 2007251))) (node (node (lf 12147957909) (lf 1035926877187244037) (lf 1044936275599687736) (lf 12147957909)) (node (lf 101717107859607) (lf 9298239976024551850036) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1022424878559035428) (lf 15101305051) (lf 15101305051)) (node (lf 1007707) (lf 122055723450388) (lf 1007707) (lf 1007707))) (node (node (lf 14832607387) (lf 1135020364721520718) (lf 1153042464174211142) (lf 14832607387)) (node (lf 175925618933792) (lf 8412697184591615311930) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074085041039229092) (lf 1022438074846249028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326221) (lf 846773497304055834) (lf 3326221) (lf 3326221))) (node (node (lf 55528894341157) (lf 1144039658738401380) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893197963) (lf 9371954915616207143002) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 972880883000999948) (lf 1663147) (lf 1663147)) (node (lf 3260743) (lf 999906880153747488) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3178841) (lf 846768000416923684) (lf 1597579)) (node (lf 15503646887) (lf 1144052852273938437) (lf 15503646887) (lf 15503646887)) (node (lf 12322920481182758551566) (lf 8855473108646722584676) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 1153002877996924942) (lf 7449927759) (lf 7449927759))) (node (node (lf 1216014781350232070) (lf 126452897726469) (lf 7969849220534656024624) (lf 1216014781350232070)) (node (lf 131953274978448) (lf 1144040757645852716) (lf 131953274978448) (lf 131953274978448)) (node (lf 135804116066455) (lf 1130522263792844822) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 846764700808249364) (lf 2072821) (lf 2072821))) (node (node (lf 5972893717) (lf 126456052097126) (lf 120958896275536) (lf 5972893717)) (node (lf 12416622761) (lf 981902378725490774) (lf 12416622761) (lf 12416622761)) (node (lf 14967070927) (lf 140754334040102) (lf 14967070927) (lf 14967070927)) (node (lf 2089087) (lf 846767999477399574) (lf 2089087) (lf 2089087))) (node (node (lf 14966595739) (lf 1008926172224684122) (lf 14966595739) (lf 14966595739)) (node (lf 98530627489893313900199942) (lf 8043744299713359953998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 17181925456) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277083) (lf 999920073890824218) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3375461) (lf 972880884611612708) (lf 319495)) (node (lf 15637749927) (lf 117659958689836) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 124807187365900) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 1153011674090078222) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 125351036813317) (lf 122057602498608) (lf 5436088337)) (node (lf 1482805) (lf 8855274923874838855732) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 140752723329050) (lf 14564384969) (lf 14564384969)) (node (lf 17114783927) (lf 846773496901402644) (lf 17114783927) (lf 17114783927))) (node (node (lf 50031738707987) (lf 1008908577555300357) (lf 999907981678657598) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 1135030263614505056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490649) (lf 1022424879901212728) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304359002353) (lf 990895282181603350) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14966841487) (lf 1026943869269082208) (lf 14966841487) (lf 14966841487)) (node (lf 5436416071) (lf 9298185947122674466894) (lf 5436416071) (lf 5436416071)) (node (lf 15638241449) (lf 17181925598) (lf 15638241449) (lf 15638241449)) (node (lf 3440941) (lf 7305703374689027883040) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384581) (lf 3285391) (lf 140752387866660) (lf 1384581)) (node (lf 11068262641749675245580) (lf 963883575726948396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6241853509) (lf 137998239399950) (lf 6241853509) (lf 6241853509)) (node (lf 974965) (lf 122058408312846) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 139646432804871) (lf 140750106329144) (lf 14161191059)) (node (lf 103915996881045) (lf 8855419039062914973748) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410684874907) (lf 1022438072430329888) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248886969) (lf 122058408362004) (lf 17248886969) (lf 17248886969))) (node (node (lf 12550627467) (lf 963883579015348302) (lf 8560181070686570725444) (lf 12550627467)) (node (lf 17114325179) (lf 8486430117691059191866) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 127558584074344) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 1153042460952985622) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1035953267547095140) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 9371954913417183887446) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 6493974566855176880140) (lf 1941731) (lf 1941731)) (node (lf 3522875) (lf 990895282852692000) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10403045515) (lf 3375485) (lf 7305739412282139934768) (lf 10403045515)) (node (lf 16040386703) (lf 1026940568519524396) (lf 16040386703) (lf 16040386703)) (node (lf 103367511405016791359471638) (lf 1022435872601735188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 140752387686414) (lf 2023635) (lf 2023635))) (node (node (lf 10256777027746147745798) (lf 1080962875676033076) (lf 1153042463234687032) (lf 10256777027746147745798)) (node (lf 105015642742935) (lf 963872587053187130) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980386013) (lf 1022438072698765348) (lf 16980386013) (lf 16980386013)) (node (lf 2056411) (lf 999920073488171028) (lf 2056411) (lf 2056411))) (node (node (lf 12684894349) (lf 1144027563506122759) (lf 1044953867785797712) (lf 12684894349)) (node (lf 97322144410151951708749891) (lf 9371927876426256826426) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 65427989127239) (lf 124807857963078) (lf 65427989127239) (lf 65427989127239)) (node (lf 3260687) (lf 828746999200677914) (lf 3260687) (lf 3260687))) (node (node (lf 125906229469349) (lf 1080990363466727526) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713357) (lf 8855473103149164445786) (lf 13624713357) (lf 13624713357)) (node (lf 8389533805) (lf 855760900383555596) (lf 8389533805) (lf 8389533805)) (node (lf 3457359) (lf 8560181050895361425440) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 286731) (lf 3260753) (lf 1044923081460154400) (lf 286731)) (node (lf 1026919682362613892) (lf 1144040757645852677) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15906611341) (lf 9372081016405773746266) (lf 15906611341) (lf 15906611341)) (node (lf 16175177957) (lf 122055186579468) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 8560118009296671146032) (lf 7453250302387237781643)) (node (lf 1071961176731369614) (lf 1026943867054456876) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122610110881991) (lf 140754333892628) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 846759203250028564) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 102266796302394) (lf 972881985733853246) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 1080966177365033018) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 1022418281623388198) (lf 123710025195727) (lf 123710025195727)) (node (lf 1711436586065756252) (lf 6789122477532624715798) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14832607381) (lf 1026938371710943318) (lf 17181687888) (lf 14832607381)) (node (lf 14161600707) (lf 9371954898024021098554) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 1044959921408114758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227925) (lf 7231979445490303877146) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3391835) (lf 7231916400593078714404) (lf 106501)) (node (lf 3825541159) (lf 837768490630152236) (lf 3825541159) (lf 3825541159)) (node (lf 131405532684431) (lf 9372081021903331885156) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974511) (lf 1153003977508569102) (lf 1974511) (lf 1974511))) (node (node (lf 13892706443) (lf 102263507337260) (lf 7969876242132420296752) (lf 13892706443)) (node (lf 3959840787) (lf 1008906384169500724) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061472918) (lf 140754333909014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 999887088138846228) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780631) (lf 138550679928837) (lf 140751985410136) (lf 10805780631)) (node (lf 34638576050203) (lf 1135024766056366166) (lf 34638576050203) (lf 34638576050203)) (node (lf 9371954918371161194702) (lf 1022425978875985968) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1720444884832075838) (lf 7010555464011580047382) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14966595727) (lf 1035947770123173978) (lf 14966595727) (lf 14966595727)) (node (lf 118211393151171) (lf 8265123242996786741326) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282160193960348811304) (lf 1044959922616074328) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326241) (lf 6493992592248802672672) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1630343) (lf 3539301) (lf 855774094523088932) (lf 1630343)) (node (lf 15637815465) (lf 131953610063916) (lf 15637815465) (lf 15637815465)) (node (lf 12396716473473078722576) (lf 1044959917515800588) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363505) (lf 792711605111881742) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456909) (lf 126452763508780) (lf 1153040263674527792) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 8412643138097551884340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 1022413883174158368) (lf 1794139) (lf 1794139)) (node (lf 17249001689) (lf 846777894947979284) (lf 17249001689) (lf 17249001689))) (node (node (lf 1270064576834265098) (lf 1035930177937129530) (lf 1044939574134571070) (lf 1270064576834265098)) (node (lf 139100906021045) (lf 1144039661892517988) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564942040) (lf 1044959920468590648) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050849) (lf 999903580947726358) (lf 17249050849) (lf 17249050849))) (node (node (lf 999903581619536014) (lf 1080987064797626464) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 7047028805) (lf 9298239990318203011150) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 999877191997177868) (lf 893027) (lf 893027)) (node (lf 3424565) (lf 8560081971703559094304) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384601) (lf 3482023) (lf 8560118003799113007142) (lf 1384601)) (node (lf 12819243179) (lf 1080977167783411756) (lf 12819243179) (lf 12819243179)) (node (lf 12544308438262711205956) (lf 1044959917650018318) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 974899) (lf 1153029266276384782) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 927840488345157684) (lf 882806687403638840) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 8855446060660679245876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 140754333990944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153056760913395896) (lf 8117423157731438084116) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12684894363) (lf 1026933973664432206) (lf 999920076709396548) (lf 12684894363)) (node (lf 4228325425) (lf 8265105217603160948794) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 1044959920871243838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 7231844337501482516506) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1135032458745249797) (lf 12013838499) (lf 12013838499)) (node (lf 6107521035) (lf 9298239994716249522262) (lf 6107521035) (lf 6107521035)) (node (lf 2056431) (lf 792710505600253964) (lf 2056431) (lf 2056431)) (node (lf 3522881) (lf 855771895499833376) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 1153040262600785952) (lf 77978150488493595035746308)) (node (lf 1324114368224616454) (lf 1135039055815114757) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 129757137682572) (lf 9371972933313251541088) (lf 129757137682572) (lf 129757137682572)) (node (lf 1941733) (lf 140752387670028) (lf 1941733) (lf 1941733))) (node (node (lf 1206988890464952324) (lf 3408255) (lf 891816092124102704) (lf 1206988890464952324)) (node (lf 3288703017) (lf 1144037459110920236) (lf 3288703017) (lf 3288703017)) (node (lf 135804250415255) (lf 1022408384944848918) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1153003977911222292) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 117659959091286) (lf 140750240579646) (lf 1253401)) (node (lf 3825639465) (lf 981897980678979662) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862863) (lf 124805710479398) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224653501) (lf 720658409120333846) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282853200020) (lf 1135024762163740677) (lf 1153042465382170712) (lf 990895282853200020)) (node (lf 6778593349) (lf 9371972912422530613306) (lf 6778593349) (lf 6778593349)) (node (lf 9076870068535266394278) (lf 138003205521488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227927) (lf 882790194729222170) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3539291) (lf 1153018272636338212) (lf 1155205)) (node (lf 7046766629) (lf 1008905279020367916) (lf 7046766629) (lf 7046766629)) (node (lf 1071978770998050958) (lf 9372081028500401651824) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114718415) (lf 846764700405596174) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731791) (lf 113258757996588) (lf 891809488611885104) (lf 2214731791)) (node (lf 12148170899) (lf 1144014372990861364) (lf 12148170899) (lf 12148170899)) (node (lf 5973401625) (lf 124807187480602) (lf 5973401625) (lf 5973401625)) (node (lf 7986798679) (lf 846766899831537684) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 139650191630462) (lf 140753059151976) (lf 12416393365)) (node (lf 11585104751532957843482) (lf 1035947773277290586) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332555735073) (lf 1022438073504071728) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358756543) (lf 1153018271696814102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966546583) (lf 1135026961791287386) (lf 14966546583) (lf 14966546583)) (node (lf 7896134315035445444742) (lf 9298140911126400680014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145191) (lf 138003609256028) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 6494001599448057430048) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 1153029267752779812) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 963872580610506796) (lf 3959791659) (lf 3959791659)) (node (lf 6107619411) (lf 1022405085873045518) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 828740402130911246) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1543675923) (lf 131948911886343) (lf 140752387964976) (lf 1543675923)) (node (lf 103915996995749) (lf 9371873829932193398836) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584816600607743361050) (lf 1022424878290599968) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17248985321) (lf 828743700665794580) (lf 17248985321) (lf 17248985321))) (node (node (lf 1794203) (lf 1135009369605242938) (lf 1153040264614051902) (lf 1794203)) (node (lf 1564735) (lf 1135039059707527280) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691488) (lf 124807724630084) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3187075) (lf 999907978994302998) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 1135030259721961479) (lf 6509830161) (lf 6509830161)) (node (lf 13490512069) (lf 8486484176279750525014) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 6493920523659648335884) (lf 909387) (lf 909387)) (node (lf 3277113) (lf 7969822190140798730272) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006739467) (lf 3424627) (lf 140750106181670) (lf 1006739467)) (node (lf 16040468647) (lf 1008923970718318636) (lf 16040468647) (lf 16040468647)) (node (lf 12544308438262308438036) (lf 1022405086275698708) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2023669) (lf 990869989521752078) (lf 2023669) (lf 2023669))) (node (node (lf 3556974613) (lf 1026919680013271092) (lf 999907981276004408) (lf 3556974613)) (node (lf 101717107957911) (lf 8855473082258443518004) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 124807187562532) (lf 8389369947) (lf 8389369947)) (node (lf 2056315) (lf 882786896194338836) (lf 2056315) (lf 2056315))) (node (node (lf 14832328853) (lf 1080977167783411719) (lf 1044943972181082182) (lf 14832328853)) (node (lf 175926021652528) (lf 9298122885732774887482) (lf 175926021652528) (lf 175926021652528)) (node (lf 128108474179749) (lf 138001863278660) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195149) (lf 8560009910810986151962) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 1144039658134208517) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 8486511200076538052698) (lf 1663115) (lf 1663115)) (node (lf 1859755) (lf 1153022669072302092) (lf 1859755) (lf 1859755)) (node (lf 3293509) (lf 1153025968949411872) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1044957170078908448) (lf 1335431)) (node (lf 12282290339) (lf 1144046255673950320) (lf 12282290339) (lf 12282290339)) (node (lf 44535523106831) (lf 9298240000213807661152) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 6789068429939049660430) (lf 8523751535) (lf 8523751535))) (node (node (lf 1215980696489771014) (lf 3539327) (lf 7231979457584931782704) (lf 1215980696489771014)) (node (lf 7583703057) (lf 1144039658134208556) (lf 7583703057) (lf 7583703057)) (node (lf 135804653068487) (lf 1022425977131155478) (lf 135804653068487) (lf 135804653068487)) (node (lf 958565) (lf 1153006176934510612) (lf 958565) (lf 958565))) (node (node (lf 5972893719) (lf 123157517230176) (lf 140750643232836) (lf 5972893719)) (node (lf 12416639157) (lf 1080977172481310798) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612375) (lf 138003608813606) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345000124) (lf 1153009475603660822) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805797015) (lf 1144031962022789206) (lf 1153049062720471132) (lf 10805797015)) (node (lf 1026930679425286276) (lf 9298239979323086733370) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 127558583386192) (lf 1908841) (lf 1908841)) (node (lf 3162395) (lf 1044919782925271066) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1153022670682914852) (lf 1105927)) (node (lf 11342766245) (lf 1144013269854748716) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192783) (lf 1022407284762116108) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 1153009475066789902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 119855827861548) (lf 1153030368069730352) (lf 3288473613)) (node (lf 12550824099) (lf 8264979113515059462196) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 1130522264061280282) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023607) (lf 1153011674492731412) (lf 2023607) (lf 2023607))) (node (node (lf 14564139161) (lf 963872583899070522) (lf 999906882167013438) (lf 14564139161)) (node (lf 105016045559963) (lf 1026943872557416544) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401323032608) (lf 124807187726392) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 9445881521099197104318) (lf 8560117995003019984918) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819030159) (lf 1144034161046044762) (lf 12819030159) (lf 12819030159)) (node (lf 8486466157489704943750) (lf 8855446074954330406990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 127558584352872) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 6789194540624220913696) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3391851) (lf 8117540260117842952228) (lf 1646727)) (node (lf 12550758563) (lf 1035930175722176556) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 124807187382286) (lf 14698569923) (lf 14698569923)) (node (lf 1153054011731837104) (lf 103363623125006) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10134659219) (lf 138547525812268) (lf 972880885953790008) (lf 10134659219)) (node (lf 103916265447573) (lf 8265123228703135580212) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510733373595) (lf 137999447359520) (lf 121510733373595) (lf 121510733373595)) (node (lf 16443580601) (lf 103364025778196) (lf 16443580601) (lf 16443580601))) (node (node (lf 14698373275) (lf 1144016568389681159) (lf 140752388079678) (lf 14698373275)) (node (lf 140200551866551) (lf 8043708259921224646714) (lf 140200551866551) (lf 140200551866551)) (node (lf 811043) (lf 138003206340696) (lf 811043) (lf 811043)) (node (lf 3293443) (lf 122055857668118) (lf 3293443) (lf 3293443))) (node (node (lf 1843361) (lf 1144037459110920199) (lf 1843361) (lf 1843361)) (node (lf 15638012101) (lf 8486511197877514797142) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 999881590043754508) (lf 614443) (lf 614443)) (node (lf 3440955) (lf 855787294031331360) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 122056931409958) (lf 9597722763)) (node (lf 11476983951) (lf 1135024762163740716) (lf 11476983951) (lf 11476983951)) (node (lf 12618104419557713788998) (lf 138001326964756) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007219) (lf 1153040261392826382) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 1035926879268028468) (lf 140749837041720) (lf 810731505810817156)) (node (lf 135802102669463) (lf 9372026952319524274228) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353243) (lf 1022425978070679588) (lf 16980353243) (lf 16980353243)) (node (lf 1007675) (lf 1044916484390387732) (lf 1007675) (lf 1007675))) (node (node (lf 10805747853) (lf 1135020364117164039) (lf 140752388145222) (lf 10805747853)) (node (lf 1597507) (lf 8486484160886587736122) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 1044959921273897028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162383) (lf 792718202181648410) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 1080990361923141637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504387) (lf 8486529214475047567450) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 122058408296460) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3342663) (lf 8560172043696106668064) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335443) (lf 3227993) (lf 747687703466000420) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1144052852743716988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920480632667160590) (lf 9298194966416557129828) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735119) (lf 6124994650483552600078) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187983) (lf 131950455947269) (lf 8117423173124600873008) (lf 1187983)) (node (lf 1466419) (lf 1135039055815114796) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1022438071759241238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007269) (lf 7010483405318030360596) (lf 2007269) (lf 2007269))) (node (node (lf 3825475609) (lf 126456052113510) (lf 14899707984) (lf 3825475609)) (node (lf 12416622745) (lf 1008923976489762902) (lf 12416622745) (lf 12416622745)) (node (lf 17114587355) (lf 1022418282294476848) (lf 17114587355) (lf 17114587355)) (node (lf 69826975227967) (lf 7305658333195195957270) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10805764239) (lf 1008926172358901850) (lf 10805764239) (lf 10805764239)) (node (lf 98531217821732469624815622) (lf 8265105228598277226574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 1022438076188426328) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178785) (lf 8560280126788628873242) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3391845) (lf 122058408493092) (lf 581639)) (node (lf 11879653541) (lf 119858981978156) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192721) (lf 1022425976460066828) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488242360368) (lf 846767998940528654) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436219409) (lf 125353251864620) (lf 1044931877553176624) (lf 5436219409)) (node (lf 31339638579221) (lf 9297996781644673400884) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384921) (lf 140754333941786) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 7010555462912068419604) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707979) (lf 1008908580172857402) (lf 1153030369009254462) (lf 50031738707979)) (node (lf 9224227824150619963546) (lf 1144037462869262432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025179297) (lf 1022425979412856888) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249067249) (lf 122058408378390) (lf 17249067249) (lf 17249067249))) (node (node (lf 855771900466610318) (lf 1026943867054456839) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5973286983) (lf 9371972923417646891086) (lf 5973286983) (lf 5973286983)) (node (lf 16175145161) (lf 140753059471464) (lf 16175145161) (lf 16175145161)) (node (lf 3457325) (lf 792721500716531744) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3375473) (lf 6789194543922755797030) (lf 1646725)) (node (lf 11068532859376786292772) (lf 981897974504865836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7852499033) (lf 1022435872199081998) (lf 7852499033) (lf 7852499033)) (node (lf 958547) (lf 140750105985038) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 139647037456428) (lf 855785089639366712) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 9298140896832749518900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029675210) (lf 138003608764448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248755897) (lf 1044938477575929876) (lf 17248755897) (lf 17248755897))) (node (node (lf 14698111115) (lf 981897977390645326) (lf 972885277557784644) (lf 14698111115)) (node (lf 1564855) (lf 8855364999165921312826) (lf 1564855) (lf 1564855)) (node (lf 1859747) (lf 17181728956) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 1044957169407819798) (lf 3383707) (lf 3383707))) (node (node (lf 3422871587) (lf 1035953265466703879) (lf 3422871587) (lf 3422871587)) (node (lf 5302214723) (lf 9298185951520720978006) (lf 5302214723) (lf 5302214723)) (node (lf 2056429) (lf 846764700271378444) (lf 2056429) (lf 2056429)) (node (lf 3350935) (lf 122058408460320) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476787339) (lf 3391869) (lf 828759093828583472) (lf 11476787339)) (node (lf 16040583311) (lf 1035947767908483116) (lf 16040583311) (lf 16040583311)) (node (lf 12618104419007622332438) (lf 124809469132820) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023603) (lf 1153049057485979662) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 1135006070465789957) (lf 1044957171689521208) (lf 10268893331)) (node (lf 135801968320663) (lf 981886985562701882) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843421) (lf 1044959919126413348) (lf 1843421) (lf 1843421)) (node (lf 2056379) (lf 8560280123490093989908) (lf 2056379) (lf 2056379))) (node (node (lf 14832377997) (lf 1144027564110495822) (lf 140751984590928) (lf 14832377997)) (node (lf 13356277955) (lf 8412724206189379584058) (lf 13356277955) (lf 13356277955)) (node (lf 65427989127207) (lf 1022435875957178438) (lf 65427989127207) (lf 65427989127207)) (node (lf 3293455) (lf 103364428431386) (lf 3293455) (lf 3293455))) (node (node (lf 810740302977712260) (lf 1135033558256893957) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14832722061) (lf 9298194960918998990938) (lf 14832722061) (lf 14832722061)) (node (lf 7584194605) (lf 8117423153333391573004) (lf 7584194605) (lf 7584194605)) (node (lf 3490127) (lf 1153030366995988512) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p35469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139a946c46122994a2e37f84f502ae138c27085f50d160d0a3acc75910fd4a2612985f6a50f49542fb5285815210ba941c14d06794a064468824a4ff1bcc393527d875a43ba93dc61f0e4d47be43f88810fc520e6378888b111e1d7c3ac887d104e47ba3adc75b107149e6256847a867b1bfc1588355067949de37f835d0e7149d637f8359068549ce37f8161249949c6361810b0615129e42f863c8943129c33e84a0a4df0fd41f88024a4db48c4935c6f30d56186c39145878aa6161a934c55b0c560eb435f8594a4cf0d6c399526586c21cca931c23d046e15d242ac75f10aa17622a6c50d0a9949863ad882ca4871bfc92147038de64974381925f90fa1d7c412888b23c549761f0861f0de6197432f872123b6132292dc881104d49661fc925787ee009292ac3ef07d600928edd1db104d494e149863aa4a348b4448524f8aba157c012524d88a21464273524b8d5a1c82924c70f0bed491e43f888110c11d3e3a78777013149168d7885ea4870d2438d52418c2e48fe3798722a47b0a4c31e523b8dfe0d641299220a4731564351860d0ae948de054825306b20a1a91ac253050d48ce361810b060948c690e888aa45f1a2c254522d90ee213242bc8570bb148ae1cd8586a453213c4338818a44f1764415886710b148962258476a44711443618519021612a2390c6f30e4148860a68342a43f209490ec88d10f9486e06b80f68ecf21743b35219856a1a340718304a42f0dfc1d85215806608dc0f1820285d30bc419042df85be19dc174521390f61e820a3c45109c105160a380050289484606e80db0d19483e155833aa3430aa418250ef8d824682839d0ef044e41ca7fdc48109121a327fccff91ff60ef48004ff9877e0f247fc520d806204bc036520b8b120f4c24b520983c60802903c6a105c54816023838507d20eba803d2051fee0f0c8034ff19fe23ff41dd8ff69fe30f041e38ff0884310841c283aea40b0f2c1e38ff2a403480490183b306fe1022901c3cf08114806210919ea3ff18ac8fec3e90bed3e96114822f1f49125e0228496a3f7011411d806ca3f30fb42fb4497843e008c1d94491892e124434651f7808e0f4c036501ba03618dc80451f58d420b9a8f9c16302ce0b9a8f8c17702fa0b9a3d7c87b0f5d000e11b804503c6087a000c00900060004027839d0ec21fce43c87f2a3df132c266865f23db172438551eb8df218343518714a3d3018426251e78732057e22584ad08ed056e0ad815f004946de22886fd236e139c1fb83b0a3cb22343e951d3a3a614ca8f0c88d1065476e3ac888ea383042c0e451a3a346139a8dfc3a7004946e62a886990c0646fa8d5c10b09452bbe15582e695331be4281871a8fab070c13881c08e3f2a648dc8c290e3e1d7c40591c10faa2ff427d814f0df2478428c8be323561be427d91e108921364256861123b610241a5838b15de1a6c23351d7895a14ca3eaca99237230a428187d4a3ab15642b947d598562a648dc8c292382475437c87d5172205348eb834f067a0cfc33b85e30e35475e61591b9185247048ea91a986b244223eacc2b153246e461491c12352223c3ac88270faa475437989fb049e475c1a7912906560cbc0d481bd037619ac153813f1fba396c79e84c9015e044c07d83e1013247763c788750ef5475e6158a9906a230ac8dc8c292382475488451c38d861a328d4ca9923aa1be489491d7105a1d6c3ed91c3172246a40a683590679470e12783512385475e37991d6a3ab1bcc1a4834b17222bbc127835105420cac3ea87db0eb21d6c447882d0e4a1c9c33291d4a38346e46148c2b238213ac5fe51c189d21be4379814f23ca477444787590faa47048ed51e589d247861f684e2a3731814615871f0ebe21f437986930e0946ae1f684e48e3f14a461587d3104a222c8f08c2923ca1c7c3a5912c8e3f30ac61491e50a521bcc38f8bc10c3e1c9c390834f0cca479c3a583511b7a2e448d491b88e3f479437991ab0cca1ab45f18b4902161c7c393834f23ce02a40e451e78276053c5fe84ed09951c7e5a486ad17c6042c33386f30ba21c7c195835f01522e440a681c8a35747943798725069e02a48d58bfd0dfa053c1f981c50302138a8d5c6f30e42173c27691aaa3cb1bcc8ee8bfd09da475e8f18bc10a422f8c356844f23ad478e379861f07c21c8433284c8a3bb1bcc28c851d17c62f0435691dca3871bcc8e1832aa3c31f4c61586f323be47061a4834b17222bbc12783512381477e28191d8a3bb187c39051db8df218441f6871b0cea13928ecc6f90c221a7438d51d78e4247562e784c88fcf225c1b9875d8eba1f9a8e9d1af1065474638485cb0655473e1c980248a2b1bf4228851507e6139a8e6c6950c0a1c128e5c6f32395471637991c50ebe21f48de87d50eb2223c8e5c7250e4e19742e28704a37b0cb433091bca393223c8e3c8810fa9471637987d311160cb48e1c6670e494706150832aa37f07d42b651bd865e172c38251bb8de62094413875f0eb221f444787030b8a1c828dcc253068546de1f9845109cd215e4408856a36b1bd422684ef099146ce1bf83cf0d3e0e5a8d8c7e1235f223444551ad8c0a1c228d5c44d099146a61588b48a34f13943458340a34b13948d1c45708b200928d0c55b0c5a08742ca519f870a0eda8cec6bd0e71466e03080670539) (ReplayFast.packedGroup 6 0x36746d683c908e64b6c25b5309a61212fc03680c52606121c6de5309882a1bf437d83b5260603140368dbd0986149a983c487091a071a409c813096d4c1697192e10dcd20760678475096e03f440e878b90f21e2a980c4c300d94bfe95a882aa5c304cc97052fd8bce18042d785970aa217c40208047085a4bf437092ff26064c02436c88110da19b2981cd9d1b16105c63553018d06010c0238679094a25746d684751b154bfe0218ca6a5fb17c402085e7008e10b402280430dfa1bec34286790ce21b9c18384ab1266245448f890b0c364bf425d890f089e0e6c97552fd9266245c97dc4ed0e054be623a895ca5ef0744394c7290f1d1e1643d8784a5eb13bc5fa52f3a5ce1d8a978c0cf01f9160e2f385830cad484e909876ea59f01040228284a59b1a64437c87710de19b2965c875103d47de3cf89e190f21dda409c81f0e5321d43d14583a5a216bc2e085970e4e25a433c867110261b9c96791f7063e04a418d86ff109e158410385830e51213e1a88b088b0735a413885828e531bfc1a68a9b13c22bc22c1c5510dde1a0c33c85f10bce160c394884f2595160e355861b0b061292394c6ab0c3610b42c1c3990e5249442c152cb8dfe0d3456989e114ed213e355861b0e52224c433884f253a2c628fbc5c10b5e19e433886e7259e165c2a886ef0d0617c42f3829b259a01b48fb834f04e2010c50284a5085a186c35592cb13254b3e37d8a230dfe158414d806d15460c7c1a6820715f227860fa8cf090274b442e089e112d21bec51192cf1b7a16bc255828d0e4e0a6c03684bf10254bae35784772452160a409c6fb185a2fac35786fd0a4e301c2268a230dfe2e6c2f885e7015210b41cc83b306fe11dc20688130112223455187b9049e180c13052cf92d24b442e086fb13c2288c26192eb00d9278696885af0b82165c393855112d217c44f084c309764b3c97886ad0dde17c42f386ff0082011c4a98a0506a210b430d92cb8e524b2c4bc52f180da031c6de8539081d4bb640192e790f61dba967c993259d34769738d6093c34b4433c86850dc227844b487270ac24b446de85c10dc216bc37e86fb0d0a1bfc33892ed0a4e34741d98023259e04c410082e525df0d346b052ed897e4b3a971c13525c303240364d1d8be2179c65fc0a9085927860218045060e24aa4c4c5b50ca125a62f388278b7e1942393cd610cf219c468e86e70e4e209c09a8ce6904f1c9c33886791a3a1b942df85c1104e339c2f885e70cae367496a80c900da47dc0208d8b085a31ac20b89688e4f19c433c8d1d0dca16bc2df85c10dce209c39386fd0bce352c08f92e10cae367405e898909764b8c65f4989a5aa17c42f384c525d601b48fb804113c226246c5842d073625a2975c0c725d214e46de52e98be2103a973cd9d017a352c08f86710cf21b942df86e70a5214bc65fcdb51b7a13140c4818702ea11cc2458c4b190e32fc653802700e2034401d808d01fa4b963b7887b0f194b8633886791a3a1b942df86e7104e1c9c31a805b098612fc0988c8700521bf437d8d9d017a4b8c6da92e1082a149c6de52e38a5e13bc5f652e19b3a17c40ba8189197e312c2068071072e02341bf876f1b1621ec1de880308854b7e1c584669347268c4d0806c9a3b4b442df88270dfe4b7c9708d3525aa0d3418f82d51a06088c68e829b23f54b86112822b1a3a340c16a9214a5bf179c32b92d10dc236b496f8189030636d42308c86a5bf209c96892d50dc236b46ce83c9051a16fc18687270dde17c431a8c4b004e02e496b840f09d21a4c1cb870706fe21fc6c58881007e1f8c1ba81210a624b76027844725b34b643b252db888e207c96cc87510094b5e2f8840ca5ab17c4969c035005e1032968c5e70ca14b362f985e723f601b4964c04105151ec643a87b0a58b27c44fa806c904f1bfc962834c8e4f1bec61386ff171a0d4437e8bf90dde19e433887270dca1b9c2cb85af183e154c30d86ab25922ef41f087291126223c4338881109e209c94e8bdf0976303422684eb09914b2696485e70cf219c439386e70dca17042df85af0cae27b44f492cd259f0a6c03652cd93da1bf45fc85f10bce130c25f8c0d09d636f46da81bd031210b4206837f07651c9e2f38657051a0c3437d8c270dfe2e341a886fd17f2179c32885af183e186c39391b106dd4b2e44992b525394b2637d8c270dfe2e341a88d68a58f04dc036482d8d5a113c265882d10761f6c44a832f0ba21ca2962c6810cf21a842da86e505aa15d2961c627050d47b68da869323d94b062288387075d4afe0b381751fd14af615c82b724a9499e37d863124cd4aee3ee87e9105d4ae637d86b90c521cca8f0d1e110491c9e37a8726902f21dc40b47ff90761ffa95bc7e90fb94ad6433884e8e4f0d4439352b3875a1632958c88b0fa61c8e37987230cce0caa957c8350a694ab68f2887ca55718ec1468282a553113c26452a787363622952c6890bed4a8e44088348ff322343fc522b8aa648aa950c6ab0c361c8294fc5ed0d0e139294ec39b0b054a6e1f48408a5330f5c03652598dfe46941a091a7056e0ae492c479790f21e5a3b3c767009d469637f85f504ae09648d247d190621f4294bc44f08f51d7e3af87b8a52b182c32852938c2e1c82948c6270cad216642c85d8a51f188c39852578dfe1a2c15b82b924ae)) (q (ReplayFast.packedGroup 6 0x1bec94752638ab2498a90dc0312435485e0239216a46f18cc91b53458c3e492a926c6fd2499051e37e8146a41f1bfc9074421808e1082904c2372411482e11e920a843f011410f43b3808e0eca1dbc047076d0ec602383b0875f011c1d743b5808e0ed28cfc047233d1cd637d87348e671bec39947378df61cda398c6fb0e611ce637d8738a33b1bec8ce420180660802271c6fd09c5138637e84e086871bfc1a144e78dfa139a26fc6fd09bd139637e84e48e2f1be438b41ed8abe07b21c4c55d071116562ad8594821b010c08640f7806203da2bac5590ae915de2ac85768b27156c2c945918ab616422c7c55b0b1d16362ad858c83ff00cc0ff42078066081a101c033040508160198204872f00d41cb433b8dfe0cea19fc6ff067d0d0637f8340a39b1bc48e645798ab215e238dc6f90e351c6637c87188e2b1be438a47138df21c4a994c6f126514c8e37893228ae7181c2b9529f8dfa4a7a8d9c03523651d363a6800e888b02fc22253438a7e1312222c3bd08894d0602780f10f0a1d8a99fc3b30aba0e1c346533d8d1a03a499a533b8bde096412b868d2673114c22a8024a66f3f8c8908531224d4cd62f785ed010e493a999c30303760c1a998cfe321ba0db484a532f8c361612996c38507614cae339867b0dc54c3e2ad821d261d4ca637a86f716f54c9e34f85b50dc54c9630181f504bd4c8e37a86f3180d4ace35a86250ab616bc95946ed8dda4c8602384a0a63f15442a98c1ea62344041b69018a6171aac3568be4a35714348d552a386364a8a376c6b50942128c1c383b08dd71bac33786eca6034bcc2a752fd814e021a979c4c126014ac631283e9085d4a8e18c806c9d431adc2e083190dc938567518e15082e3a82910c043008a0c2a90ec6250cad44e635b831b02060c123eec7dd0fd24bf243fd2a310fd1f4e378921c8ebf1d7c3e94aef8aa220f43e285670586165c18686e491cb1a4430087058de21c12445c55b261d210e3588c4a8daf210c01a85730dae23bc6c58918909b16bc32846d78dae213457786f1006a15cc30086910e0a21f4446888b1b16239489c8351120944e6019803520964c442d7913891cb00d42b9834f2622156c35992b09117222c4268aef108623941a68351221e238435b930a909b210c2c192211b16213449752218c4e240c358926511c12bbe577884324421adc47052218dae160c42192db25e6094c37880350ae623bc34886010e0a21f4446888b2616488415888e0a6170d3c93588f70ab64ac296dc6b124cd210e15e92db10860d346af52db8dae0af402d805d0b06210c1a692db06424c7a96dc627006a15cc35b926526164b6c4f8894106a2443a96dc03325b6410c88781f506a2229a986c7c90f7f219c3df530b8d2a00d42b9834f25624c3434a80330c024b6c936904303ea231a96dc0332616236a421c58304a64b6c1ac88430cfe4882421c0350ae6246402d82bd00ba0c8412986d70b06210c37286772441210e30086f10d2a1c144428867108615442cb856703ea228a986c9f1261a22fa958c6270b5e163c13592b0a63f00c4019931da0863b8416090dca5b7094c2c192daa63700bc01a8412a6330f848da531798ea33bc1608d3695df0d1401880330d422bba988c9190d224c42979c0310066240c35092f2a62b46c41b853138f2e0502988c919123a180493647078de21c1a987c5af0d6625a2986c60524da2772985c1f520854ac62d786210ca548763829159a43a4ac289cd1590ac644e23fec8670ff949b6378926d0e094c26241868ca6070aec3464d8b8d42362a97ec89724d51b5e36b8928a5e70aac1a282e6a5df0b0c96cc84310ce1f2236bd2d90c4e20742d78a01006a15cc4f485830dae0a3432b46d791aa180c2cb85510dae362c48086990ace210443b87bd04be0934127894f25b70ac41a992208daf1adc30185970aa219dc34786d70ace20f4420888d10ee21243de825f0ba2093c4a7926706a6287c18186ab0412161296cc8d5006a15cc4f481f512024b563508d8b12514b4612f8dad908221dc3de4d9d8bd6195a6c5c03100660aa418b82e49af707d46774d4b8446346268ed2f3009d340e13482710685023e02792f3011d339e31286509897188c39949698c42163a426c6b10c460d943994825904a22344198532903f1ad425d86e2903b189c32845738ab215ca3d3c84d10ee1fea2b9c69f0b6a15ca2c1d2d50b051dde43388428edf34d4681825b18951d3e01c874e813700e404d476590ea1d940274727901207443ef87a6888b1114377d2d9009d160e40e86710cf225a496885c10bce195c393858325fa4c142d785970dde1a1431a8ce70ede1b843bb806d0262207c653c6910c02154417281ef0ace1c14643c84110ee220a40fc6ff25dd1dde6a5811f1b3a02f403080c7018a312c635806f007202643bb88790f3e34740e8476f9b3a19c433c930519ce02f43738dad079204842988445100a2004401887510f221ec40f87770ede12dc2398ca707660dfc6bd802d08c611746438db5241a06140628c4b18d601bc0464ca79b1600fc23a8ca7025201b406380c5189631ac0378098903b19c433c896925a217042f386570e4e160c97e93050b5e18d420a8d9d19ce02f498486e71b5a0f24090853125b60ed49818d8b018a00fc036920d0252321c40e8ca6a5b7) (q (ReplayFast.packedGroup 6 0x16046d34c5d8dba1952628c3e9082a10bc0dd81b5035231446308cb71b1e35cc68a8c9d19b636a401c80b300ea026401683c30452044c9e14c5198a20f141e683c922c5314662e942d191633146688c5119c600ec08b8229005a02cc9e1809a98bb335c6888c5d1ade3664090803d045202bc04d802d278535c620a81bb035235c47d28cd51a1e35b467c8d9718b6048401e8229005a158c057942e9f4b50b46618ccf19c23e946608c89189e00f40168563022e02cca17c7630f6e16a2a16c0bd024214c439384429ae3317c6c68d711a26369c64d8cd9007202cc016822902261bbaa15c60528531a4c38254279f86430c29890baa84b13fc2a45423a672128aa10c0e90049468e1e791a2a83f099c2fb41f783ba07daa0ec271085d2b6634a8ad8a837157434383b30a4210bc0db84a2a54b1bfc1298633254a0d02a0cc39908fd505e9188708a80f0ac4a035415889611aaa09c0f128231e143c6540f8c5617daa06c7c70589502e12993d0a81308bc3b3540786a650161298342a8071a5c437540195ce302c0fa8a8aa7ff1a7437153db8d6e4f6a9fec2b106a60cea9fdc6ad0e494fe610e830aa7ef19942e784c8a7eb0c5c57a433b84a60cea9f9c31727c54fc644a888727df49fc39285c50cba1c2a9f6c5eb06854fae158868ca7b71a849ed53e98c561afc1d6858ca7cf07d434c8566a7cb1ad437143338e4a17443338332a7c70aa490353e1a4f62d7a9efc6930e0d4f7634f857890bb1af4318885ca7b70c5c37353d985520c5c17053d783ea0b0a9eac6010c0a2a4a9e9c44d09954ec61a282ab27614f461a2920ea79f1afc34653cd8c1e4f2e35391d48ba7174c26453c98d2a4d7a19dc34302ea0cea9e3c6b30b294f163b5887ca7871d943bd5279889649e29e0c5970ae94efe7ad847522e54ef615582e2a7771aec39c51e78d5a479a9dcc60f072d4ede127832ea76b0fb427c84e4a7671a4c256870710fe14d29d8c25306811bbe3778442a75f1804348870aa73f11349cf53ad826601b2970c3ed25c14e663599398a74b1a4c35684ad274a14d29d5c69523754ea63028704a74f1a6c437539f8d2613bc8ddd35923761324447939ea74b20d44198759235e4e8e38585c50e414e868d784c9273f173c39053998b5a4e629ced26109954e6e9188704a73318b42c6539783ce07fa9cac811110d4e4e1bf83aea65f4cbc44344fd89fa4d429c8c6290d720f441ec858ca71f1404389538da0124e2e7ff84171c6d4e2692d84c8a70f18343518712a70b0f441e986e2a707403c7ff84751e2d4e06307839523a94dfe436888ea6fb094c14553558c1a4d529bdc69d25e14de612485c2a6ef13b425692afa6b24aba9bac34506814dce8cd9371848a0c829b7c76326db1ecc105536b850e0a24128821ea6d311dc40b8828a6cf08a43b2536585420cb29b1d311219d4d8690f870aa6bf1814385535d89fe153a9adc4f908114d6692d875910f54d5e07e878b0ea94d5635191d4a6a70d2438bc5010e2d4d463088712a69f0fa421447318c621ac439851e1a3c214d2422c81110894d36308934b89ee1c4a9a4d21f0e0d4d1e30887148e33184438c532f8eb614ca8ebc4f123ad4bc630892eb8a061c4a287c62f0a1e1cc2970c4f509bd4aa611f8206a53b1a743725265848e170a900c44d23db0f8426451d188ce46f64068828a36f21f494091b4a35b114426f51ab8d6218bc39847fb8ff6469e40b8476885717a421551a386fe0eca681d26109912bbe34c8aee888b00fc222408f804e023a653c6f1194d223637891d09103154c975482d8dee20b243dc6f123d921e637e91a290ef1bc48de48758d5e4a72439c047240121c602391b690d71bfc8d348678aa64cba432c6c32355217637d926490b71bfc681485980764bc2429c24525c1212637a92a890831bc48d642e982520ba241fc0c705390cbe37b832e8acb15442b240f1805203c20fcc02b03f107de01581f6872300b41c8408b804e022a046c027011903f601d80fc81f700ec07d40978072025a04cc0390131027601c809c841b00f4106420b807a082a107c03d041d0e7e01f839e873b00fc1ce47258de61c922c2c5530b091eee44087ba9077220441f476b911a1daa3b4c88d0ed1201e4468848801f2174007477d90ba1df23fac85d100d1fb642e87f48ea721d43a947e990ea1fb23dac8750f691e3e43a878e8f0f21d43c347c38fd21f0a40dc83b1035204641d88109063219c42c437d90ce0df2411c86710c9078643b81e08f8f21dc3e3480d90ee20323f8c87710811f7e3ef87f090131f7c41147f78fbe20223f5c7df0fed1ede41888528f6720c43db475190f61d423ccc87b0f311d3643c874c8f5721e43d9466d90e619b23d4c8710cd91dae435866c8bb3216c2ec437d8fd60df20f0c7ab03c11da63d481e0809f1dac02747638ed2013a3b0c763009d1d563b0804e801f1d5400747578eae003a3a9c753001d1d463a8800ea4f71bcc93d432b8dee0caa199c6f706650cb637b832c86631bdc198470b8de21c2a384c6f10e11133637a84cc89a31bd426844c98dea1322265c6f50995133e37a84ce8acf15442b3456b8aa215aa2b4c5510ad115b62a8856ca65b011c99648438df6210a625c6fb189525a62ad8968a43b182c90e531b8c164c6a2c1c6f90b054b0602392c0a51f) (ReplayFast.packedGroup 6 0x14c46aa5509845e08a46744cf5805a00ac67a550787960f1c6b65505816a02f4620550385b231aaa80cd970a62369aa75c3d129d5368e6c985311b4553fe31b8d2ea9fb484c0e84c6b8ab2157c63554fba3ca1f12667c563199d53e608980fc992f00fc01d8c96a9ef53dc298852f1b3d53de6c8852d1b1953d66bc84631b5553ce22784caa9e315642ae8396a9df15642ad937924ca23c2a76c7b70ec553ae2ad855d090e0ecaa74cdab1b3614c467254e78b3236faa72c67b0d120d7c18254e399fe320c1608d46a9c3223c8e3832ca9bf15642ad805700aa170aa6dc19f0609535e6a3836d1a6134f667685631a79350e66e8d4306da34ba9c2c67b0ce64e12635c241040523c66728d4906da34ca2c5c5590ab601a403385c2893b1a8c38d44958c5e14948ce40e180760384713426f8bb6178c14341278256123408640e181c21a8401e8e4304de0bd472980e1007e39b490d8e1d092a39dc8d9869f0daa399c90a81271cfd125690d8e1d08c6399c070803f236639b2137c03f1cda09bc24c8e7c876f1a8490d42fb86fe0e5a137c26f1cee00fc736803d1c86482c17d94db02190bee07080d71c3a00fc73691b308c6399a137c03f1cda00f4721920b1cfe0384095810d01ae1a848d986d90d3e38747338e53242a049e71e82c10ac623c2070c03d1c8600fc7368c6b18d20384095848d07a2049c086802101c6162c1d9412780860bfc17d82f50dca162499f40e1893a38dc01e8e43007e39b413794d3007a390c01f8e6d18d631a40938021003e038410f849500d60eca093c127007a390c01f8e6d18d631a40868495034207a4731821f047208ec72683671ca509be24e8e37007a390c01f8e6d18d631a417e82ff05f60bd473192190d1a1254729838708b60d9c0d18e4d29ae0edc1f9826f085d535e01e821d1c85127601f8e6d18d631a4a6f849529ae00fc736803d29a6390a24ac495093a1a32a6fc03d1c86537c01f8e6d05f607a4a69821ea9bf08e411d94dd9c9a0db472954d98f421e1407854d7807a390c01f8e6d29b2482ca6b94db82521baaa6cc2ff05ea1b9aa6bc10d2416007c37594d58476087aa69c5890b161b8a90dc125243553460f181fea99f15e412191d4a99b031c20654cb8d921b4c34654c9808601040e454c7a4ae531a279c3ed09e6138aa63c16110f20d0a92bc68b24ad21e62fa825704b221e2a62c44f09a1530e1ab919ca9830fb426f484d8c422132a5fc77d0f3952f635b83048cb71ab4227865aa9774e6c39054b9889e52da32dc4ed2375196632d85db0cb121d62a98874a96f13b4a5ac70b2967487c8f654b18c5e149493b54af904a47b2a56d3a9248e494aa55c69d0e764d32a54cfbf1fce0d9c7e654a7900e21f292bc4e707f2495aa52c3ad0d7e127a939d27302c217d41a151ff8ab647faa51c4ef0e0552861c58564a7d71bfc9f5549fa35e4a82a4ec5990c2a494a970c50525c1526e290810b0941526691f85d10655525e149825ea92b1afc2c652538bfe494aa49c8310f5152461218206a91f185c1a88eb2a91b0d441278da8a91716b4374548989da521e8f69261110e1c22a42c39b1101520e37d86bd29030aa4346547f85260dbaa3ec24f065551ee41d8860a8f30abc07982e2a8ef16642b254758cfa1ba2a39c6b7062e4682922d2450e4151c60ab8451276951be278870898231c7c608546d86c60432365c6cb09d613c454146d78b821b5c03646cb94f613bc54641018daa1b2c346401b803e006c0809422a81f0ecc1d79205281d51ae08680e381c6038434647818fd61e02a34c62d05055186a3087548827104c2f0840a87ff101c1ff85f68e4f02f43938440a8cf0adc12b8340a8cb16041065463817a1e8c0e851fd872e183c8fe54618f1603eaa2fc5e30bea103aa2ec2d901ed10c63f58794885710ac218545b807e00ec7a754598c521ce2a2bc5312321515603580670989002e07d800b0415514e3b8808ca8a3176c2f4840ea33318dc8cc474f80ea1d3aa27c3c10ec951362fe944b8d2a1c12a24c2a91add48be361810b245e49c2a23c6c10c5a08742c746a58d4a1c6a184c22d005600ec08a876686030c2433f8300a88b0474067944388ea03f2a20c487098950fe319842e81cb0394346543d83ce080aa1dc60f28731a7c2ba42f788e61312177c2f705de1a32a1bc56f072d50d6a0f808aa867001404654318f561eb2a16c37f234616b41cb541b80de506aa0fd2e70ef15046078941101f950761bf84a8a837026494c87788f37034c0a180fd0f1e1e6a94cd2e701191c8e8d791e50e4546fe3f187e1238e46bc3914fa58d1219ec1834eb38dee198c41887d911261c8a331c6630cd236a691f8d99a3920caa6c7d3392846127c08491be9ae708fc1014d71848208026b7c6b70605345634984f10e0d317601a929898a318943058c5118b9344e27884ef17dd344622d868c99c7321c2b24c9d8cce0caa628c62507d2507430586250dba195413886250c161b7432a8c9d0c6a338c688826b07d210b429091a318a134461f4941e99c709ac4454cdb81a603ea66bc0b1015e3efa668c0750131331605e80b31c5932de014802d00563aca64ec6dd0c16189432a82710c4a182c32a826b048a15642af820107d21894216855b0cf6506c1e783b9085e18d46b84c8b8792365a630cd7f1a26)))) (q (q (ReplayFast.packedGroup 6 0xcf63a0833cab070d6cac1487990f2495c1a051cf8d4e473a772c4651dc958461a185eb0bea1ce433e84e687fb0ff420285f6a80b0d6ca02520f87d24a12423c56324a50cf619e8747185e58446138aa3108e483ab0dc6b30c5a1652b08c747154630bc19e8c27108e0d1457c48478bf651ec616884727ce165ca238b52abf7176c2f48408908f51ec61682930bf6211c3f887c310c64c9412685d116a60d4c95550eb87aa0e5a768d0f921d61194768433dac2257ec19e56198b5a585e359858ea39f183c8ea91cf0ae90cf60a6833d16a5483e57c8359241d585602787f70881584e0f795738d3e16b4ab95611869257b2b07c13101ed583602383ab0049582e2f484e6ac134824141828b2c0f08fcaf856058b3230b2a3dc5fb0b325274a3d93e6ac0713fc2095601900e217aa34c21d28d157fe123829ca7f31b049fc4fcf9f9e0d9c1b48fc0a10318b410c81ed2922163a7e7d08106d63f3aafec0430082071aafdc501093957e602292c8abef053419f55f58bfe0982af9c6f5089a21b2af8c0c5053957be0a695e2a98f058428494c6abdb579c5a955eb903611faaf4c511015207128e7c1fb239d533e2bc94cf03fd579e0a69406abcb4ad42c350a9a1863b0c23190a8abc70ac41aa8342a50b18cc942527584a649d2af0d24b089e4e2444755dfa4a6577642a885ea41f094c90740a1814210aaaedc1d703215766128821703d91086a2390ef07a64b0421084e4abaf18043488566abab0fb427144e18a1213d4ae9815b09c2138c22c83f90049574e22b83f709bd519ea338200aba317ecae6875f2b35573e3a086b10e6557360fa824f292d4aae3169447043a165c95555b790fa1744adb55cba1de511cae4c3d3075d4b8622892e0ab8f053c27355c58f8622229cdd39b247d566e150947c8daf16fc36b4d8f8a42363a106c22904190b6e09782daa55f13ac95753b389e24eca99dc6ff26754cfe023933ea48f17f492352f781a64bda00dc05b0035198e2e68662aa8f00ccacd426582360992aa1c0b32a8551961e79546a887045ca21542d815a506a9acc22928c91da61eb942c8aaf13bc9ac41e18aae07822aac5570ed10df62aa837cab87031cad642038486080aac6c34b2b19556611e955883ef088c0fb545d825e5172a24c317289121d630e8874ab8308fc1004cd78166335a662c0bf19894f562fe93d490cf1aac433485982222162adfc245107d13f63a384fc81c300e407042fb879e0bea24ac363092956f61ea94f0a8b31ae4a2c5393879e4e4a2c1c5df0b05485e1e79216a41300cc90455bb8c6602a41455595855e5652947c6b1251d56e60ea81d300d956de8f2832aab6b16dc9c055b387da13e427155b18a064e1a95dd2bb066136a62e285cb1b5156be3608594a58f091496355ad847e0a72ad5c23f03fd56a6ab98396ab4f1afc2c955a58076045c3b253cb83fe4f2c10055a380d60194313829cab431acc2c64009873a002404c559f89761282acec6330859080e2b78202ab374824aa286a72701566600c8396ab2f1ad42544085810a020c2fb5595855a0092ac9c62507d2182c2fb4c4b8d76312a947c73f251d564631883650e65563e15682af24dd563628186a482a7054c0a8c151249d491e14993a9248e18f227ec69d09f9562e33a867d0dcd0a2666880d32ab50a0614485eb050156262a9861510a9561e6168b53184e56162d69446ab07094c19f449d8c1a1272ac0c89724fd4ee69dc840e8817102c207860f05f555fe3bb856ca8ef17eca3b528d8cee0c128b8d28d1dd139d673a917b082e45c2abec6210b1955ee272819d09bd55e63108654a35b14648d65577a5ce5532abac6070ae9039e3bd953281cb039c072555380de554a9b6d36d0f2555ce3078574aae30f2c9a0556f83ba082aab6c02d07861d9aab5c3d100d9550e03a9542aad301c401380bd022600ec94cd2990ec1559e36686d924215596a7e808c90431d9c41084b6aac74f0c66855618076557e3b387a503a1038e36886c701c5557629781d0a6870f4409a84872685514ea279452886303f4218839eaab7477407d55598b12087aa6cd4d903a1555e1eb8396aaab01bc04b5553815a0232aa8c3d50989553e05c954d80e2023297bc11325ee03f2421c2f504760c8239bc06f015a0262179c73f10850bae17982eb0d191cd635e87348c5f18bc39b544f807e513aaa5c1e70575552635a86b307650b6e07b82cd05b61a32aa3c37f23460ebc03dc62b0b1d01e603c807b0bed50de1eb9436aa8b08dca685543882e0262aa0c62f0e7154fe31984288e470d44127872299cf181c67344278846109c2fb553d84d209d42fb426581a20b04078425d84ba172c132553b87a61624996420d807a0f042c087630f660832a9cc11301a64bdc07d51e980ca47a20fcc22303ba07e2a9bc249048215d2a9ac60b082154ce03a80969bdb37b41b48df0aa630da46a6552f88ea3292a96c83b109554ae690836d1a6d54a603e924eaa4f32d42988cb2aa4b0c5c6355523808601147d254af889a52baa90c3511601547e0a5924eaa3b02bc62d551b8c6e3352a8cc111019e03eaa8bc771039a1d92a84c8231055541ea838d770786365a6a5d5091a9633faa8ac121023231f2a89c2f5043d5446038808a9ae715642af8d72aa1f02fc0588c5aaa1b069c145550b9aa6) (ReplayFast.packedGroup 6 0x2a1427783e106be4fb4af487d0ad335a4c19e869301321d04b4e9698ad375a6c570569d849e174412681d70d2617f4382887d250222144118883150a13bc22684cf02760ca41af964d255629e4b478a9cad3713bc26756998bfa1c1443e91e50cd2075c44286f106560cbcac48831054204ec30c96992c662b3ab4cc1d72d2d5a362fe870511121d7444287bf05265a348f7569786be57a4a24821d17895a4e19e86930bfa1c1443e8741166a5a4c1f08b1b2d2b14449075693a50246d459a5691ab2a1a32b47c6930de25a2ab46c26106e6047caec568b889658aa210d5cb0842574a334c5d50cd20caab44c5972d011dce189877301195a1e3a6876c813358c404c547581f208241854099a8ea1d0404c8b7cacf7165cb3d5683811209826ffc3cb1bfd026619e86930bfa13bc385887d250251d404c834f0e82075cb30813b2bd24c645b15475a8ea0262b40c6b70d420c5c374567b861a1ba2b3ad09f210558be2b18390a8eb0d3ca3a8509251551d619e874128ea579cb17566189de4f4ab17c5fd0d261444382887d25022cd498c8b1aa8eb0534a03834f029a075c0e19275057251d427f962eacbf0f2caaf562f83ae1522a3ac4c309760432976c4ef099937fe05c92ed01190c3e34f94ce81331d0404c895512ae0c3c19e869314b60a4c9d491ef11121d741b98dff0a122df26ffc693275221f494088850bfa37fa04cc30f0a1202629e8c67528e94b7e2888b1a81330cf42fe87410d2614a496f84ef0aae1c2c3f188610132221443e87bf250248048da85d70b9e0f9c9e88a4b052609849299247016a02341e592eca7a35a041b9537585564dd23e8c5fd14d625f414991ef0fa20dca96fd3d116694afe1e5876489e719d4272430f8e820c3c279962f16f913ce187833d0d261d04279967b27a113ce187874109e62cd28d4c4ab25bd0c3e19e86930bfa59d438588890eba1d041878a5b052647bc1b989570d2617f43858883101a11349f6887d250222146ffd1b50fa3047c14988230f7e175c13087d1292d0c3e187967501330cf43a085292cbe0ac435b86930bfa1c2c226887d2502221441184cf2c4a173c1f393fd280e4a0c1a9816702da05c495f92211dce37fc08c80b5011a1db43ba89e10fee026473091a90c7618f41e58440a3530a4c14a958711b62374535808f21c2028c1dc92a28fa302d411696608ee71f443b9433f86b20cfa187c74116165a0c226833d0d2617f4b3a870b11121d7443e9281110a208c3df87410a520dbc1b9811f23520c3c525968712621a4c2fe870b1106203422693ed10fa4a0444288230f7e02f4b3091b4a35346a41a28aaead0f18f42e885cf04c2576426751a989fe46a2b42ca970b322a72b41c7412d030a4c525567f86b257a23a7c74f100159f633b867f0dd159d619e87410d2613bcb3a962f27a159ee1a9928aa7a317f45be825305620d4c9e88705150a22148f78823061a35bc10e954518021854a4e925317f659e62cb943aacef0dbc1b983cb046a02f408f955eaceb58bc59a44f382ae13cab38c597288d599e02280470b2958962269624acc30a4c2eb85cf07ce57d4929863d011a0f2c68e565f8276501a84fd661213d4bb69768440ac27078c183547f8c621ce28f7d3a923de51fa8fbd1f703a1576603880b52ac9561e1b3836d1fd1504ea0980faa9b3034407854c381a20464a6c53ed805200b423745d9900a1fa41c8435785620d5c9f694c2867b1d243a087472bb20cf4b3386f70bb22be434d82a12b0e301c9708beb089659c455185ff049e597c3ec87d70f7e58acae6825f185a584c613565f849e0a84198813b2c59561e19e87412cce1d1c2ec8af90d36576427f844d2cea2a8c1a685ff049e561c3ec87bf1046573412f95f5184e07bc044965eab0f093c2ff82a10dee566c1988b53069e04ec0eb95e92c9a06445e58beb011218641f095f50f7a1ee4b1588550aa2561ab3ac7410e8e59c4aec56018aa61abc3b545d98e8257643a385d9180e2a8c2ff87472ce21a845a98317029e1adc3a392e117d613fcad9853d0a0e10843748bcb185a165c30c88752c0218ea2ecc7412bb21d1c19e9667089a1764551565f8c1e50e4b0f8597179657ae30c863a8bb3093c2ff8a23143e1bdc5a9831705520d7c6b794732466087410b80f9020e2fac61692550c2a1764b2f8bca8bb31abc2a983e1073657ac2ec5673823e0f2c393567185262a8ab15c5532c5557663a38c2e8eaf1ecc3ab530385665762408c02100464c0a3e5c8110f9559be12a8251004959b61f99284acd7085ca2453d98d424f62b34c6c905b5599e3a38b9aaccb0d7c9fc566381d611aab30c3691f85597e2889284acbb040c09c565b871602242095659813e032ab2bc6030ac959561af964caca7154c30e8830aca31144346564f8c3a2152b26c50d0216070ab25c0230726533ab24c2b50049591e3608592ac8b133c2eb832eac87175c1985641872e104aac6c6112b1958fea238a9cac7b0db47f0563b817a42eab1cd447172958de05e92f6ac6b0e2c204563386be57a2b18c5092c5f053c279562d8a1256cab15c6af10dd58a631486b90b1d0b1607782c4ac4f1d94a31562587c2133ab11c29306e55886128821903d9102e20983cf0815467631883612339587e1f4840e867b1d2419e561d86b2502a8fcc60b23f1)) (q (ReplayFast.packedGroup 6 0x5e660f7825caf2f113c8f65795adaa21f2bc9d5d7190e4ebabc8c60b0cad5e3e91c95450b1d5b5637a96d4adcb1bfcb72562f878e58bab25c60f2c9547e637e91f88037014c00d54a18c0e5282bc6c6ad2ea94f3e37e93ce8b0f1aac2c3577d8c165b0a0a8c5ef02a159b628e966ca7cf180c9f3486b89f60d240ab83410cee5df4435578b807a5182977c60327ce07d4977578988ce0e2c9aa56a18d725a82bc3c40f082651441f5955725295e163139294af07171ca255781a4b6212223ec03f007611f2bbfc60d2d351d7e3af832aaefb178438d577b90465de630c84370c711e6e03a879aaeef555c2065775a5025a9aa08c11128215dce0a781c0a823033ca0857718a261cc2568d58d15a15d6635f9758aedf321c385550d83525432bb6c62508595dae21b863cad97185c31c54a18c425b2a428c6550812165ca50443b8876106a3d7c7af10a15da637b824f0bfe20c2bb3c5110a955d960da818e8cdb19b4baa5763808601040e0575d8c665d72bb0d2b7112e1f6c930844f247e173c268575f8bea0a12baec0a905095d6e0a48024aeb30eb42545757886e14cabaac61f247d45c68b89150aea71afc316858eaea318842c8574f89fe152aba6c5e109c55d2e1cc841a8d4f052c05281c483f7183c35391d5072615d40fd91cf267256540798149021203a2ba4c09107de103a2f9c5f3050d5d1e30792552e8e0092092c12502195d1e1c98408ae8b0a84b9f57439b524e6a9e7c55b279d52563169494ae83188435f85ab0b195cd600a9734ae7f0cac956870aae7b1f1c161573b8c164b4ab9cca53239a2adab9bc5fd0e155cd602980f69533184454c5733874e0e22b98c6170c3e2edab97c043008206faa06d40d11054f3e22893ceae5b11342258bccabcb579440c572b850208f49b55729829e215ab93c12902195c96127942b255a0caab91c2532bef0d24afb527387da13dc8d6525782c2146492b9272ae43476c925571f8c2e492a2e9c6f50e4222442e9888eae3b4824183571b9b5a4c92b8cc1f527ce4b64163571785f61022b75c6112dd553ee150824f03ea0cc4a7d82c68d4b0d2c352571590de20a4264571388d646f68de84c8ae2302a4319970fa50a5c362fa8286ae1702541455709a3ca20f2b83c6270dfa182cb6357058152071a8d3d1a711215c0e27c94c0ae03181c8ea56ff842e0c0a273c68b2c920fdc27356fd91062034235415582aa0fe4273564f8aa6593a2c3c61b0b0d4f1615093c52895598690f9660adf71b0c228810b0a32128ab24c2b32c915be60a78146adef0d448e256f58d761a32b79c7230f71215e1f988568e7b182439e871290af147427141478a32051a167c2cf0d1919a68e3866910ad137e26f817509cd5bc625483d126594c5698a926aaddf4794acd56ed82ce071a8e0c35f23815bae27b871a8ba721bc92d85d2ad9b189432a46638de6198a91ec5ff2479526637b91c72d9946861af91a08cdb476c8f646638baa19b443792b7112252622eac5d50cc5524e3019492add357cc44756e782ea05c420756e58c4e4a22b71d127222e118c77056e18c0a4e6ab6fc3d729e15b761e984a0adb7128c250845307615b6680a90fd06da4332b6bc0af2a715b562a983e12c9d5b4e22e9116ada31bec3189288ad9f4e1c1cb51a582ae4692b08c51f06ba0584b0856cd8cd221b2b65c5ab0ca949de35d852324ed5b2628f95b3829e56cab63c3ed09f259be9da929f08ae1164b3785f6ad8b182cb0f56c387d21032b60c52f21715afe8a5836b21855af60df872f0381478627591e12d4d504e067811128255aeeb498a3cad730d94b5bc5252a815ad624a8a66ad6703e423d56b1a8be0a1ab57c1cb03195ab6b498a6cad5720acb5356a986924a0ab53c4eb24015a9621b942cad470aa407a831505c55a86314858c906f208c41b569f8d4618342bc569d8a461ce29ddc63106ca4eeab4dc035006615e2b4cc35d28155a5e2cb93e8ad271aec291968f8c625a361b2873881331d2404c568387da103ab1cc12f01ed58b62cb95e3ac722c2aac4c157276105762a9861d07c220c20a8c67b05620d54af1815d24420542a63c28d0ca90266b1880988fa30d54a63433d82c258b204cc099067a1d043498c0509de1c1c43e92812d2a4c645e44327868a4a0a192c35f25550266b1881d7067a1a4c2fe80990e0a21f48f288850f7e220c3a096930fa20d3c19385d7064a562457082a1066204ecb268bd52d1e3004ac28bfb2b9a2a12ac4c325064e175c04c87d1069e075c19e86930bfa1c1443e9281110a1efc19187410e0213bc22683e1099604ecaf484ff069a29ac0c882932d050c9619380990fa20d3cb4981d7067a1a4c2fe870510fa4a04441874105520c5c919958907c2598409d83252bd25a5cb478ba4ab135a4c19e87410fa20d3ca24832707ba175c34985fd0e0a221441187bf150a5a3427f829304c252740448bfb0c1e103a193c0990fa20cf434985fd0e0a21f494087412b12093c19392ed1509562604c87d1069e5a4c0eb833d0d2617f4382887d23ca4a0444287410de25624b4c969b027657a48da8c011762561430c8bfb0aa220c2b4dc3310cd60a84b4d5699a89246d4b46c21d18011f46294833d0bfa02643498705110a22243ae969910fa47942eb832f2d1a04ec195866b0e825a4c0eb8883101a) (q (ReplayFast.packedGroup 6 0x250c300862905461664bbc88610eb2239239ec9430d7224fc02a8057128e256431482a30e761cf44a585c3086e16648c4473d8d3a140c39e494792864dec35c8abb127e011c022851912761b6cbe695a70d56251a55dc93f008e011449b93450db61d1436388930b26252c41182a30bf651fa35cc6b90a1224ea35ccabb0a7a14e4c0646298c521ae4b33580d89de254c9a8c69d26a12aee55d851112692aee289850d0a12256449b8abb1275602e2d795a0b01313d442b58078086011c254561192e225b401254a7a94e48aa39cc1612c2219fc3458738b00b0dac887556b808e55aab85c2092e154bfe1f0884925fe48aac01c62d043a4fe40d5828a9db7444c76d84632245600644791c72ec30d44acd57238d5a5d82b2ac13b2ca950fe1ac9722a79f0fa4a1f44e790e24f3c92683f909cd5ffe935925110cd5ff63308704a4571abc91556918d421bf42f683f92d215fee0bd82e6aff3112c3568662afef566c8e4978ca74f11349d3443387ea029c21957f582165992aefc5ff2bbd5fce442877727cd366612783510fa71f4cbf986611b315fce91f865d0fa55fc62fe8704afdf498444a882f256e5f12bf6c2430401095e15b825706855fae12d8c34a457187491553c18e1e4f0431d57e98d5a52eab28c6fd2ca11e9e2c387a7083d5f9e33586650cbe5d0e1a895b79b525d0cadb8704afcb1a84019803105c94dd60a69374a2233b642329110afc706e4140560b8c464a5239cd60b0e715f861c597daafbf180467197d4afb75f6c20457dd8c025d5abedc18908195f662fa8408afaf42b42b1902ea447019490294cc90e35bec91183d110e15f5627793aeafa70d449cd57d18c4a10a2b8bc60b07d202a4b8b959caf9f098c05b825ea7434a049d057cdad4e5f2e8ed8b90af930e9c21457c7a88e2c9abe2c35119395f0e918927ea82b12b4a0a53f189de46d493093f0993b49fc39285d119395f060eb95e8884717d4211828aa8eb51d423f57bf8a3e5a3abd8c44b2f615ef60a793b48ee702d40e68772af674adc44b927aaf6312b423357af81f20824af2d5e508fd5eb6356939eaf57185c93f5757889a13bca5a570f8b3221d2a76c43728de21fc8eb54b7acc251baa43c44d296d51fe2cc9778a69b189c8fc534b8bfa51ba325c64b0bed4c4e01f803d0b0d1766226888310fa2034940846723da46d41e1844307ca17628d5d3130f05416e30596e4972b0d4491f8b93a46234525c8c61f0e412aee1f08aba8e6b144c39a4b818c4626225bbd4ed0b4d2dae86692a920b52d7635a86e89313181c4c4454781920a72151c547054613f45c04abb8c3e578252bc51f251d251630487450d3a4d2a280c52523550a8e4a2928114ae2e442808b6b235e5c7c5ca85470c221a7439d94ab0e261cc45bb84e90a4a0a8a52bc945235e4a042a386110a022dac34e87450e264d342748b77240221245ae85cf24962e54292928e854748045ae400f81aa0a8c1f283e7001d251642f85470c22251427484eb16ee053cb6493b510ae2e5433a8b5d14ae1c4c30f8745172210dc91e49458a022dac256844b1066202c2a38611128a119c1c5850315762ddc299840907ba0fa44248b5d24c210dc44a8b91268a2e5434e873c9577151c281861107da10224a2c5470d36563455d45479726151c4a2887d2f79151e2a384f1170125164a28b950a022dac3569281235e4d143908b5d0b9e2124b368b76971310dc2fe853310fe1c2a4a2cb9317122e4494789450c0a295a5c4c5fd128a2c161b286b128fd25162a38b810a022dac292851f16ba2ddc276844f290d151e2a380990a8e5dc45ca473586c61cd22a3c50116d61ab4b18939f16ed14064a38b89128a2e0435a84bb0a02151c3a49326928f14044a28b8117265ec430097b28a031a744a3894517024e3c2fc8500928f25143a38b80928b5eb45c9894524e62dda4a2c94509565c3cbd68b930d3a5a9c275928110661844bab8b910e8a4baa4a2d70f2f5a2e4c35a9693172a25144a397ab0d16114c228845516ee5a9c930889524f60d3c582810b0616085c01286110a065d22bd5d70f2f5a2e4c35a869d2f565f045bb83e12d4e5efc41587fd160a042c2528399083610dcbd757c1af5a49cc5c957bfaf5a140c5c957af972218243a28712af5b5c3cb498b952f5a5efc43e9281235e478c5bb970388a21464b8157adaf5e13b4bd657bf89e25ef6349935f14ad5eee27693aeae1f2d74a4dc521241d48be93f8557111d151e5c885471725020e08586c30a4218cc054835f2382071cb87922f042e084cbdc94232936128c04183a30d160a1c4298304af7304d403683d1085548be1af8521245e49c4add83a704aa5922b87c0a90c660324b8757b783de48e22a3c5fd2f6d1406bdb850d0a021d1c25d8546af6f2e4cbd897b389765a4c5ca97b316095ed61d1842aaf675bec5bb87032d2a2d72bd8c4ef25c22ddabd7c4e909da051c5bb57abaf562e4430b969317295eb60a78b76af575a4c5ca861f16ba5ea6054852125615e9e57d93e915f95e96358873880171e3c3da800aaf470b54aa257a18d3a1c4a394c1d10e525462bcfc3d5006a010406292c6a34b1b64242868ca1cb0dac872479d90d613ec8d2400f801e1e740a0433f84a6053419f579d8c1649d434492bd2dc95cf69e481f52e7a220abcdc6252529) (ReplayFast.packedGroup 6 0x353602f80570cf61a1c34486810ce605ec0b4933c98930d1c33d86870d121a042ac855b0ce63124a6f93790dc2017c6a694e91b56366c2958dbb1b6605a40d181a702fe05ec99e4d4d868e156c2ac8317048631a66078c1515d651ec5474c49848615642ad8c49181e539c60a4c49868e090c6df831929ae0a4c69995bf053a03146248c692d4a366a690d5251a02158cade8d78868f19ec3448673068e3484a774d3b9a0234cc12d8c489a4302643a598130e2234820cdc67b0d0e1a2434086730342066c99e4d219a76348469b836706be3532c09d813068d608e2ac855b0b87019403185c2b02715642ae95572d0b17b494fc5dd0811499630a94ac9a77156c2ac8347048e49943e6c06505390d1e33d86730dca090c1a398132a4619ec2ac855f0aba19cc37487470f9a56f4a6b82931a76072cb428ceb1a4a54ac2b1871113e2303c6a184eb17f6056e0ad929ead0b19ec344835f24660c0c8f48239053934ee33d86730dd256f42f686890bba34ec1af83030472533414e4d3b84861f34a6b82931a75535e2ac855b2d0934ee2f285ef1a76331a3e6d8230f9a3384a6b85e50bde0d7c143582584b6023aa6bc67b0d12032414e835f04260c0a3e6cd47068e33fc116867b0d12047ca6b83691ace09ac1838d1903ba082c3d587cd06260af490d94e2b0475d04c1194db8cf61a240d294dab047535c670581b8c6e34cac09c67b0ce6586c37243478ab2157c1a38204aef71b9437484bb0e950d1e2ac855f2b820d1aba0c67b0d1209c41368302868f15642af82010d120d1c33d823706060c1c0d09719aa56332a1a3c2430ab2156c1a3951b1b7e34cc1499684aa3715642af95c0a9cb17942f78d3b86be53940cf8286868f0d2c1a34c6b99c2546c66343478cf619cc37485ed0bba1d2c2a184c129e21022121cd3b173231ac57b97412ef6090c2f786890bba19ccb0d834706824ef40b7871a848719ec2ac855b0ce660741219718aef75d046358af71a762e643448673068a0b82ba0d81318d70af4ba08c6b2ef6606ac10c1f51541606e2ac8c25154207d4680577b857a5d046358559184a34ec5cc8aa103ea33bc1a4961aae8334ec5cc97412c360af42ac8c250abe2a8410281f5069233baba0cd3b173219ec344981d2e820d4c1814d3b8cf61a24339977b1a766074a77d7410dce0c0c18383d9034253ba69dcd3b2ef6586c15e8559184a17b4343855f154208140fa8ced19de1c4467e87470ebe3064660816709ca13ac602475f849e0a841b683690ebe4c9269dd77b15ee34ecc0d981d0696586ac0fd2091f49607633d86730dc9606e57b8d3b2ef61a24339981905ca606c1ec86db02f253bac0dcaf71a760d2c33d977b0ce6586c37358198ab2157cbf64d3baef634ec339977b0cf61b94c0bc099302b2a643a5577baef6604e18b8af6aef71564612830d2ef60a34550981185421a6412781f5264a4c34161580f99fa158c6ba580d8bda1774207577baef60c342ac8c251436285c2f286870bde1a242af855d062e549457b869905422a8412781f519d60b0c3e291e52b360cc41a7836b02760a0c1438cc105ea02940bc9420aef70c5c2ac8c2518d62bdc6bd8aa0aea31b9c1ec9264aa53037ca9457418cf615642ad8673047a5c6637383d90b8534ee2cb8559184a157c55097ed0c064f6457b8699262e0a8407597189a4734ec691836d1999586e04c874aa7ff12ec9ff560b8bfa1c0a2c3d2a124a2161aacbd21f1a295306355866ca8ff1aacbe6518fa02a463c2989182a3d747ac866540d89d640aa8f5d15506d640528e1c6d91ff545fe297852d22fd4626a06870a92b30b5c1904947ac92470a2ecc5bf0b8201b2299c5d90a6613f449f45d98a6624fc25d8041008e1764215893512a624dc4a3893b12b2241a8bbd1811cf2105c8b949598a6624fc3a097ad12b1251e2999631127d241e8c39177082e39f2299c52900a6015c26285d90a66254c4a386b5300e1a2c28185d9008a010c8ca86df060e241a4a3c4e9128e13ac49d494788a253024a1c0470086251a299c5d9008e010c299893b1286251e2289596928714a441d48358d761144c0345338bb2011c0208533085624d2299c4ed0bb2011c25583e1106a14cc21b894b251e256430f95e10e0624dc30089432e82251a41ac3e1008e010c41a883324b646bc8f6884923c6112449b89590d7612a255dd2a10545251e151884b8d564e7a41dc05700a6131239ec625008e010435cc3e9085917662ec89350d72014c02b85210989176639e89530d26176239ec6f90e7a1a7c2ac86b9127e014c02b84ab098a12247fd883b109614cc41a925b2d4e146449d484b8c1a1a7c00b805509d21c4c38d86db069607fc91c483b8d3e005c21b894b0b6a1d1491c86e50cb247ac16595aa8bb31ae42ec84f1127d176625586b9127e1cf42b08053008e011402b870710fa221c8d7875b0a6a14cc05e8437129616d4ba884c505461764950893b0a2e256239ec9430e7a254c4a3804511160a8c55d873f0d221ae449f960b0c16165c41d884b10ea24dc28b97dd127520ee300869110761d642b293af071613a4276840907da24ea55dc6010d7224fc4ac92a1111e1d64a37494792861cf44a986b9127e011c022894b128e256455d961b05452aee30092a10b325dec44949478d7224fc4a5873d12a6))))) (q (q (q (ReplayFast.packedGroup 6 0x286c50b8653301e13ac0ad8c048ca7153c2c5874b0ce61c4454c458b8132153e2a7855b02a2157c122821f041a17b42ac855d1b7e35e46808d1b0ac64cac61085811b124e141d894eb2509153e10685591b7e35e46808d330ac630941498a96841b054412486e10dba194c69194df0b16608c62e8321041a0b6467986890ce606148f8854e9aeb35546a78d6d88c631d2639cc731a59083669194df304609242c58c5d0dc21b741064d3f984a608457b43418bde1a241a04d238dba1b84691867b0bca17b4343855b008601040238a0d085a12944bf92a71335348e69185590dba1b842ae95570419348e69185bf04920a6c9064d238dba31a62f297908ca7054459f86dd0dc2156c0a8855f0492087c2f285ef29d254346dd4243a7ce5c24acd415182a2090c33987450cf6194c63495231f4a1b94373812b1a460a6c2ec4d238bda17749694c6998d2090c0a887451a8531a63298d23062e0c34146867302a2177412187450e2a1c4c2ac86e118d206041a494e9170e303cc088aea9a47090c33981510e8a3a8433d88db11be350c2df86e1260a53a46348a8e8ca7054412186730e8a177438987150bca194c2df94f1030e060447886e10419347e1a58d5c9a1717942ee86550dba195a679c5ed0bba1032676c27106150836a7a8c8482a308340a88ced062e0d346ae86dd1abd33b633d868906a6488468f4c49986a331c12d8cc082a331246798d0b2e321a243398d6b05ca05440b894070699054662486890ce633cc6858d6b05ca5c641a6815119da34fc663836906aa348a0a8c8db02a135aeb8c85ed0bba061c6b1c183081d34fe1b697eb1981342e10682431a163124a9186890ce634fc1a697e505ca05b407981831b6534fea918d1f848617b4a03973b02a533ce6248cf31a3d34963448673069a05e41724d1f848653941068d0b9aba193c6af4d0781d24cf4048924e99e717bc344867319e605e40b382e519eb0d0c1a64cf38d1219cc0bc82e506a60d32676cd1f19da096c61d4ce98ab234942ac91cd10fa33bc8f281f52b362e3a624c2430bca1774c0c951b0ca927be68385811a7d0b8e109824a841b0b8c121867b0ce6165c6d586e90bca177432a8fa5025627bc5bb951b2b7a17942ee859704861954a9186350bda083411c829b25a601b2106cd3d0b2e541c7d2867b0d120c0c0d0820c96ef156c2ae848d076527be33d85971b5619cc37485e50bba090c32a8fa505c618d403583b907aa0f4462489ef04d60684a8d8d3d041b08d467a8ccf023e33a401e820d19f233dc05e858116ed08362b181dd1ada35ac05e820c99d333a42b18d0a93df15642af820113de34f2624c5ed0bba13a420449ef9892158c6ba8d6313de353a624ccef19e633f44f7c18106d2333a171c2430cf619cc2cb8dab0dca1d24374952305c617942f686890ab217742ad8c21181e31244f784bd07a22f8432a835f06060824ba08a972b3a2104a538bbe93df0b8c6d595230ab2090c33d86730b2e1b943a48c0f189227cc4f786e90c6a179434485dd0caa0a347d2812b152e2104444875d26f20f2c9628303069e0dcc1b780bd039a08d4a1752c58ab208e496253798b2e35046c882352b7a541c6a9818119aa073c0e6942e989315644f88c48a67f0d340a98342a58b0a6c9624dab8b2e177412185e50caa17b42ee92d3062e5494121859705c6350c3a486df051a0c346d588e50d1222243ae937915d60dbc1ba834f267d4de6444875d0d221804344836f06ea0d3c9798a8f267f542ca7b833b86760d32979c8830f8e22143bb81f519f615b423182c89b5715646078aed152e1a549d488890eba0dd4a85815106990d060a983409a8717942ee865085c7165c12185e50bba194412186730ab2287c511867b0bda17bc34487491b562be418b82e325e64cfc1729379249e4e3c6a1814b241206241818307036e021a9c7c5ed0bde536c0be8167010d4de657c83170d1219cc1728559020e607a99fc179030e350a979ca23143e19cc6d58af905c60c5c344951b05ca3e9406b818325e53e9633d8689060a09ac7d252f38ce636ac57c8a23143e0b8c18b86892a360b940b68db3ae824cd2667cccf19810b8e18b86730d1215642af82e12b821a2433982e32e32536ca3c817702c64cd26d5c5971b5636cc15e8d730ab234966928cee9b67090c2f285dd0ca9350e60d8a1f1446056c6a184eb180d36ae15e834d143e05426b3d605184d34966138d2183ea2a8a624c4e909da2fec0adc55f0aba056a1ebd76f0ac90d1e30a86191789090e2ac855b068e090c62493790dc21b741eb8dab1af2117427f8db298d31774339938e98930d1c121867b0ce6312463480990dc531a636f8d211b7d312618c867b0bca17b434486810ab2156c33989f113ea308404c932b098212ec979933f17c236241cd8bbf014610b2161c2a10585090e1a38317048615642ad8c69068e312436e86df0e96090c2f285ef0abe15746b3805900a253bc69280c506be0a2c17a81bf02965d6aa77c05100b2019442994ef29fd34961218d2529fd359e1a38319053a5a92692cd6729ae0a4c66385311a5531ce63984631a49359e6988ce106d60d7c6b356a5848631241a386df0dba5a94a7fcda729fe34b2b52c34718921b743a5824329df53bc6cb8d2b29ff0a4ca6b54ef8a56140ca73d4ff1b61) (ReplayFast.packedGroup 6 0xf542308cb49ad732a46b584e9301935ae0b88cca975335ac2788d6b0a5613a434385ed027613941cc85e5012a10b42ac855f1aea2ea45d7958d14be2b0c10281f52b7a33ea6bac4eb1ad70ef4059844110022784aa14d4f8c021a449364d4d9b7e606c6cd4d478ab20bea69ed1dd10b134ce6c984171b050f5e348860107ad2dde1e88b769a4b03f43ca8809096d346e2f685dd0821344ea7e955299ff344c60984eb17fd036602080d899d302bca99408b84b601c405b808a999f08cca27485b8ca6353a1cfc0d110b500369ac8581001a0e7a634c47310b127be0569554926302e43b0492d817a0742478c0cf2681216e08c80f08fcf089c10545a98fce49aa2cdd5311a6d083633d86730dca1b9c09885d882a324c40a8892d0b360d3c2f285ef11e236c4145855b169a24bc4998559168e083433d86731496546c3748c690b52216c1b489ef1a7a56ec90b45a982a215645a3820d0d1219cc2d4485baa3617bc344867310b60b9499f485baa361a2406c95bd10b634946674c699aee24c649688f11262193cb0d493182a224b42cd834f0bca17bc4788db1051624cc2ac8b47041a1a243398a4b2a3635246808d5f06d207d46728aaf1a4a0b9406c8342925b23c4106892d1a9a35242ee86730e261c542cd836903023392496c92d11e2546c0a88a4b0ab22d1c67f81f51d423572496c1510ab62d342ac8b47041a19ec33985970b322d443a286e491e317942ee88f102a2156c5a68559168e08342cd892d0b3219545a8492d9a8e0d9c69848f18b360d3c0a885e50bde34cc141459b841a1774339859b125a23c46af893103021c4a498c1510ab22d1c5a9892d0b3635d42cb86910ab62d346348b5124ca292a496c151125a2d4c2cd86730bba4baa496c59b041a19ec33986e50b36165c0a88559168e1a44300951b1b620a344968931041a35246808d1b11ca366c11681dd110a22243bb875d0aca0dcc1e1811f017a4dba2cdc1510ab22d1c6bc8b530b36165c67488e5110a1ddcaeb81ef041a1a243398a4b1a9a4f9c55782e502f235aa6bccce902a2166c2ac8b470abe292cbf68d4d1af248846754d7982a2292c149874516a135363278d4c99d3166c0a88559168e0834344855f0ce6292cbf685a985c235ea2cdc1510ab62d342ac8b471aee16645a887490e8a2cfc5a98dab1b7605444978933068205445a98559168e1804348870b11121d7433d820d0ce6156c5a686e90b322d442cd8d792b7a54ac6d8951b149633a42d44dbb82a224bc4998dba9b5719ec10686731b5535e62f285dd298e0dca6bbc151125e15645a38d7916a6292c6ae8d7719fe48860fa8ea186962aba6bbc5590abe546c6bb82049af305442ac8b470c021a446ae88e5110a1ddcaeb856503de35e40a88559168e0834344867329c6329c5574d79871635e26ddc4e909da056c59a4d7b9af62aba6d9c67b0ab2156c33997510dc936c62ad855f0472087a0a9c153008a17942f783592592054a6d5c6e92b7a194a6c4d3c32a65054e34481529af317b42ee8187030610426bbc5ef0bca4b3c34386890ab6157c2ae800305ba0a1414180a5036e06c4a104d75841a60726b8d7f311c90366018855f0aba01f406c80249acf093cb9f4d4db04657fa699c55b0abe348e11e821e9a3315642af86732b820b822c5c6150c75153e27f874a841b08342a7858b0cf619ccade86e28b1702642c54c6180d201ac190458b8b160544691806900d65634190458b841a05443d7855b1a3230b42a78d23079e350c2c595bd18c20ee431a8c1b144225646a5867b0d0e12b45f584a5093e34cc0d18d1e9a87343c6be4d1f9a3e334a691d4f10a9d162e617874b0b1636fa68cc54f2b7a0834995854f0ab20bec68c4c8b99160f341e58d8c9917322c6d34d199a32156c0a88b4c9a331d2c0a887af041a318468c8d231a1e0efc01f863502a21ebc10689591a96153c2f285ed0d1217743398655048a53c40348321081e34cc8f88d1e9a67048429880bd13a64b72691c5e50bba08343a5854f0caa09140a887af0c6a343ca788069064213e427483bf007e25646a5838b0d1215643398d231a3e0604bfd4d238a6202f44e98d229a1f365c2c08d0e9a3f330c2c08ce09a331d2c31a8d190a9e00d46be8d1f09f2153ca788d7d0ab200d468c8d1f080630fc05c84e912b233dc01581510f5e343401e820d1b0e0f346a5838b1a4614c46698d830346069c6a64d238d26303c5fa8447275e113440288830eca203408e846e9a3f3604295815b25e934662a78d0980ae53c2639c55f0ab208023d7c55b0abe53522a7c54f0ca717b42ee97da8a9f153ca8186528b53353c6778d09078e158c0fc87af0b51194e32981510ab2353c6778563168d153e2a78d7492b315642af8d708a9f1b7c2a7820d1a85194e1068dbf0dbe194c4ac415382a649d2329c20d1aba08346bb8da70ca608ec68c803d048a34c41208cff04420f1416b921b02f2060c6528ce1188e045c05d982492b308340a88c73025e25646ae4c73841a31ca2a7c55f0ab235c42a7458b8ab2156c6b3454f8ce6153cc0b854f0b161c44b0d4c739aee369c329c4631905162e2a7820d0dbe162c6bb8da708ba36c22c5c54f0dbe162c2f685dd29ae0a4c20895bf030631ca2c5c54f041a15642c5874b0ca633fc68f8d3e8ca7162c60c8559184a)) (q (ReplayFast.packedGroup 6 0x1ec4090802b045e013c3fb8c5b119e53c403283cf088e110431a829d02b50366045885b006a17742af855d01b20484a8a81131936035c021974900490366173808b10b6233c63980f30336322ca7b8035068603646a5822f008a350c65540d990b6233c63980d90072022ca7b955e81b300ac06c868102d632aa173c08b01e6066c42d94f718ce369c09081d10f3e2784a78809b079e35420adc63718aa105c69340f390b600d402080f3249e01dcc064151807e00f468640f390b6351ca78815102b6052404594f71aee4cac4678c7305ce342c1368d4b01e6035ca8a80d90372364c6c189591b6d03ce136867b0d0e1a2407480f319da3182173c0650d0e1a242ee86730e961c6cac6829d18c20b9c222980d02e203a2222c5ed0bba358a173c5e50bde0ba417a828282b7216c6a3980d05ce01042ae855f006a01dc012808b265653dc0a8873f0e7653c4032815b119e31cc34386890ab206e46a18523011e03a4079829d0f9a2084222859917da13bc6064445811653dc2ac8c0b17e2111460b48218ab2364467e94e728011f362ad8cff17ae327c6c042e78cf61794b4641518116072c2a482e70a260542173c85b119e53c40458d4726561d1ca7b855b05ce20843a48c290f9a15642ad8c1f13fe2a6c1498d311a5a34ac69385a30242256605e944f28c5208642d932b008253c4173874900ca00d40ad88cf0ab2156c14e882117ee2a4460e829309de34ba410c69110b60104a788065119e35dc6a3932b05ce1d2414e855927aa00d40ad830d18e6156c2228a7f17fa4ea48f7834f06a24bcc151940b15b51116348808b29ee5f7427797df1b22367c6c08cfd1a5e539c090802b045e1112173d32b2542223c3ac82e70e9215649ea942885cf022c0e585491aee216c99592a11126208c3bb88cf00821d1c01a8c73191617b434386890bba157c2ae86731042103cba4802512b203cc1738171037203a24acc74912b22bd4a4e8a3492b31a648dc9477153d208604592a111264ad498988230c36216c46794f10e8e01946a394f70e92156461189e7152a0a7492982930b3e34b46958d27024202f42c088211a0a11d43d782f51921233e03594f08f6300fc6a38c588d0300ac0138c368687022c0fbd1f72a65066e05e951c81b300a40158c70811f32ec6cb8ca52c6e369ca978d868117216c045808f01b2066c0bb980c833700d4687980c81b3022c42d808f02f6010401a855f0aba341c0528024811f022c0cd885b1592342401a867b0d0e1a2434086731a86315c0be933d0346318a045c19b10b615642ae8c4f2aae33844ac8cc1045e00ac02080350ab6157c66a83cb011e56f466c8343198e31ac69980bf01161ec4ad28c8901ae493c03b8c4901b208eca8940d9998607dc15e921a811702fc06c8ca90ee2201404588cf19b9022e201808b1869233eade8cd90a56111a1a1d5bd0cf619cc374808f008215742af803519aa233c05c8c3500ee009406b8c892b7a33642018cdd0a5609b406280d90cf61a1c2f786890ab6091490683cf19a6347c252847517ae152428981bd02a233341a183510545233e4ac8cc104da330c04795bd19b203646708cd5079608bc0158041006a157c2ae88cf186a01dc01280cd01ae322408b978a919f330c01e8ca919c233541e58cc1045e00ac03892992b7a336409181171992322490d82d71995023e6708cd5079631bc6b28c350172023c467811b023a3324bcf8cd8919f2564660826d198600f4670822f005600d43b092e7119e553465448cf84da330c020855f0aba01f4a94802519120334bc5408f99aa359461a80b918de33841e58959198208bc0158041006a17942ee8c6b0caa31244678d592a523224088808e9ab3233c61a8c6f195254443b88765023a35626b2c4032b7a3374637846119b13566ade8cd89a6719ec33984ab0dd125664ac8d789a1f157c2ae804100ee00943438689033e06640744d0780821a1c3448d43033e03a20cdc85b0336343c42d94f10ab6105490b8d3300ae025442d8ac9006a19ec34386890d0219cc6a181a31a0d35466cb84171b0d343e2ad8415242e334c20b8cd48337216c2ac819b1a1e0bec6694d438292547a687c85b0ab21574aab8d471a1e05f46a8474f8e9e110a687cd471b0e2ea41e580b31ad52ea62ac82fb1af9066e42d8ba919aa066c564c17702f660320cdd6df1b2e0f041cc85e5012a17bc63d819b159204cc68780c9051600d48fd8db107aa0bd46c68c99288a1e349738d7a9a1f02542f285ef050d2b266b285ed0732179404a842d1a822b241b38d2a9593350463d80350cf61a242ad86732a3633e417282c11592239c68782390dd20f54971419b98f617b42f28095085a1a242ad86731b5609ac6a1819b1a82546c67c82e505822b220cdc55b12d631ec01a885307aa36342308d59033536ae0148d9700720254695950f046656f46c6811d0eca1dc46bdc4611b22100caa98c409af356f46bbc67b0ce61ba23bfc7b30efd35d617a87ae9753216c5d48d7519ba02cc201941b186935d65d48d7510b5327e6cf8475193d35d61de80b31ab235aec068169030205ecade85590aba53c4aab806b1ad650b46194d6b805200e42ac855f040232bc61e8d551aba33bc03a808d023a08bc68e4d5982fe05f46ac4ba990b613a45d48d6b301a05940bb8c6d29e2) (q (ReplayFast.packedGroup 6 0x5fbcbfc866312325a9c4c386ab12ce49f44ee492f8f9a00cc01a85890d3e15dc4d48597138d1e9e01980350f4e24bc8e6887d235e221441187cd13c6271c48c859712b524be8e6887d235e1f3401a857312324c3c49749c78c2e494a4dbd3c9190e46e24d7c7cd25421c845008617261e28424d4c03513d215cc5084011802200d42f18253061e25024cec02f006a0fb427c953493232484a2392a113f12606308802f006a0fb427b841092eb09ac183496d80764d5a4b1c1f52f25257e129821d2b75256ea23892fa5422772456c551259920962fe87088f9b1f34358969306ca5644b5c968f0a265efc179873b104a26744b189c7139a211e34985fd2ead2096018802f006a20944af897512b625b422684eb0aae1a4c9a585fd095a4ddc4308885110621f4a5b81cb0f7e2034940813b08ce13240c585d707ba173cbed860f115a259c4239496904b00cc01a88251352284434997dd290e278c2fc93dc904b10dc49789af132213acb5384ad104924be34985fd2eae53b44c04903889e17f4a4448db8bfa53b23e6c7cd0b1227c460e8903125e26dc46d81f51412236c02c803300ba1d1c3a2829d13aa285c2818293281928262c489f112060164019805d03ea265c50b829d052640ba4cbc60912f7140c42d492f8f9a30744818031005e13ec497814f031924be2c489f109f6236c0fa805b006200cc01a805f03ae27549398997098a12b475a904d08ca415a435c25310d51f3660e8903143e28244f887cd136e00bc01a84f908251f3646d86050d3600bc01a84ef0e16221443e877725024f9c61889d52d4e25ecbbe87cd125d30c601780352c05282648188db0d3600cc01a85730d3e15dc50b85970b5a499450447cd8b2e511c3e64c1d9b1624ba5d4d41308f52b267b584631d2127ee1cd922492b324642c48928924718146b348c980de02b4a1a955490ab154442a87b92649216e3a297a09043059cc0a47eba88e087437083008fbb1b0c08584a32db61a2cb3247cd942e166450447afae364f9a3d3c69f0c1e15e22f7c60f0bdd1a0614e82808bdf1a7cb4d45898d465dfa223c7dd2b35101602280430d1619f4185439d808a01042fa85e905150bde1bc804f0fd60bdc1ce43a5874a10146eb43a5874a3cfc01c8e25007a3c8413d8f4704da3cb412d8f192a8a0b541b38f34880b3cfc01c8e25007a3c8413d8f4704da3cb40be85ee874b00f479083a5043a467401f88dd0b0e23221d2c03d1e42111c0018f19007238941368f2d074a162412d8dd71e7e10140c481831e963d6c2328e8c8b13111c01c8e25007a3c8413d83a50bb623242c497a511b9162601e803f0b0d111e1d2860b28b600f479085891ebe00e4712826d1e5a111c49145ef86d63c4a1d2c0391c4a00f4790945b1946328413b826d04fa109c79685f72a763d7c223865528b60e141ee896f0bde0e948cf95cb124505660ac82b924e90e9601c803d007e0e94b4989fb143218743d345efaa764cb4a238922888f18dc7ab444585823b7a0cdc5ed00020e2c94f415b80020e2c67940d98f664d62047c3790739022e9b680fa809b0ef43b3404987821d9a000c85b2b7a216cb6f885b01b2100c000808b011e0004026822f1aee0884119819b009235d40ad419b8ab2157c1008cea82b71ebc136952518e230dc6468c532aaa03ce8ee9518811708842ac855f0402352a026c08f000208846bb808b0ab2157ca808c8304020134024808b1a961ebc17a87291949023e0008d7710b6036404585592a060bec6a5816f0f5e0bd40ad80f32a02023a079d5031a961ebc17a8049044208bc079819b191a32ac29892f682b7369c1178cfa8003216c06c8c8b011600046c68da7017a056c222840329e2310c0b7806500d632d4aa687750fee111c31a8637053a34b2222c0010bde35fc0ad808b1b1a02f46d3951518fa00a4a278ac882b7216c2ac82fb1aee0c343e6815b0002310c0458d8d017a322c4ac8445196a545caa6444581b2022c0ba950a8003022c00081cf011600046bb8c8b0bde256441081210d0200a43b092e710b6036404585311b4604842018c41088a554c0d98c5a8d03022c00085311aee216c06c8c8b0bde2564090830d08061a040ad8c41119f55dc3b0400190b6036404588cf01b2216c6458d77104217bc0008959011604841868c1d1862056c5d48761009e4b9c3fb954d186631e40b78cb0986730cca78868102de019403584470c6a18dc14e8cac986731ec6368417189a06cc63f4ba992b2022c090830d02b6013c3fb8ba89863100c42d4c1d991635dc2f7895901160484014876515931e8c5644ba9988230fc22384170c6a18dc6188c39018a091414e4ac983a2022a000c95901160484186885b006a53c402b84032a0a056c3b0804f25ce1fdc2208d7d18825534659808d2aa6000462d84752a5232620adc0290056009c0ad8c3292b305446ba8c96919f100ca82482190b6156417d808b1b2e02f4a8081211916361c01f87cd188e009caaf47cd90b6100c06c47b18c6a0a72340cc7b02de32ca2f7cd4710b51116045885b016a549c5d48071004e514a1a1c00704150b9e1248c5c8337156c2af95031a9633dc10f847505ea32320adcc372a0630ea079c235045e3504a818cf881b3216c2ac855d2aae022c42d94f71916233c63980f303360b9c06c8c5f18a6) (ReplayFast.packedGroup 6 0x493a639c01123f50096008802480db00440364c7180060a12637c7492f090bde1dd82f684b737e412d904298db1becb7a4c6ba4564944bc64c678b961744be1870a98c75f0cbf84c5f822a03ea62ec6b52349013601f804c98b71bd49d34c578d2e5f7262ac6952e79314e3499756989f1a4ca434c4d8c06573245ac03f11692436ade890c886714842194a018d2a0b0a438c51910e1108e319842292bf1a848f9494182222802238c6311281023e1dd808e87eb0fd4238435386a6257a624c2232add1ce61ae8738988f114cb994c438d425a8a620c6a1277930fe3509478906b1a84a4142e18d420b821d2c03b0749145e28b8834987719c433986750cde0b6a428c60b10a130e63059786986f09448404c35a9e247f2619c6a1194d30c635091f08877186421d4c1d8d3253ea577c5ff292d287e05d963a942f561c84f4a1189e24e923a1c7432ee1282600883d9048e4b8a500c0cf01e127e61c19556809b02f402649f19fc60da486e49e98eb2471c150944b0b960caa4f1c6ad2e852506159836304a2085c4a0828a93bb18448ff49d58d3a490a38dc69d0e35273635f9666937b011c02089a2935f0d2424e49a989d613c44d949a387d256724d0c573143526762ed85e10859264614e92ce930f183435249818d6a12924bdd3870db64d524b3c4751ce9256e7a784171ead25662959004929f4d2c918971e9293182c000838b299a004433d8673048e209c2ec9305097e53a2172c6a105c925068ce86bd03720c2a497c0112c9249c2494c01124324a1a490c61f089e0f8433684770a56106a48ec60b1099233e1f4953c916b0f0445a47ed804e233a0fbc0af03ed00263be87ed00110b3611d812f059a0c8248cc02701721d8a489c3c3005a02f408f876081ef04c407b86a128ba0f5437086cd2b520e0c16d490d82620f5426286d90d9a1b84ab382db28ba114cad44909826a14fc26286cd2ace120416d49058d6e1ba2480c0110cfa1b8cac58249275923ee054863306b24df2219c0110c661afc1d685952a7e10cc10c926f2672042425448f7a276398420b914291df0db41b4909891c302d4aa648d587860f2c8ae47af8052009c6e542438d32093c3d792ef06ce090a342c0110d0a4af494448cd80221adc25d93ff0106042c28696dd0fb9231e45f8fef06ce3f5245fc36d21c922d601594088cbf045c07e447184aa4bf2234c4710cbe11a2453c7db256e498444484cf1147172438448a184a60a0a42dc01100da4b1c12386e490ab18b4b0c95452ae5204e30385b528711f36059841701351e9e34984ef26c24bb238bc5f5081917be1608fa68a1f1ac43a0850e8b131a649eb4445888a436a2a1c60310a910c634e87470e2d104640981d080bf182434e87450e290176310980a80b34a4c018d2312e6d00be44988232d9500460088d8b005e1a5c3498958805f00c43d3802f25aa0042017c0111b164ea443e802f00b256244824059a3ca46bcbe287cc806b02a40e0402f805e00446c58912805f17bc0088d8b123213bc9d4887d25021f3490097ad110a208c0088d8b121a24240178921293a271cb4b891c805f00446c584ef25024804484802f006a5df2018c0111b16228a008c031114600c445087cd00b2017402f829d119a150c453835105425eac44791c70656093400888c706be51a2008c03100be23343e68543114e0d44bd5888f0022104446a85890d2e154435584308a8700c420896a911a9017e018841111aa162400886970aa21f3402f930f111e231c355843127fa229a218c8a1054257cc27d88b488230044018858909d24ebc43e91af08221f3402c805d053a233445192a12f56231c1a888e1114d1046451805f8f9a4c3c95088c680b7185c31d40338c12216a018c0110c0610440fa8543117e1adc987803126361f34301869709d200cc9508a0127fa0a8c12783512e8900ce3e6888f30021d64a1593fd129d00c63e6805b006200cc01a805f0df21a743a2860910b6413c75b8d0120ba0e3c1c6846301de03b482c8539098a11cc243848b1ff6414478d829f0862527c57748bf8022150c34b802f006a182cbbe8909133a244cbee897b1251150e208801103ea150c02c805d053a248445f942b14221f3447789f925426004b54894891df1f34a23859727ce20f48f2976112922386129835328d122fe3e6888510fa1ddc8d793e70b2e26422a1c7cd0e3a01640188033006a017431a8293053a40bc81390251d5a1194231902b20521c442a1874a8823104448087a78a0616260178035082510460088697275221f48d7841111f623843e6930f254223da208c6972752221441187cd0c2e5274a5688f70b2e511c47040118f9a00cc01a801111de16242b9869f0aee240447d859711421a4c30b94ac802300442f788be80231f3401980350f4e24bc42f91af0022162434f85770b5a280435589af125100463e6892f10c2471cbb087a713d21a744a08011137a1d1c9a940118f4e27a43e6892f10c2471cbb08941002221ac4d040118f4e27a4497886124b6256c4a080110c221042497c7a700b6016402e805f125e27a44c084fd134626f44ad89412bce2462208c05b00be017402c8981134613f44de84eb089a1be40178033006a5a9c9e984c912ce04ec1ee86332efa4a9420885f7053a1c4469d495b8f9a113434d83510542)))) (q (q (ReplayFast.packedGroup 6 0x4fba1a0c89524fe24441a088950c3e1c943568926922324441a0889524d62d2a488c89524f624441a0889524d64c3c5e1491192220d0444a89490b5e4fecbe3494992220d0444a930b0e4924461a0889524d64acc502808286830ccc019432d8cd60cb2199c89524d6221c1a0891124f61c943568333124e28149858b4b01062f0a493c5af2f8e4acc9878b1886672444199805e92232254199888706822444bd5852924d61c7460886b3089a13a493d872524fe1ab42e784c9124e5fbc4b949118a5249acbd5871d182249ec3928bc70d5a2d3c93e8be6868348bc2e2946e8667263c20a88871a2a0ccc09d889524d61f6c64e872524fe1ab44d283410c2649ac1f4873d1222501c82d8b4b16461c44bcd89492439269620a97ab24d614a438e8c11122224e24c7c8871a2a2254bd587db131e269464e93e0934b14a493597ab0e3a2444608498f910e3454199813b112a49ac3ed8c9d24f61c9435683411222501c58a4341931e0a8a199c895110e0ccc1a08d1513ce26924fbd7e10001279e488926b06924ff45a54911af5649ec1a48910934b225493582a32f5649ec39286ad1272263e2d7930f2f4d0d06199889506825eac93d872524fe1aa435685c5296e249c4b98b6f16c249f4584497380be24e65af8b0724fa2db2493c6132cce2444941805f162e246e2198b249223156c37f93fd04a62c64ac98b4e86832254935833305461bfc294871d24fe171430b861f1822017ca5b8a051786094c1a09592866722543ed8333112a49fa47fc24f0c2e0a4cb7995f491b313bc1f087a72c4a172c95d48d381ea0b9239bd1dd0e6d22ae123823912d11d5e01e875718911d7e34c81f50ebe6044161836b2dde1f1244ecce90eff1dfc105488d87d2533406291a30859181e30385b50ca921160488cba903f0fac1c447fb8d8e231212cc60f0dfe17dc12c964b004911b62fe94172e3d0b2616487fb0f3a212c422846d0a1e207a422c3e10d2613bc22691bd19b911b623688aa903f11b446c481d86a248fc44791c70eb21c1c330888c8ff70b24b1887fb1272579c48847fb8d2622cc013802b0c0a093c9d495c504c51f2e30087fb275d15ae34987ca88db1a4c2778cdd272a21021aac02d19da444a164c4fd05920d54507874911a611b44f386070b6a2072236c02b005a1a5c301856d108a11b21aac4bb0956234c4c7879d0d5e0d544b9839b100e15ac3de48078526009c015825c8ad7205c91243558526009c015880711261efc12e42c98f3a0d542878a1d0c3600b4403889311221ddc41187c70ad6283c40f89e70592165c48d42c98d3e00ac01489272d02241447f830d0d360b2240fc69728ed15ae015802d0e92227431289e70d2e15ac2cb9294900f143c9508a1c86ab0d5449345698d6256421aac9730f3a15a4403898f07361abc4ff855300561adcb4088ff103e1a7c37186e90e820c3450e86f3268a224444785870f8e205c104844b0d3611fc43682c301f20a7c4a683550615207e4f3859918de283a403c9ff100e283c3a4881e900f27fc3ce859913ce249c34f86b5270227da2b4c9ff12e61e74015802d100e283c4d289e70bf615a441e91af124e1cd450e86ab172126963ce897313fe201c507861d0d3e321c3a08a1d0d5626945c84c87990e1b8a403c749100e279c9938c878d6e249a403c749190e20f44038875131e207e40f867510ca249a4ffc9ff13ce165c4b9879d19c220f44038875131e1ad42868927021627dc1e9959e99c3165c643c02b005a1a5c2b54a0783b2076c03649ff8b2e25cc3ce85bb124e1adc39a8a1d13ee263c43a9251268927de286810b2db51cd63a0873493b71d04bb849a59126208c48dd25311a523d6baf959c918b4844b07489d8b6a339a236c02d005212ac25d846d0896263a3e5c4ef19b91e7644e87cb134a321c4ff879d054613ec015891b140e276c47a86a50c1223144fb824f15de185cb7949db9236281c44e87cb134a321c4ff879d05462704462491b990e27fc48d873b10b9270612782a1004e00ac014976106a21f643eb87bf0f8e098c163865d1b511f2e64389ff0f9613ac27e89c08f97276c1518ce111ea0a840158029089a1a6c9f687cb058d33b6013802d005238140c18ef099d700ac01686990ad9276e64389ff069200b44628ce111ea113434d93ed101e1ddc8dc89db0d462a62670cc872b1a27fa66ec44d27d93366163930d04c5321e64388f5118a1814013802b285622143df8263049a093c9ba82a2990f1a4c4628605004e00ac0168029239a221444187bf101a1f1c13182c7049e19ac151846f123613bca03815713491fee643802b005a1a442b6420d8d5e0e6c30e83e1089e1fec20d40118022083266ac0111a85054e0088152868300441a045d980221762669c0112d21333600895b8998f0044ab549478022251a273c01109cd020e008808299870044bce4cc180225ee23cec0110f3907ee00881fa99770044ba34879802221e265ac0112c9132ce008925699630044b374cad80225c1a655c0112d8d1f4600887d099530044b064ca78022473a270c01109c13296008958e99430044aca4c9f8022363a64dc011284532660089338992f004499d4c9180224cd2646c0112601322e00892a29907004497148538022214a63fc01124b131f6008926e98f7004492a4c798022) (ReplayFast.packedGroup 6 0x23be477907c91831adc4604da99ace1dea6d3ce890a5e3a2a6d2d08706d242826d1cf2306d23c9a6cfc3691d7d246e089891a9b2f047c0898e849b2b43246c9c52f2179364602080c100d9363e0578e7299af335c6628e469b1b3634b6090c29b1b14c429690ba8c8308fc12282e48c7f19042e2863e9b1714bc8604d87a1123f241b490a299c713b443f48e591ca1a446714d858c5a599a6bfc0b11c613596798836d1e1d356e02383cf00d935167cb94c31ded345e09482f50219337e01c8e22997335940fb8e809947005c0364c818abe177434493cb05c93116071810c809300fc02440df81be0432489c78512251d8e305929a8b4f1a7c8ea43a59946337c2d38dbd0a52365464080bd0a6214bc6d28daf07a204c40b78763030a32e42628c450db61b7c2468db91a8a23841d2811f1ace1dc2651ccdf1b7a328c6ca85310dbe3692651cd451946337c08c80290b4e36f42948d95017a14c42978da51b5e0f446ad818902ea311465c954f0ee2131436d812b1b720e946b34ca399be169c2398d950a6214bc6d28daf091a328c6ad80cf023206240ba8c451afe32e266fcd8719bd31a601d80290eaa1e2c63484c48b4f362c6c38dbd0df61be42948cdf1b2a361429780bd1b5e360c36f8d45023e1b6c6dc82350ec6169c632c6350e951d8e01480271902061462245a7877a00fc3b186ef0f6e105c2d38c650b0209b468b4d8b9b0e337c6ca85311b49362609a95509b0f17c42ef8d871ab605f42074d878302356a6c1c6fb0bce177c37c874b0db619526c0c5df25d135fe07e8d7d8f1a4b9caa7478187a21312047c4172a861e040474d7b8d420b4c34642259af635f4119822520cd35f66bd905f0452421a6bdc227046a08c48304d79845208d47d84d779f6a089c7e94d7585e25c9a6b5c12b198d359e11a92be9acb38840c18e12893f06bc24f4d63a10a43cc31b90fe924f11344934d598046533a6a8ce4d082e42da2e9c5030e764d4212dc25b212917362e685d29a8f1874a424389815e395a03bc04100ee31ec1c480249a87113c9b497969a8312ec2a64d3b849e1814bfe832a97031cfc5c0455b8d42156c360948099375bc464d46858d121a12699c24f0fa534c61b39324859f1a84167498f83ca07fa3f9c0d30792263a006c7ab0fe60032697c1350989344637893c493c70a8434a89e28af315642bc830f003e079c6884d2d895a474cb8f4d2ba09243841608ee6997f18cc65f44d589aa06fa436c39b10da2054912421f83d2087a693c2a1155d34968a390470ac644c268fc1bf038602a42934d138a623e62687c0c500d915be2b794909a1b010c02283009a1753240e481c3018601b2684c8330a69341e3558c5a946318ac5184d05808a08f40364cfd83ce081254bc6970d362bb254ad457230d2a1e2c492d9237129f67bd8f990c6e3e8a52ac6b514a929c673989ef1c112956b6e86e29487178c2ed95f894631acc2d6978e917b3bac2b18ee28ba3008401182ba8a37158c1e3942e86e30dc445e8a5486e3146c54b835106e22a542e888cd8d261c1c43e91af23ca32722e8c371152a17442778a7c918751249048cec8ba358c41b88a95150e22f42e88a54917b579c52145d18a362a5c1a885d114e22e4c28d88bd152d0dc68ef83490696295451883710542146c54b83511486230c34d97f90e8e23345384371a3be0d2c518834914aa0a8428d8a9706a22a1c1b88a7119fa29f445e97ef111e471c195844d09d6175c2644cfd8a362a5c8ef834914aa0d441a58a31150e0dc49398a7095270ab41004a6398b620a228dc5690a362a1c38e80988a3715a4582873b0e7e2a54549969314e233f453e851b11b6298a67ed69314e215a439d8a950e7e4f54582844f291214945314a91889e11fa460c6a1062e1b9245ed27b24d65eac5318a9125662a4a2e8cb930ba1215e3ac8d148ba3230c95093451522290c4888a6286e31ab439288970eba223c8e3889319fa0a849b289e914fa36a41958a950ba2175c4cb8a9310ae0dcc1b88311052e22f44608d052cda298a42bc13b104622f446081cd039e13ec42b8a63086e18f4682c8230ffa10dcbbc8295083a106c1e08d8899fb0d443568725111e1d648e3925b09d621242eb85c90e122a54ac68a3119f70a841954cd387ee334a43fc53710fe1c2267cc02319ef007c22d432180c20c82676c2a9062e0b92121c2a10485339e2cc93e699c33b74160903e990f1a6c15097f897230a6c051899d0cad2c8e18682e4962b07140e481d30219283e942835f0bea31f410b95ba806300c4b8f49ff8c3620724f3c2a1115926962d597009223087448842d585aa07fa4c7c1171a4917362e785cd2e2925ce06981429293156434f868c924f4e74199408b86661c9493f926127ed002e15482e0800f0894005877b012e0014003808a924304c4aa8491b815a344a488c62b2b5e0ea4054835f051609541288cb5004a041cb32466589d64f4a309c33310361ffc1cd8920866722543928895066649fa1a9c6b30b5a0d0634f86e4866713ac30f86ad112a5eac48883410a5249ac38e8c1106660d4c58b8ba1288e0874085835f06021b748aa43538a52225493597ab0e3a24441a08c110d66184cb3386ad123619942e784c90a52225493597ab0e3a24441a08c110c3e1ab41a997ef1271244644a888709da)) (q (ReplayFast.packedGroup 6 0x551c9ec8183030e104a10fc131098a4e048f4863528aa0a7410f87af02f63c6210fd4730c6a47a44908407026213149c083b928aa331c14e87af030a05ec0c384f9016e0b4c170821f044a387c76486370d0e20446f687ed1ee90b4e90882d304021a34011845a8f5f51cc49091e90c6a515414e841318f2060c14196091bb9101eb42818519e5065629e91e90c6a515414e86d10dbe1b6c396872f0df636246df8195025606e426283d527021ebc7dd84071a491ebe09586df0db6230c6408c44880f14f48f4863528aa0a74397872d0db61b7c3688d891b7e06540dc8cc5025613149c083d51ad6081c7468fbb03123b2431b8fb9211a3c9c7448407007e23ba203d56d0f9e0c4c83d41958a7a36fc397872b0e5a1b6c36f86d10e7636248f4863528aa0a74b5e84070f5e065478c47af880606249e682de832b51cc15e84f923d218d4a2a829d031606542f78d9f1b4a18dca098da2832b1bec0ca93cd19e6080467c8db8832b02dc15e8d790df656f49c982cf2d420e0c7d3845b044a387c06681951b3e36940149570832b02dc3d78194880f36248f494551076101c4788d2583123cda478c635053a062c1a6825703fe52a40ac815318f60964b6884011b5e0a4c1b58d2506e1101e6bc8635053a1bec6e6818b0122100c20380e923aa0ffc1038277196e3a34b148f3111aa387c76485ef0c6e367c05e8eb51e4e23c26e6cd790c6a0a740c4834d016e095c0ff8dcd1d1a17bc6cf8da50c6e0f2c6d1803b0eaa3d5e3c595188bdf3a1477785ee9b7f14f4397872d0db61b7c39d8d89031e063404891e90c6a515414e883b0df65b247e196bd01d236fc15e8f571fa53f5614986ca9fa73784a5486cb1b3e0a4ca098f289eaf0af46bc86351eae31e49e696091bc21b2c14985ef1b46367c05e852f0e513d5e6bc80890df64e4c1fe96a1049a09dc6f08cff0d9618542ff82932bea1f0c434863b07963f4c6cf80bd0a5e00a47ab94629fa73a2ca098ede9b7f1bec1a6825704a607fc1fe8e8d1b7e3784a5486cb052636ba6dfccb71af2378436582931b7e17bc05e852f2ac2368a2f7ce8b1dbe17bca094fc38da21b6c09584c507aa4e0463c968501c60434af788c3069936268f4863528aa0a746c481a71f6205fc7ddc28704de1c5a043c3ef010d3ec663c82869f3307047cc81c49f5b341413d80ca9f4f000c10f82e49f47454c1b490fa9b2f00ec7a64a9386ce3ee216fc2df240d1a1e6cb8fe085bf2a4c16f40e98d121a1c0744f219942481a092c0d702493b267908da51d923f1a7ccc12b28d9377610f82e0832b37747458edf007623c20c9c195033a064a66fc03b19bd3e5e3d18f1f2abd3dae7458ec708ca3fdc7afcfbb0c6e3fca7abc2251c3e1d927a9c3d5070656a27a7c3bd079642d2769c12b01bd358e1b68d629d4359d450b836b21c137866f08ec69d1b3a347509023045e421a6dcc2cf1b71378650b8de121e13b1e76990029d7b3af41b68ec69e97091c6874f379d063f6279ac239043d365e7dc86371fb135e66cb8d789e630f441da4929856624a2796c2472be10b8e180954505c50d1e30b834685c73434171806c9e4f409483d82c11d793c8e318936a888b1114820494999fa552c4a44cc180d6015c66081a52a813c8674194a89e3f0f1c1e0915a9d1304647444837906e18f2741ce8321a93a2608f8e889bc33784b3a4eef86ce3bba78dc119023e3b3a78cd4a91e3236ba6f0c6371bc13c661b6836b21bd375e6eb8e9c9e2b435476b82c120753bde87a905505823bda787c2c121e1369e085855c9b3f369c6cf45ef9d3217bc7db4e41807e00f401c8e409e0f35cc11f93970d193ab630694ce9b7307fca1e8eac816f36e405b4e9ba2de0eec8b14e8386d2441266fc03f19bd35e66bc8e83022a3a6a6d2cda51bc30dac1b690e2902337844084e8d9d423a326f0c113023e3c8c31b8f369b7302ec6dc40b79b7202fc05b8de09b9b00a401580271b993bc677891849e0b0db487942f983d20be415d4ef18a5e464a777cfed0c6e3f9a46ac3bd11a93a8e7518ff308ca400a775c029005a3bba63cc5e32fb12046089811f1e6103a60748c788abb15744084edf9e0a18dc78a4ed39f8618dc8094e138076384a764c6372c7a3a1275fc1e900493aee21583f107651e8e05e81d10f461e943b2804d11a9387e01d8e1e99af02ec66b4389817a0e22745ce8b1d453ade02a8cb49aff35fc66b4eb59b460db41b590d29b4f0db41b58ec89973369c65c4d978232365a6bfc0bf1afd3a86119822b04623aa481a4dbf9d4236fa746cea91d1933f667e82051d5b157c3464ea9844253441124ea187860f2c8554e8d845a08d48164e8b9d3218dc7544e899d7618dc7694e859f6e18dc7e94e81878231a2711c2c12825387e01f803d1e3d384e01e80391c3d381611682351f59379e022823900d9377680383cb077a51947fe4dd79f960b047d4449f893e12926e5c22f0452407a6e2d0f706d245226c7c0bd1b1d35e608d811902223c1a6bbcd791aed343e0208d0e9b8302ac6db804100d936fe85f83c7214936f63a586b12d6d36ee726942d1bd536e66dc80b5017a379a6dccddd01723efa6dbcdb71b7202e40598dc09b7337840568e309b6f02d405e80af1b89367e6cf8eba9b5f41fc1b4909a801b0f040064dab9e063d6471395431ea5) (q (ReplayFast.packedGroup 6 0x43f48668e0d1f42358c75e84352a9e00a4118811b1a39369e20989a9199a369c17d8fd51935369e34f85bd0dc927e603e8287031a04d425e86b52f424a742ed85e303aa34141424811a5ca238239bc6b51b061b942de89f90e6d10a62908428859f20441674d8785f656a40fe834c850f335414381a72776335414381a5008218d4368874b0e1e12f4666945f28a208449318282850f361ca2f9451050d361e31a8d8706ca1d2a229d0eb05f6114c25449a993522744277899e9b0f33540d493bb0e1e1b6c31a86d11e9e361a6d1c2150495361e25e841328be514420783812b5255141424cd580fa0632167cef328223d52108c40f08260e048754197837e122c0e2407d82e205b40cb8199042206c403e84bd097e1ad4bd0929d0bb6178cb2c8d05050501f60cb821100fa06ac0d98041029a36042098195069a1ad416782e50d165074650473785f612a213bce0d1e0239ec7ae873710b1065e1088277035e065c2468171120e3dbc4838f79193509de0b381710196335435a84bf097a05b41088277253a5e8468283378bb6178c1424277838e0cdc23982769b071ad433a91b3095133561088487036a05c44638c9ba18235446dd45e7a9ba0db44648dee84fb231c6c34277869a0af413b93111e5e50447624277857a06d474c88bf1b3e50446d142118bce06cc9dd85e70356066403e81b1036601040a48171029a335421486350da23d3c3a5870f0df21b1c25f86db097a010413b8c992cb20944036821128a20a0a13bc04109521a346c18ca90576326c180827704fa17da6c1c02303ce56a420945e782ce179a2f2c42b0bca4c22003c0071c61179e35a86d10bcd17962f685e5085d31c601487268be73aa474645e782e212fc36d84bd0bce360c0d681b50196514420985f309063d4c2c6835f28be514463845f3b00e12a4036837f1e65179e2f985e69947148421545f38912123c0e345e78da212fc36d84bd029205c40a680cb1946010c0d7848500da5a3c31a8f4f1b4e179c2f94da7829a369c7994ca3897e1b6c25e81c70a46120431a8f4f01960654a2f94511b021a34651804503d231ec924874a9e6701540a4814b19aa009434681e903ce092a767c4eb15093a664638fc89c93392485d90b1082e3da20c9c1931b4925ce03a89729c6b18dc76f8e35000e3ed2393c52f0e4e10d4aaf4e2d9d9e11948734da99e6638b474c8fb71f7e3ef401c80290236105c6d44429ac3e51442ef84289f2f4dec1a64f79a9ba0db4a168dee9edb0a4c1b6837121d243ec2b190329c673db47198ff12ac53dbe71b942d1bc524b6297892c9e9f0d2c3a547279e9e1c9a6d4c7571c5a3efc7e38da919a13da68418e491d8642ec865803919a200a46d44f63a30e46648674e0f9cfa50b47074f618c665c34ace4eb79d82119485245a5ae1a32c21fec3cb0b4909fe75b939684f30e2c000827f04f20ff2793cf271f253d4680b8fc50c6e4012799cf631ede18dc7b44e859d0a3f32798c11f02263cca793cf790c6e3e7a75fc23f1ded01ee023807b07523afa791d2450c793c3e2fd85ff06e1328e180954b0576092c6514ef785be081a6eec183266133066608ddd2c1e00841cb4ed384b65442764c3d909893af605980bf1c990d060a4814b194e05341a642cf859e0e0c1a04eb5845a089c8104e8f97860f845ff4341a1d650dc1a04dcb8232044c7474d459a8a372c78d8e089a8b3bdc6a24e9b994247d2744c1370989384605780b51b911cce35886310e6537b60ca8ddd1bd938263d1955f1f2e3a6a6f6c41303220e5c66080212c1d377634f860f28724844a2e86e490bb4ae442e8f229b9b2524ad44dbfab7a0ff26bfcd7f21a136e676290cd1f923dec29794c29b5f0d340c74d959ec23cbc31b8f589aff418c2c090b699af024c0ea81908eaf335c6bf42d383ba1d5a058d0bb05a602c47374d898dca484416d41438f32050a6b1ce7b285a38320f5c2f9057607ac1424d2580aa216a169c2d3217533e6063885a99e737ac70886371c11331631895ce99831a8416b86e4990318dc7a84c35986a460a622c69d0696231261ad0cd0c6e465a478cec508ca42b2477d7d721a1038e35880e32b2120468298f0f1de51ebe062885a8a8b16cc0364495a0363f220c9c6371e31038e1b280e30326151424a8ed30a4a5c12071c1930152151429286fb03823e642158b7701c510a6209945f07d20f5461a837f08511c5e1f48611081d15162a285251a5e47a43638cc08d0f0b4434644458d420d321f7cd631b290b4e7aa90f120ea39bc08a8006843f178c38b4195ab7a5a120c9c1930d8e5a3a00ec413003a0fbc9dc41938a7a06540c9892102de05ac2094193832a14f436f86db1076515410f819302ea0b7c61f814b194d064e29e821f0dbe515441d82d305be30fc9038193055a2112169c53d23d218d4a2a829d032a06cc397872d02e25ac210fc53d032a1cbc39686db0dbe1cec0a691e9033a06cc31a9455053a20ec37d82d302e6335478c8fbb069a06bc1fd8401043e17da169c53d0e76065439786db0dbe05341a691e9033a06cc31a9455053a064c78c872d0e5e3ec41a681af0e5a1cbc37d95bd07fa087e4c7821f0d0e3af4a098eb4843f0d3479386370889065629e86d10dbe1b6c396872b0e5e1bec0ca8131124213149c884070ff6484410f810d2892) (ReplayFast.packedGroup 6 0x10dc15e87391ba650b470e4739a82253647814727830205d40c481c1091a241c707470d88a2137a13bce7b22ea460c20b82768db3071c483868702162c42343d195230e14bc80c460982e205d420945db8bd2176cb7345719e0e15c495445f3a0124e2c7b745ef84ce09cc2fb45e7adda07222f2c6350bbf5a4c3a540b787d2122c246953e800f001c0c080b68abb3be45388d3d1eb1139e1438370885f177c96b43059b9627843c58dab01fa21640698e96816f001c0c480b709160c1436d901909ce02dc24583050dc21b6c21790ce89cf02dc18286e10db606dc74c8305016e06dc24586db0dc222fc86740b7800e05d405b449590b203f40698e9287fb216407e80d31d210bde78682f71e1502de18286e1000e061c0c486db08e60ff424380b686ab1e7c3d0878b25ce0d54aa983ef1c4d0d566e988591bb102de05b833706aa06f464d842f8526179a1aac8c71b3e0d5479743fd860a1b8436d936287e331f4a9f43559bd60d547bd43379d56378c7b883371e2d0c16003818106090e4e42c80090f210bde01f82f6860b0c141c9848b1ec50e4e0038175060a0e4a1f7c79f0f421e2c973943301f90e4e0038393031233ca1c9c49508e629f46ca811301a6204407e4355902221621a0d2e711c10c16b498304866f2164972954c866b034ca7c4305800e1c4463242f9996a0c1216ec61718c503deade80f685ab146427342d189d6249a0aec6f502b90a1e30088e485071824426427f8c4e2e4213dc3cb1e3d09e6312934e8497090416a41e98a3e1ce20d8c3f1188d065635193c08327075c4104147816a1fb2084c6952311033637e8cb081771bf465540b18856179421780471949001e058800703060b5c36f86cd0dc21b646a68d81118902c605d80070162069c36f86e11ec502ee05d80b1000e04dc25e86e12df230d406680c118e64d443658f63090e569c67f82931afd0336020818d029a06c4066831d2cb201b2066c34d2f42176c2f1965918e60a0a05dc6df000d02c600380b102fa04dc25e81d518e6517ca288284816302ec0038137097a1b7c3708d4d186a05c4b7c8197016226a4049806d063a0d3437f833518ba470c0e040bb831a032c0038137097a31cc140814f000e1b8436f8c350d9a06d40d680bb1352104c1a084528177001c09b84bd18e61b6436f83370e2502c636f935080fb122424781c0800f0a1c0c1828702fa02c4003828700fa02ecb6c81470d9603340a386cb052634d484488f106d209e485140bb800e02ecb6c40cd85263f2205dc0b100fa051c00381970eae0d643658daf057a0a4c6dc90c081634d44003c6b501625a3c31a80070e9502c600386350a461d2a03bc2c12821001e1438183000e4eec003807d050e05f4386870f0df212f425f86b50db602c46c88221032a0d2c06680bb03263b1c63c95fb06aa287c03b82d0819b0a1c1a584bd097e364435a86f900fa123424181c304f225ec2048cfd07d2368c99640bb850e02c40ca807d02fa12f425f8d9104421b6c35a80070e1a1be40c98c792bf60d2405d8077890a04240db868d00ee07a414140bb838609ec7a88e1f1af2092c06680bb1d6d092e29787a3044b24f44e988b9138223aa066ceeb019a38220c9c6b5097a1be41a481930216121408481eb8aba37320c9c279038502c6143817d00fa1b6c35a84bd000e1c3437c81970382042c242810906960d242ae89492b5202c2066cf051b2502c60ca95fb03d61a32003c28703060a1c0be807d0db612fc25e848709121204386870f0df20d2c1a480072bf625ec2f9858d19fa02c40668f271d8e122c6bc84870eae3db472440b1996e122c24380b1037a35e478c85ef0a5e064c6d289bf0b32270a058c48b1af2121c2398cdf0eae3dac704852f05f1001e04984810912065434684bf097a001c7638a1f016203360de8de081633c9c763848b1af2121c2448481032e392412585752a8a02c431b82dc800f024c24584bf097a121c244848108e6001c0de8d9104420b8c2ae90eb2b5215849318949019a387c6bc8f1903263a1476f80fd0f261edc7778fc71f7a3ebc2c083fc83273c646cf8193017a31c2003c093090212240ca868d0916121c2398197049615d4aa287571af208946d48e351aca001c7d9424ba1d633f412542258eae337c0488d79072615d4aa281e704fe089415d80cd05f214bc0e8879f0f4a1e2ca7c8cb900521c9c0268c8085f31d5c6bc83ef06da359417c8f7d09d64bda1f7cf291d8242bc74090be85f30db46b28f7d0f36393a16ec36d21f5092e00c802100da0be412542d185a200fc6cb42d19e620fbc7044287850e04c403e86350826517c6c083d529e2007435a81790d0e01041688cc10daa0404462868b090a120464c82dd03863eb40f642d187aa53c436d86d10ff60b741688f4f1ea631b2343c41307aa3604a7886b502f2346c31a876f038212040808ded0da21a1a080c6d502011dbe24781470c6a486c350834b0d0e1dba0f5c33503d51dbe90d84850d420b74168868d1b6a1dbc365410182020b444624d1d8e121a4cb7e46878e961becb5e804301ae486c2428c910d0d346e37c86b5188a56f468d4cd58a4210ac4fcc48d03811aee35d969c850f12fc25e89f9050e01f42098cd5034a069c0cf87371a1527e635a84bd13f20a1c03e8147031a369c8c180e11e02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176e27594ae8ba30c7403645a9889a4744b534571ab2e5a9a1d3c3a704f1157692e925f0e0d123628c894319651226085827a88a70d44bb091c9011511160548e0e86ab21546084225844a1b6c3a58f4f0dbe1c441a49273000e09d41aa8b8317e22a2c5738351089a0a8434d97610cc64adc355889718224fa493d8bb686ab001c1aa8b7915022b741a89761256e225c935871f27d210d693d8bac86ab12ac27584290a42432487c836d06ce0d52214c4eb07fa5fbc1a896a70116299cc008aca87fb2d7cb5397cd24c21aac58383330e3e042c1a787ea84eb12ac60c8b99180a2a8457b84eb089a1a6c17b8bc92d4e4784414875f101a5e246124225800e4dec112947104e90d5629a875b066509d6af38b4f2bce2cecaf38d1510fa4a0491b8b312d4e2c5a112d70326f6001c255822504e60fa40038275000e09cc1aa83ef9356020c5984355800e09cc29082f7066e0d3ca9f80a9091a179a19bc2cf1392020c59d42f79436020c5a8427384e609d627784f117e109ce13a82f704e60d445bc427386a211345c1827316bd0bde13a869305ee2de45f88bad1a2a187c633915885ef0bdc1678b8284eb09d460242f7889a09d41678bb72fde47b2167c557111e022a13dc35f28e509d62268c19179209cea598d14844b30bc60b8b9718060d44275844d2fde022c19991ed0992223c3ad8bc70bae471c29a85210656072c5a782a127ea4d8a108c60106e107ae2da95990bb103265ac8a530c0a528a04dc4eb1805001e003807d8bda17744fb400d87d254f49e7400780fa001c37c83370e1e0034467800d0136121c4d1409ba79e003631a800700fa0cdc36d870f0e22026cb039239001a05f4108400d80fa001c04d83370e1e1be431a953d24e61cec8cd86db04da5d4c1a384bd265a581c91c8d0f044209c436f87110d6a311434e834b06920a3423981eb09163fec0d98d790602387c2e8818d2b520224064800d04e609d4112843709d62c3a13acf111d4a3eac03b8fd084e73f947f484651d3d003646a8cb70f4602f429787610eaa3e8c3c2827306d243b4006906484e73e2469594d91dcd03261808ea3019209ea0f5c07d000e026c19b870f0df218d436d960724721b7c38886b5188a09d41388269042236fc0f5842920210896a908b3e83d707ac1b48ed083d744dc774846522a103261b48e2d21e1026e31a800700fa0cdc36d870f0e2212f404d80c902fa56b491c81018202103a04dc07d066e1cec36d8225090e52541a3807d000e0cdc36d86b50df21a741a584811e0e48e47fd8487091649cc39d86df0e1e1c4462284bd0692026c0b88149036a18242ed945f2bf224a40f5409b8c6a337c6bc84bd23360a342398197031a0d3c139826706be022441f8dbf044232dc13d88d501361e8c59f837323625eaa04dccb719be35e421b843f0ece1d543c4879113c2026c16783fd05ed0b3e2978e291c76386c1328e5084f73c3c31e82cf10c2217c3dd91af24fe2cfc76784eb04ba2fec0fa8ae0844b001c03e8349069618d437c86b5188a0cdc388870f23361b6c36f873b04f605c46db869d097a11cc207841328a20fac1cb95a92f1e55142b892171c8212146bc8355088a08941f78f13202e35dc1e5961518d238521f7ce4103a21e7c3d289e1086a114c71283ef1b8d114e3e69072886b1d9c02684350796026c73544459af236dc21b843d088a3c4c6bb8c691d4d11162978efd22e639e41c98f5a86ab381c738833baaa6507c4f7427b8c6a1ad437c828d08e607143ea818d23820d3c135827304ce1234ae1883f1b7e39042ca8cb7247208841a38f0f04f60cec59f835506e616a43f082a30e462a221aac7a3023e04647658e951c2e023c766433b886e10fc19d835508533a9c2328ff486ab3a947e8811b1c650cee29791731f3a459c0478e7884f732dc720863d10d21d741b9827b1a8a02bc7378e6508ca386213dcf1b1de23bd4738827b015e1d943bd95331f1e11947c94337a6f601f2182c0410f5d03168cd80c91a4a151a03ec07d0152031213bcdc5201106b61f497da818b06b40b88175018906b603e8cd5030205f4062c42900fb001c31a807d008209a413a826d04e25a4c3a581ad018a1224a8681b3060a20fc8cd806b04ee33e2182cd81082606341ea81311e9637b2062c6350e96010400380c502fa067c20983d52f3e1cdc66640c58c6a1d2c00380c502e256fc0e18f2d091e1b9413bc6770d4233d2062c0c50082360420983d504ee1ad425f8d8310b509de1ea848f025606ac7a58cc1031906b6003807d018a01040d68305091212fc13b430580fa06b400381750302031402081c3091e04ac13bc4bd10b619dc350833a835b09c4003407dae06001c18285e500fa032409a817d02f25144209945f07aa379c145813507aa1ad40648de708e606840d484531b06586442d9217135209da080c3eb2c8101f6182847300fa4c1c0cb817102da36dc36c848b04ee15742f98dcb06aa557203ec30500fa360420981ad07aa120424481b5031a04046f6407d800e18d40638171107e01f48cd806b00aa0d64222885a835b1a1c2398db70bbe06b40b690191b960cda2efc6b508260f546c0818d038237b42428100866f0d540e843058c6a177c0c081891b6e05d40cb818708e61c9c2458487066e0c146e5879f0f0607441ac855d069a) (ReplayFast.packedGroup 6 0x5c8426847b7862e4f6490493328edf1dbc3db48b9854252623f6c6f713cd1b66bb0837087fb1b641fe412fa3b204ba109cfeb229a14b48a8412f8fda04bc10942e78d265fc2097c74b029e063c89597bd19ae19f433a91272b161b8c09782e72da522b62fe86171b311e0e3c1918e86ab0d548ca48a3a4064b0242dc61b109b18146cc482d8d2652ea3f6c7ed042520868e387591a75174618f85d0902319d433e86e28f6f1edc80847fb8bb21b8a3f6c14f19591faea9994bf12e51b6636c852d0a5e446a28dc22f0a351f560a784e28f6f4604298918a8f4b08cc3b34783a2fe403c29590088edf1dbc4ac900a8edf14b4297917a8e6f1adc183466d895a39d2109c33f04250d5680c852d2321084e109835507f9194e93083328b9b1adc99343558b9a084c1aa84eb16f50d5610985cd06aa1d2c329866d0a4e13ac60383510d5a1c9444791c70e6e2b7cbb08a828e6f5b143b1809316665a0462181eb8b7e07aa36ccfdb0a563f62336cfdf0a5a4492329c4eb17a5173610984f107fb448c7ee853122390d56893852d1fc5084e109835522463f7409083fd17b62e145f98c1b0d5a113c1a8866d2252442441681bd1cb602bc8fb8cd087fb17345b383fd170d173610983551fba44ac3a58653167e5a04621830486ab17341aa80f50db21d2c182968116791b669ed8b3c8b9b13bc595968127b6310c3a583058b7e1b62109c5cd04262d9c5c38b85156e2dcc356844f2755084e7ee932322561d2c1828bdb0426306a182c3050ca62f74575844f05421a543838b3f110658ac386d30f1829194e1a89109225247140dd81bd1e7a5b5c72d45cd8b9a2e142f9c4ef16e517362e68bdb15d22fcc60d86ad089e0a841a8869b0cc51736277830484270d443568212860b0c1456b43fdaf5a2dca1aad3f316790c165e689e317e90a6e50b8ea11fa109ce275844d0b9908965c183511831084e392888f238e1d64109822513d234ec517422595d2566c5464213ae722e120cbc3d5082503161098300816f1b0c8d040b1897a02c4a788652816302dc93980b0816f02c428c89430d6a51c438640b181620d2405880b72bce2cac25f822504e60a6c05880b7068a579c9b880c526461ad4255844d060a13bc349876f0aba220c406846b08ce0e2c2b992a916224acc52083550da2065a1aacaa7089a2ce459b86ab03ea22b415f9036860b02c405b95e716790a6e13980b1018a579c05b8b3e84f74fc42ab85cf111e49fa139c0b7000e02c4064d5e7167502c613989970162148c243827300ba02dc06489d113b214cc4d487a4819302c42918521090e09cc02e80b7044a12fc25e834d04f61b6c32680c909d25d242f9427b84e60a6c11241fba56e5602058c273016200cc0ba8225030212fc35a84bd0d3a1d14182827b038102c6112827301621b6c326835507fa188c1a69749035a09e40fd82fa8c470104023842a87fb089413980b7251e12f425f80b10c8e0ff41aa864d0db603244d49749069a17ce0fd8101018e0a6403643fd897e1ad425e88ab139a0ff21aac273044a02c432686d1016e4a3c36d84bd097e13a40c081750be603240d68cd504f20e9c6c38d0e81930d540648351119a1cda2f9c4bf0d6a12f4455805d1a1e27e2058c22504e617cc31180b10f051e964e286ab13fd02c63128583097e1ad425e834d0d420c140584623897e1ad425e89a90c451e0e05b8273251e1e0c4e889d9133e15744b2478384e61ad411284bf097a188e1a686a119f2188a39bcbf3089a304ca608bb88c47182ca2886d90ca117ce0c081752ec60a6e25f86b5097a0d34350829a81932dcc0648b8486ab2e1c5fa8c1b182a2eec547824f066f1814bca884084e7001c05b8b83044a0a3413985d3069630645738a8b06a2093cbb087d9256e1efc44b932524d60d54605427397e22e0c60b84ef2d2630641398351066d0ce62269712832f1bfcac9873d0672325a062c62324ed02de06280b7068a08940a685f304ae56ac40984bd032e06040be860b0201065e05b814d097a12fc11280c506b2065c14c8d0e8be70d6405b40c5816e0d24b4982250e9602dc1ac84bf0d6a12f40a692750cee03141828196816f5a4c05b45e78c4a1ae213dc043053502de05b899704f50a6e14d885a888b0a641fec29b00d909ee25e84bf044a02dc3c183fd069a0a6414d8cc700da017402185331352111439b827b122911164d985f308531cf44bc43fd844a02dc25f84bd05320a6c6878cc700da328c4dd8a2304eb237c4bf8605189d02de222927307fa09d422287a50e1e1be4112834b0852148405483e90bde02dc2f3442986a2001c2148add15022eb43d7d7b32ec10ff613a800716f214cc1fe8083160d09d622287a50db649cc003834b04e91e969bd84458e9611123d1c4ed0e6d111622287838a32250c35a870d88a21c341a64445800e11144d58c031662020c1394445800e1e0c29080070f0610542759195031211123c1c4eb04e630bc5cb8bc72fde48021b0c36128e51c36669870c844b5a4c112476fa7be50ac365475789da157239cc4ef0ab91bce37986ab26fe4a8239bd7e706a2022cbf7888f09921d644514727a43a1b6c2f246d98c1616d42ec80930201177ea288654844b0894304860b0bbd182630592908be75a9cbe697ef0d560a8a2f2c60b2d99177e36d86270ca9)) (q (ReplayFast.packedGroup 6 0x235600088d497230004a6540db8002036a006c001001917be00085ee96ef00046c448c58002231212cc00104b10bbe00082ee9213000448449478002251a564c0012ca1244e00096e4810b000404248eb800247e2471c0012b2501e6000807890cf0004a9e40e580020392213c001084d0bae00082ea85b7000416d48458002559a41ac00127d51c56000940e8daf000441a43ff80020ffa346c00124211a2600092188923000424845f7800217da33dc0010d1919ce35a8cf28c2748048ed927a8bdb5f2c90045dd90fa46bc44292b52d1249ac433834f194916a62f185eb0ca116965648f668b37511c151455f8cee32c217ccd0d05f1156627585a887e3188c1f8451b81122e4205bc10b016d054608a8150893f1ab4695441189ee23aa166c2ed05990856316821484df09bc2d2440782421042189c02b0a350b4e201884483371abcaf2407b8cfe01ea0adc6051a650546113831281d300ac169407d8d5e184a008c49f0a4d0006000838b2d0a00440bf815a80231a2403e8c85197a346403e8c85197a0044b9a95230d12546c172931711c500460cd80e9197a01f40b78185002230fc6488c8500fa32f41388558802303a4203921b190a32f47d28db1191e35cc00886db1a96322403e8185199605bc0008d5d187a32bc1e3814681d300041c59685197a321403e840700221b6c000838b0bda1774206951b01d205cc5bb8caf199631d469b8cef1aba354c6d18151122515662cd8cca802332f4642807d0d1215642af80112b820b82008c011080e0054b078c851ae632f4008800107165a14000838b0bda1774206803718b100460cd8c850cf619cc65e86e51b6601f42ee8715080e00041c585ed299a103400886d7025603a6048817301d132f6203807d0dbe357a62cc17318b132162038c8500fa1b7cb8c4c8580fa357a058c4bb016131660008ce51b3634046428cbd1a9208b4489c91304c9054662c826d02a13326327874a99270b5cb9a4407992600041c58406992701f40008d6d1aa9316601f803918b1323e01e803b191d23d631988f49913324c66481151911324e089811f192534ee20b8d3a8c974524298914e8c8b1914325449b893604926d5c6ff04a619342fb4a17942e3e6a6c9d3831b550c2618487908e2744ac893852b224113ce27987129b1b364c31b8d8c9b5f182cb414d95800e038a52ac6c3060d240635a84a11b2a128c0238a55120136ae7fc8eab1c6e3c5c9c683931ffd36a611480489b4f06ec13e42f98d860be26d2c0bd2ad9023e86090b71c9a42b40478f7a9b3b178c6ce4da3846a08bc8184d9f8bca182cabc92169a7b34f489243b18942128c35f83b09b33429c29890a493ef182c4fb840c9b2f0bec8d98d5b242e54dc6364d958cde19d42514d93a2f23bcc23191609b1b3bfc8c6846322d1361e6c68d8722fa0f1c8af4d8d879236326c8c02900563aba6c6c3c3079645922a2c5452c2d361e1e283cd22c5360e25f84bd00d935e601d80391c4115162d885449aef3d942988f808ddb085c4f38c9887a7128437684a307a64f42190c0630641359608e8e868c5f14946de862e9ab307d430182629937149c894416182c2326a41bc2930bfe20da4fdc6af13f520de41b85369a9b0224b0f4cb98d1611241cd86af102e48b465c4d09a74234226a2c24f0dee593a696c4371a590a0e3a282829a7b447c2988fde94c7298c9004d3b877a1bba2ddc69f0b764e0245fc44f117d34ae3578b4c8af31a7c2bc4d258c3a0e6c3fe92b5083e5c2c9154d1b8c5a5682689d3db1a2351cc25596b29a0b0d7cb354cfd8d5a0d44bc68c81111d1bce2a986f2990f0d446434cf9a91e02241ee840e99eb213c5a94cf38d4233ca2d9c2a905c9085610a85b32c2d33ce2e886e6922304a4a3546c18d822442670d2cb096d329610494489223361448848a7a1de32949fc432dafce0d444538877243e0cb266fc5971181335e31682190b293356bd68b5699871abca2497af28e53306bbe91a304f10cb61969644997351d49154cb78716169a659c62b2c2d32c633f86e682a7054c1ac905b073a330a655c60303ea5e6c90e8597051a4b449f34c9b82a605641ac96e504ae326a652c0f92831328e3e385888e2f022438b4c9b87f20fdc1ce8024992f204c1b84c81889622e2638c6951a2131b6359869f291531a62f4840891731a6c45c4c6786d64022632c35129c249fa631d2b71112209262ecce121b1311e4f8910e988b3aec94245e98bc217a43284c438d42481c61ac67f0dc9302e33a867d0dc92f364e092c2972338440568e36952b466c1a6940726e1026e278809a952709041804a7d8052009c6e84a71848207fa50fcdd70a623c524a4c9491fb515e66ac8578942f344c7b845b9952a40622dbc5b90b6e01b24ffc1e52b8127e62028c8a93ef17842f4865493cf09540434975a97a1adc4ba45df8c16177a4e9c3010d6e52f468286770dd1270e1d283fe9383178c2f58654937f3f5c5498fca92f71bf426982690bed2566c02909481b759a406d94ca9293441c1b490d6924f249c76d493dae621c82494c2fb10aa468a493d11108ba118476a48f19dca44ca33ccdf5285a3962338c6710cf21ba2475c6112d0523966c694271f7e14ac7e048d58d9e1b14346402f805e5eaa467c21d0601233631b8fc08423181410848bf8c2e) (q (ReplayFast.packedGroup 6 0x1bc797848f024101be03190c702460c34110803b00de3f2412492e711c237ac1c88791035643342308ddd1d890e4603180d318bd092603180d3049101be069806f04931e3462f406fa5ce09046f5955300de3932120c17f02ee43342308ec48357100c8608da52159049e031830d04f904866d390ce81b33544037c1a7219d018e110806700c601ac8448c7304820924831902f21a207744648fc900de06ac09390b70242100c85688ef06f20e4406c87ee824335fc86080bd205e00ac831803d090a34d48668d8b2abe044c09081191e5e431c76280d7121a30ec47795fb0aee164460443c7925a4332093d089049206ac120902f0056018c035806718e6418c01e88c91f92430405e8221024e1214aaf8531219e431c2438e88824f018c02a806b0226048408c8f2f218e3b1406b8c8b024d06ae0d590d080df01bc84441ab8796430205acf2f012f06ec867406f91923f246f580b5048240bc015806300d6019c639906303ba00f412490d10442121469a806f1e5e044c10587ab0f661d543c983cd078e546486390ad121a3b12037cdeb0442018c035806718e60904817906303ba23247e4806f1c9a06ac7bd8c390ee22382037c0b520c601bc3bf809698731ed410548c9848230e40cc816502ce39346f5825b119130e67bd909502f205f47628deb00e2433c2478f2f034e393405680f2940f02c4697448f8346433a242cc39090a431c09081d71f91121661c8a071e5e34d40eb8fc9023e04648448ec501ae121461c81d71f92047c8448a071e5e046476280d71aea486c16b8958890b123c24282da987313fc5038f2f03ae30e47bd81af0a9505163cc8144987313fc0eb8fc9219a281c79790c10a9602f4496879f13c206e4a998e4c809308d40244a0783ae13fc7e48113219a43042a5892d0f424b9c5038f7b03663934aa98deb02e24252503cfc90a52430405e953892b73cbc0d790ce924f256c712491d8c0a314a3a1c74918de17042df874309763504286870d140d1d0e3a484fd123a31bc2cb892718721d0c64684c30956182c27f809303ae58c4182976703d610241ee839d069e242c4958d6d093e357c506939f134d35b64c193f11335357e30e839b08962202646c1d726b9249e4938c3998de16d43a484ff1871249e35b8c6f09fa1d242c18927191a010c02284ff26ba5d3c37086d51a1a0c1c15882a9118a0d34bb24c8d924e31bc2e08749012613fc646492798de16fc2e085b5140e13fc0bb817d0032357c00c9557124d357e29f9557222a44a42328edc9aa704cc9b84d45817a597a691cdad2371341e0588b5c994b348ca6a86e88907120c240934e8097012c0e8434393c21eac1a1809681e703cc04b4ae38d1a51742ba48318c0a4ea4ae2825e8e1b010c99046d9ad26038a2eac18705c90ca68f291af2f890c962268b72844b148428685430a32148c11285d5064a2edc1f0835127e2305c386958d15cd0c961a897312f56223c8e38325245e3034ac686d915c50c9665286970bf615441a897ab111e471cb9883252b1a2b14bb08a60864b0d44bd5888f24b6224c41186f707c220c4bb4824d089a0c9419484d0864b11343798a41064a2a22652c3512f56223c3ac97310d2e5fc41a897ab111e1a5c2fd855124b6224c41186f717720f84418824d089a134419486f318260c9459e45d58a46143428c85210a8608945f88bed06a25eac44787590baa2fcc34897f08bab143428c854317e20d44bd5888f238e56346524225844a2fc41a897ab111e471c3ac85d5194b2b5cbb08a7a8bab2fc4173958d17e508962ea958d2e6208941a88ca5245e2ee2652c3512f56225c3ae888f238e224c41187bf07c232944e78a8d028f051c9294ca586a24fc2112c323176e089460b83e127e1175619185d5176e0894573870d8f5e2a2a2ead7310baa2b1451783e106a2093c2ff8eb28bab0a841a885d52f56224444791c72ec221546838a888a87143429085190a462fd459f8d530e1a265c5dd8c190c322bac1f0937b194a303c54786f7049e0a4c2a14ca59776306430c869d07c22a64547824f052617fcac28c151a8a1ee442f8ca49abb17fc1498d558f7e208c652470d8a4614346a98aeb0a3214845fa8c1b09de306c59f8bbb17ea1c344238c188e1b2fd45dd8a8f0c0a093c9e4888502ba1c326a9c50d0a46352e2448b3e92d316ac4b495452ae9352684a95f1107e397c19d8df88d4f12ec0eb86a69a6f042ca394d3388a2334c92641478c2e17fc12788ff05264edc577836f0c7a0dcc11683cb023e051a695ccbd0cc20caa218c349086134660d79472907313b441c4d018c2e0a4c2ff8351049e1c8c8df885f2c4614bc31e4cf3889a3422677c14f3011339615493db118244e47644ccb89da4d2426445db886e176a65ec44f24f212b4275941308d5126e2fe94b885ff0bfc24d4cb18d5a492c22791a6995f04ec45f4ca595de07bc0ca40098166105c00442859b3a0a12633cc672291311636080a91889324691489fa991f19dc1814c898736350a642cc7d2f92009222ac14d2cfd0fc622a821907e121961a88afe8d4f1434432868b0d86042c1af86a71932085c1854c41868a3102507c511141d15e637c860d0af1191635986e2800300043224c75800236aa488c0011221270e00089c292f700044bd4c59800235ea61ec0012699) (ReplayFast.packedGroup 6 0x12544ec899b09da1c34255869318ae15645c489f50716268224ac48f05fe124c1fa8031092a011c4c284ed2c16263402e939f0d56262a24ac49305fe00c41fa8047008a010c386849509d2497436d86b50dbe569cc0384490d1646ec18386ab123d1256020804705fe00c4249848f098e26a48bb448f85fe124c1fa8031008e010427f84ef22ed0fd601883e10082010c51183f5091e264c3a48a1303ae32bc0e043f59446274424a96a713261ad4930980706660fd4495449593a2288c1f08047268a113c447925b09a204eca64834f0e9601f402e8a0489270bfc24995b31365124e17f803100a6011c0208057092614a4278917709f212544c184a7898a19b224ac04500861c3435a86df300e1a2c52a89148927124cad9899e8927010402184931376075c0e0813b029a5bdc49d44938082010c0eb9772891f011c021959e890b183cb4140318082011c21580150026005c00c897f12f200c44b2848512c2123c3a49610891f0104023842b25c2257435686930c2e17f4be98935251622bc1a796e0890b0104023842b12fe010cbd6959f12b900c60208047085625e44bf80590061120e42088ae80b30104021805912ba5eb4508896103965dca02cc04700ba250c4b5884b12c100c64bc897f12e2185c349934b09e200c443e805912ba46bc354927f300e242c1fac34f08090bfe3a382ff0e8a0104023842b07ea1cec4bf43f5808e011439d89d9143610dc1e08a0d20ee45b41cd85811336461436d870c87831acc6c242ff8e8e0104023842b05fe1d144b883c10d3a0f3441d43c18082011c215804309422574b8f888f238e140c308958d13aa239c457976112690bfe3a2869d05fe0f0438683cd81622a621e0c041008e010c493805300ae131473a88bb078e10dc8b6847511610bfe02880470086015414e82ff078212ac25083cd052627221e6c293078f12b44c643c180a2015414e871d05fe011c02280411cea1b6c41d82932b4e250c4e4871f28fe26aa17fc04700820bfc85943b7862e1cda1c9c047008a1884ad743918c3e21321a9d32f0e110c0630c976a847b183c2d340a18d7e18acb3393e907b249a411e83012eb204ac050806c860318ac24142ff9c96105c85e42fd8c9a17da160c50f05810ba63508ca10cf50b361278c6306550b061b2862e84cb14945824249a96219fc91d42418baa0b82113c69b2d15080e21b8619106d06f630a84372daa129a0c1c5ff049e33e447f416d846208d431d407980f20fd20b3c5d7271105468e48144828f18c41ad97a4828b185c1a88146828702444f340b587a214e4a20407780ee397c0bc8e1d030239ec73e805708c239dc29f8a0680ef397c03b8e531c6e363c05a8c931c3902d60218e27019e00a4089941301f60af405a8790824f18d42a340b58086389c08880771ca6011c73680451c86005c6d48e7f016a1b841118e771c7a118c0a240b5808a390c0238e6d0086389c0888da91cfe01dc72980e10ece0efc05a40778086389c093814300ee504470e407782a237240138127008e39b400c81670a3605b41e083bb1cfe399ca1b95571c7a158403b416d824e01140218e431c4e045406c80d31c5605b472f416782f2397a0a8c1831cbd05161018e66824f049c0a1c2bd002e0154b9a8e1d058207fc71e4127824e010c71380451c86050c3e781508287011c7368e73077a0114021889b1c4e39f423a8e771c86089c08a80e1009a1d9c71b853f122e10e421f890b0bce2492093ce73008e39b40218045061a0c047138e7d1c86089c08a86b702a20c1c3e782a9113201340d48e3680ef011472181dd0086389c03b8e1d2e6a0af40fc87ad0f561f9a06cc22712d902d63708e76812f02c48f4408f86f200b401f804f845e013c3ef962e807b00f49b3406f822212543c684eb0289012e3ca878b10121e7c02584b680c701bc7e4808f1e5e044c0318e4d219e06cc7bd80d3012e1e3407d4097a5ce018c72690c1219e06cc7bd80972a9e37aa04bc06f1f92018c7268097219e06f46c590cd0312256204bd0c1219e023c797806f1f9202f40318e4d036654e47bd408f80c639340dc90ce80c7018c7bd816700c63dec4ad80631ef601bc7e4811312b205d40b88deb2182554c90983c680c701bc7e48ce90ef61e3c031808f1e5d018e04b8063016a01bc09d8095038a09f417f80d71a6a0b3468b8493076e19ea031c0b500de3f24674877b0f0e3b1408c94d9057a018c13e81291085018e0378fc919d23b1408c877b0f0e536415e80b500c60bf4174908904ca40bc90a8353000502d604a828100de3f24674877b0f1e02d4047c11319b501be86781a703520a040228063199a123c79790cf033a3dec06981a71c9a01bc863811721823af4aad953280df433c0d481a700c621740378473033a3dec7268075091e3cbc069848507a2430485b8f612a86149c3bc84c7028501be2478f2f219e06747bd80d300de431c32f87910efa069c72689ef048237aa037d0cf033a069c093806300de011c666406fa19e069c8608ebd091e3cbc0ce8f7b01a639342428d35216e023c06c83bd00de0e4c3c88ec518be2434844412787aa0f44047406f8efa550c860406380de049c0318f7b02cf06d4867406f80c63dec0b3909480c701bc03141ab9242104a090c0b128a901be242945501624252031c063061a)))) (q (q (ReplayFast.packedGroup 6 0x92e3788351133626ec46f83e1298a1814499882b2ca60e4c50641618a4e010c020814f037e072c52181610496266c9d989d884970d4449b8a11127d07e60208047120e1434625804100ee011c0f589070a32189c1ce8a430326244c4e6824d03f227641a8893e83f307e44dd88df141a13b419b41f983f20d4449d41f9a5f618143d188a883d7452420b913e83bf061c676406f80224dec511403186ca00c41af893280b307e4a188c48806300440238041006210ac483937b12f21d0c0208047085601644b240318e3a00449bd874305921c743a181ea802300c40ef806f0e020bfc3a5801103d706a40f5824b069e011c02e873d04ea0d7444792a124f625aa1aec7590d26155c9af88b684eb26ec4bf891d11bd07ae27c83ed235a07aa125c70109d226a428c81a903d7053c37e805300a2005c00c80570c160fb4bde84090cea19f426281eb072e56a43748ae3049500460ef806f0e0200444d497bd080a13c448b401183be01bc17f87010e9609d401881df00de0bfc380874b06ba011c02e851d0a3200441be896b2542223c3ac848286fb011c02e804111ee0d441be887d235e4a849a2898a86fb4ebc420837d1151004601881df00de0bfc00885190a3a131c380874b06ba0674023805d0082010c506899b12fe0e6c7a68e6922d63e4405987ea86bb13e413ac04700ba1cf41ae83c113b209d44dd43c18d56186c950881d111e1d649d7884106fa4e7c49d437d802e0154a0581ff192d0d764d3896b123a232a008c0470e021d2c02e835d2e5e04ec0a7814d00222834b7b82a280231c043a5813b008e01041be8933073a1adc68684050dbe5db4008437dadee4a8441c893a86bb2764b97813b029a5bdc49f42ff8062147c01881df00de1cbc39f852305fe1b4c38082c10e5618a4028804300ae0d744b8890b12c225ac4ae85fd28e627e441a85530d5e113c4738c7112690d7601881df00de1cbc39f852305fe1b4c395835d133e26ac46d898286bb18a4021835d13fa262c4e2891f093651cc34a88f886bb010c30e835d131a2614487843728e623a434a924711610d762a980510086015c357844f06ba272448b85fd28e627e441a88ed18e224fa1aec39b0d5e18741f0803709da4bfcbcb8d431056498425984b10ffa4ad4443841b10ea4ebc21b84390452227ca1742ff8e020b046868925121e242c48b8903122908361ce976c832701140208627051501be00a8013002e006417f820d0e7601bc50d89bd2c22140c308958d13aa23f44a588d12ec20d44bd9406f83be1cec037869d13b22a64388870f069224fc0c188ba80df1cec1ae89bd0d3a0144023804100aa140c3088a9913aa0a741be861900de1bdc1e088df052617fc12790af1a52391c18084192bb901be0288055053a011c021853311520a4c47290af217242ec794819302f211d47bb806f1d810f06022804103060a041af88a486fb0df44bf435d8e7610dc1ae834f137a25fcbd585030c22563444789d511ce471c49a959b115d0d7621b835d12fe140c30889d506fb24d40c188ae86bb1a740208047133a140c54c961f02fa05c4b97420d85fe077c0188a1313a20d74314872d140a147c4d9837d0582148c4bc8993095a08321bec047008210dc35c897886bb077c3a542ff83be00c43a2873f0593288c023805d140a1aac4e882c913261cf44bc97cd0a3226ca164d2a11122205c25689fb0851077e01882ff0132150429e853b0e8e1d240ef8a13109614244d541dfa542224c95a835d03be0b242888978859321d4286899283bf14244d9857b0592011c02081df134625e20efc59913da165c226801900ae1a7c11e95a907164a84447925b006e005400b83e123da134409d81df13262d74a2e824b8496063a0efc59d0b3e4a84448881711264ad43fe861b0d560e6c4fd922b08fe107c21d837d095e117c06980750ec21bcc0ef875086bb17f4950888f0eb2224c41192b50c360d7431d89c7078e21d4458850507810f1e457828d008e011402088f487831a4c62993a9116d0d762cc85972542223c3ac944d06ba5a04950888f0eb21a4c9d488a486bb005c02a88f30d3e183c0ff857485ff0bfc01887410e8e0d741e0896b140a141c28589a72f5a262a1aec047008a25fc506862b278d0bfe01883c10e8e1d2450289fd0bfa0bfa1abc72310be271a17fcc530a12269a018c0310e820104023842b078e259417f897900625a4c4ae8357126a11dc023804309da0fd409d94f3105e498494092b7110e20cc1ae95fd039605a49df853486bb0d3c43b4357802a01041ae814d06ae2c5223bd6c912c10f1e0188477091e124c1e38437092a365488f4495808e45b40208e710086249c2508e75022e11d44c1879b029e3e521e3c053008e010402b89ab0a2e13141e38e7489271cfc018448f933e053c1fa447780620bfc0238041091e11dc73a85db251e284c36d869318a6315c2ac85f9196e279223bc2ff006211dc023804309561284249873f1319124e02382ff008612ac2508847132511de2478041008e010c493847308ee10dc071896722d911de247847709da4a3c5094477889e11cc31497971052205c39f89fd07361abc1e38476891f2744947884713910fd61b294c880630bfc018849307ea123c24a97ad13b211cc02980470082015c2534495891e0bfc24983f50062) (ReplayFast.packedGroup 6 0x11342b08a970aa21bd41038291959e0f84b538619244d081e04186c115aa2bccb158863293902ae13f809d0ac22a5c0558aa3054213f45478a4b0bf615440f0885f060229ac3608a9d0b32162a0f0c44d0dea4a043b596a714d6020c3608a790d5e2a72055c2a104fe17ec191844d0ac22a5c0fa8c4d0ebe090cc0887bd0f8216842d183110fe220343e3875b19d646e4163846508c60a4410380ab03c214d44eb429189fe02645b542078ac2081c2bb91df0e95081e1a68503040e0a4400394548523430c9549056840f081c14e902a84ff02742b08a9715ee2a8469f8c2f143228541508603049e1d7c107825f0f7a1f043f887c70eb613f48dc82c71832118c2328534841f090c12782a1089a154437a828f0522155c5438589071e0e343e487c503c21efc8f2876b01de3564198853b04fe04f43b887b5041e1d4a2abc291051e090c30183670622566c0f087d9071e55fa04ec561152e1804277870b110a1efc04e8af7154234fc150824f18aa248c084c36704bd027627783230e020d3404e84ff013244aa04ec4ef0646158454b86010e1621f48f28883101a1f2c380834d089a1d2c2bb829505260a5c51b88dd151e0a8462781090aae29ac09f80a91cbe02743bd8765087a44822bbc56100c635249548247048a410c897856308ce12ac375457589de155cb1282a1159d155eb2187a68aab05340a94545846a0a843b087550ea21eac107c20f0aa9078612782a103ea180c22686990eca1d543b887ab0a7603b42a282630f7a1ee43f887ed23ca0cc409f820f0ada07841c6874c841f15fc107454584fe023229dc24f054207d43018699183a336409f808c84ff01c41f3827e8a6707d4301869919b2098c2318d2282130c4407781088a4b13ac424420b84161ecc48c40a18a160284a5244cfafaa2be2142cc37184109fe226824f0542307419887d90fb61ddc93091b908ca133a0aac45102aa0042051c2ff014609fc90582848a3713b443d451789de1c22287c44b0aa61abc43645078cde4a32282d6a72a120c02270d4470dba233a268cd03066512de3608083179d12ce0418b5a846f08dc54944b189f65ca2257c81713f5129e0a7845e8937053c43843578c2e0d5a24ac24f106107f62de81fd2871124e2818182891f198432e948c8143142c1d680a089070a4c18042e98d1a58e2008c01105d111de00886a688bf004469944458022283a21dc011190910e60088672886700442a2442980221bb220cc0111b05105e00885b6880b00443fd43f580221742097c011025d0f1e0088444860b0044182426f802209ba1e0c0111e410e760088e9a85a700441694259802209621c9c011125d0df6008868486bb004421943378022282217fc0110bb10b560088cd28593004466642758022251a125c01105a9020e0088082841b004465d41f9802221e20f5c0111969033600880cc8327004465640bb802202ea0b0c0110fa103660088ca680ef0044270406f8022327a036c0111931015e0088c8a80ab004464140538022214a028c01118fd011e0088c7c808b004463d402580220092021c01100d901064e1876e806f453429891448063383419d8e7a803312cc0e68534802f185c79140158c22060a009c11501b100460088031006e00540298012802b00540088031006e004c00b80190bfa014402a829d0086018c14988bb25f622da00cc011006200dc009805100aa0a74031829326f6235a00bc011006200dc02380410026010c483801500a2011402a84f90a320a74031828110760a4c0d48783117500560088031006e004c028801900aa015c27f8015053a018c14980172d9e235a00ac011006200dc009801500a7014402a829d11be0a4c031404380a2011c0208055053a018c14989a3115d005e028805518f257ec4c84015ac62011c0088031006e004c02080770a5213fc00a8693137a25840088031006e011c02089070026185c2fe850d2fd2260a00ac4ef230645d4b0583bd0166110440089e10f99004e009937b1425004e50d8047002a004c00b80190082014c4e480432c22241c3ab89ab0a3226349a2888f0eb250ac46840438c4614843118a1b131a1ab428e804280a7286c02989710c46141c28589ab2f5a2632029c0470082241c2868a1b131a1ab40238041120e1424021d39f135500de01880110326276c01b804300de25c2021c7310a46014c29180e3008e010c0d485251e9244fc97c914e80a7038c0b080530082010c1b281be80a716e43c18053008e0104021805500ae05cc0b781b51b82192c6c94193802200c401b8047008201dc1b281ea82c32594037c5250c4500de1a78051008a010402a8680806300c4037803705e6011c020820d12fe0e74521891306a224d201bc06f006218d40088047008201dc8a4913f077a00dc0b08eec806f00dc15e803100224524023913f077a010403b80b300863d24037863512821e243fa8442806f00c40089149008e44fc02080770166011483880431e9218d401b801700aa5cd47768029022234ec11181ff2095058605984431002200c4f092e719a2554c7c6816b1c0501be0b080310022011c020807703d60e74521891305e601bc0c9805f2f4206040ba972e83270d444a94161806200440fc82f3008201dc02381eb120e10540b081d70a125cbc09d814d03260934125853326b9)) (q (ReplayFast.packedGroup 6 0x120400e80210702583c27286a118b22ddc19b825b0d9500760bb83d502f643ac34f88c5003a0042047d12d009e37e48938473000a023c02c8f4101a6197c3c8877d000a069c4f78e5e8227058c002408f82c63e12027c1770009012e1e283bb224e121c88c40059fc600140278f85009644ac0c28df9266e01647a081132bb1012e02c8f41224e044c296845d222e023c0258334811f449c02c8f4108e611d40789118809f0014893912d1fc605bc895852d00b23d040d98e5f02d6246c6fc4005800a3f8c1c4852900b23d04027816b2a723e12027d12d000a14e47f183890a5237e40c880591e82044c0e887a125ce554c0d98e5e800b04c489680591e823f8c089803b1ac2448405e80050cea19f424084c512420ee41e883d9222e446489786e5005a0de408c804f208500166b0800521ba211436682da800b4484047813100b23d047f1811300760014262892107a20f6488b9119225e00b411a82f0800b3f8c89080bd011e11cc002408f9fc6023c895852f2241023e7f18389026244b402c8f41022635840b780b51f0a44640fb84c512420ee41ec9117224244bc016808f2086046486e8235045907de7f180591e8205bc7c28473066a06143c683411bf1001602c8f410226001208cc84528b900160e887a125ce1e7c3c592f729f23e14002816b011a37e207bc3891fc503c69c991a323661da4a698cb281af02f41e48406815f05fc6fc4059a25a068c06b9337037206bc7c2812b1fc602bc72f80f72232016477080290232034413f81bb221e0dac84a9121077a550c3bd878701e20af49b886e105ea44bc01e906e81ef04ac06b8529077e1e0206bc3bf1fc609fc0d78f850372397c0fb81191dc2089c0924059877e358406b81bb221e27c468b921b01ee41bc15e82d9222e1b84821912f0ac601621dfc48b224e126488c83bf1fc611cc0579337080d02be05781b91cbd09fe0dd8c46845b034c01d80bd28c103ee11f95c3131e189c1ff402b9e823f8c86e811f01f5004e08a803b045a00ac0f7816302ee3e146fc80d30906004c3b0906f25ce09fc7694483815a0eae0d38e5e871f44841e586e1225d0e2605e912086a7066472f42f1817a0ef4b13411d823a00a41e4893080ab08fc02a42c78d6a131213fc23900a9089e17882f52892486a10fc6410539021e10f8086841f185c30c8bca840f151c11c950c83c318b410e90ef2fea0a2c1d580a503d5073631985f682a7175c6ae411b886e1aac00b40ef8d6a5dea076c4bb284902ae2ad944721de5fd436083872b91027622c8024812f025c3a1809701da027430583e9122502762b08097015603b40778a970dea02745758c1b170e180438582a11106483c2a18bdd044e2cfc3608c14813b025c07697a90236158404b80ab01da03bc1f4860b089a5c5c0548cbf07320becbbe97db02fe061404e8af9099e2b5430088831a3a205ca098478813b022420a86350ac22a5c04e8b9b14b625544ab8b710c021c2c9d981f512c60d4c4428389039a0f2c37787bf0466097204ec561152e054c0f08a1d14422a8c04e824f0ebe083c6558fb91f523f6c36f8ebe83c30a842a886010e164ecc43e875f03c2292a0a9cbeb14f21d7c957411b8ac2025c07680ef095a025c1f4844d0ac22a5c90780a90a4256745f58ad516e20bec66582a12efa175c044853314f103be281971681db025c4cb8097015603b40778acf17964f2453540ef812e02ac07697d5012e02ac2268af923da20ac3bb8aa30c064f9c2cb8b53288e30b40ae824f2bce2e6a076c44d10fa4a0407691ed179503b60768a6b10fa4a04b538a8e81db18042b08a971106203466e887d25021f1c44287bf089a03b4b53962515d6275c09d81f512c626dc0a9838f071a2e1c3f682a1049e04f4500813f058e5f3c08d854481db18042b08a971106203466e887d23ca4a043e388850f7e1134567897d177607d44b189b7071e0e34077820701da15545b187ed049e15d45008d592f9e01c42a242078f8e0b1c1508b632bce2c6a077c0ef096a11aa055c4e909de13ac0198c1a813b348457c4097815650fc05586f9012e02745cc8a5b04fe093427e8b8728f60a8c4ee8b63040e5aaa13fc1f515de1ef43f88ce72c5a4f9a103c5fb104613f42418b868157025c04e80ab173613bc5cc8a5b12c6165c2cc95e2815757b4055809704fe04ec29d8aa1040e29aa29dc13b09de18049e487a7110a175c1f087bf264a0a461498bc884ff02aca038b1b2bda158454b97dc840f13bcb129261110e5132055d5e716a65a54af38b3f012e579c52584ef279222143bb80ab10fa4a043df89630b2e07d45a88b4d27d22bbc59485d70a4902ae6738b50812f0274560943f01562bac04e8ac104a62bdc57c934b10fa4a04b538acf11f648dc11c833f2bde053414e874b23364dc493a80970abd02ae04e8ac10ac22a5c27e8af904a62bdcb4a8acf2bde053430c8a3724ea0a4c04c94ad0cee19fc031859726e61b9204ec561152e027413f80ab052628dc55182a10c22140c27e8a8f149615440f0883d10be081c2cb85992c7d081e2fd85652ef20e2c94d8a6a815702740558af9040e13f45754207815628dc127827f0bf6154437a8291013a02ac57c827f146e081c69386670ac22a5c0418ad50d822bcca4e8863101a205c65e420789fa2bac557824f0bf6) (q (ReplayFast.packedGroup 6 0x1f9467d8331069e04ec1198b350d3611340de87a916361aa435783e90c662ca403c85f7016209440374233857a1a7430886f90d6e0f241198ead0d120b4c022840e87931adc2dd830d0dba015c57183c901265aba22fc2bd0526093c42a8b4d1802215422684eb0e22184422a882b2d4e13245e283dd253602a404189292b39115638887bf070e57d438b8346888f1a7415e8f97268d1106186801c88631ddcb3893e6880f1b04055852687b31ad434e86f90b5a0f4491c8491090e079c5388c6c87a316b42c99545247101ee03d858c87930a4c1ba43c5ab962bca1dfc2930c2e224c44b88230eba48f4b3b89c6877b0dcc1b7863b0c7a047c0b68d4487770d5c39191bf291e217c1b9836f07c259cc91e43ab83ea46e4b2d825c8743052c1c7c0a502850e261a88446870f17fc6aa43838d4a053cba643818e762b821bcc6af19110d4e12a802486835e640ca4337ae1e54b467342c18a021cec16043358d6a117a189c6c315910bd630c923c85e318c491a42db937e434c1b5907a85b330fc06c42cb8a921b7c2a542c78d420b2c33d40658b6201a4032862d1a3610cc1d0829d8432009213fc301199e5de213dc371012e2a120aec15d11264a820e6c6110399096e0ab827f1689055e13d8b4704b62d0c3a1815684f709ecb498b2082af055c59b427b84fe2d1413d829d02ae2d1a14ec27f168a1a4c13d826516265b245968211297109fe12d8997168509ee59b825b0e862d0a12dc25b168e09ec2e98b4484f709ec12d8b470a462c841328b130a26236c59b427b84b62c145a3425b84b20dc413d825b16061844249427bab1a09665a2869304b221f49d4837084b7096c59b8157287e2d1212dcaa908622d141b891cd10fa096630b91af2f560d3c1a88b0304b22cb424687210d5a2c8212cd1af2f560d445818253069e4a0412c8b1323c657dc2778b4484b346bcb8f8b212f560d44581835d11f648dc79a923a82af09fc581825904f62cb40ab83f30d26145459086ad09e2253c12d8b43102e057c1cc851d2fa109ee14e834f04f50a7613f8b0309da0964a0583711552473443e8221235e2c84950835d168109665898259165a084497d427f84b21e8c596425989e2053c1f6966d09f25c0c9da8b131642112469686930d5a12b45a1825908ce182cb1a41b5897606d2139c6430c9217da137c38707060f6a055c0ab2fea43bc1288255056a32a212dc88311224e8a12cc80b101a46bc44193a2846b380431b8dfc84670accb7f4231980a025c612422d8c160f541ec8c68844f182c2064037806e3faa056c0ad062507361f481cc84431ab422793a110fa1c242e285c92bc107de1f581ea83c312b4356815f196220542e7978083a3204c30381e52b5506d60eb854c82ab4f6c2e68048825b0d3400241198b2a57242c741158c9a17ba089c6771869041637e815481fb020c62240fb864633d207bc0830fb902ae1af81e0810b0aa40554079810a01e2078c1d708a9035e12382ff0539030635a84bf00d20414b6d40bf8d6e1eda057c67d1971023e02b89d280b31bd4139404f8dfa09ba026c04504b1012e16f85b5188501266138097180d00b630584088057157c33b867f066e1b92014c66f191d00864278098803b1ad405886e68027063416b8190800b001407b912d075600140599120800b007489380591e82001477080cf0026448499b8713095a05a40bf8f851bf235f432f4013803a449c0028ee10042118489596e300b23d0420191211bf20f24014802b1f0a00b43b88012805b007489380591e820014770811119c100ae067954d25ca197a014c01d224e448406b8fe28043007489380591e8211d488c8473000a03c4b71401d801200747f183890a5201647a080051dc20444394401d83ae002602c8f41000a3b8400483d507a20f6488b911908ca44aca8c912f224201647a080051dc20444014878d0f221e1400e8da9116a0124837904321ba078c4a082bd14e1007605e80b9015e3f8a004d12100b23d040028ee1019e04440048d2f08e603f43c88021003a5042010c0591e8200147708111005200ec02986e100c644bc05f83cb0f49007615e80591e8200147708111005200ec86e931d00aa018c05f82310ece55b41e591170ade44ba004d12100b23d040028ee1019e04447f18009225624b43cf878b10b211cc744802a801300747c291211fc602f4896800913e206d48874009a24201647a080051dc2033c0888029007604dc74486e1071e02d4239912f223203f43c88767001208841198e5f1a1e425200ec0050276063c002813b03163f8c0028ee1224201647a080cf022200a400e847301fa1e443be912d090e4464aa1804d1cbe08840608418803b001477080591e823584744941326620af407d931c8027554c1a94005a2420074009800502f644b429f817703550076002817b009e449c1e48df901721c4c0898f852a9a1dd43fb8441082a01647a087710f1e034c009944322324e4c2094013800a058c89680591e823e14069801308e600140bb8df900e2449c02c8f410cbe1e3497384830119004e25e800502c63e1400e9117005a11cc02c8f41007635840bb8df9225a2424025848321ba004caa6811520861dc43b280550462018a00ec005011e007429f912c803b3584002808f07aa05ec8958163025a0b1c38c912d02ee) (ReplayFast.packedGroup 6 0x3f634d847309fa009cb9686f70542321c5478c15049e154c35787a9183217fc07e420389fa2c020e6c0270af21b149aa40fd89fa2a3c14987bf10462bbcbdb85970b5a03f431d403f802a080a01dc03f007611fa0c1c9bf05b60da41b6908a817f1be434e86b50cf5009e1f684f70c2249cc0e680bf0466009c258886b029e5634bde844904b217fc149818316aa10dc00b8afd0d5610841514259949e28ac150869b0de629cc31680cc811b02341b8423390d608cc013894524e62db2119c233004e25149398a74846702fc1a88027128a12c49398ad10f5e2e82013c0bf09f6096412e8611030602fcbde845708b219f4345958d0c220734356825d2526224440b8259004e13ec67e84ad13f6057c1198a3284bb02fc01384fb268a224440b97bd08ae116433e868b2b1a184435681cd128a1c7427e84ad13f6057c1198c1084b3009c27d886b017e1ab40e693451122205c308958d2f7a1a2c33e845908ae12b44fd815f054608ce1cc8258804f13ec435869d017e1ab44a284b126a25bacac68233149a2ac45af82930bfe185c94988930eee1efc4118411075602241a08026846713ecac68611128a02fc2588233190e060c5144233990e2b2a10dc4ad095e22420e6d58d09f649cc27e8033039a02fc258821b14c200545db421b89fa086c5178cfd14dd086e27e8351002a2b9cbfb8bd8839b13f4939886b017e12c45298b6717061ab4149893d11261efc20897bd0112024422c845704ba00940f79303160102fe2e981cd10d613f45c384fd039a12c45dd84fb24e6053c5478bdd049e080c05f8aeb0066306430c821b181e4e1c24e8d5d0fca0d7c119421b84860cdc2cb9447182902fe27d834b0706261c15480be840713f459f41cd829e064c0e6814f09f618441f684f32b1a49cc43594ab040629e45b88999132a2b545f482930bfe05b4180834f10c221a459487bb0eba08cc6268be08407053c27d861107da13cca5581cd2f7a115c22c867d24e621ac25882032b1a12b410d8a3715ee0bd44318817155e27ec1e2421b895a0a1452d8b9905ea218c40b89fb04360a8a142c69b095a1bdc150850f050a086c54e879d14160bd40b6886110d20d3c3dd875d169a08cc6268c20850b086c615425987a25d2461b80248437184420497492726335c012420389f618441f694ab039a5ef422b84590cfa5634939886b096210dc204974917322bdc9c98025095a1bdc34d82a10a1e335c61541cd89f618441f697bd08ae1164224958d24e621aca5584b114d62e945b18033159e093c37b8bc9039a1a6c15085ff16361044204974901120e2c9c9802504c21ef43f8962b23722f145df85ad0436591a0e6c29114d506f655b8a2f03062b9a0d2c6b700d6019c2de83190dd2341c262416d849e1bdc30c8437052648f42ff886110d2471c3dd86690eba4edc19595f507be0f8c1b982a7054a5a1c470415d992248aa0a8c2bd137e56ac6eb40fd8c2a3052077c8651669016e25584e90a561dbc0d29144805f0d2407e808d02ba1be4149805b011a057414985ff02da0af434e815101de0c3457e835d1a0e2bec2cb8437005d05b60ae834b1549057614985ff0c2e093c47f8357237e523cae880730b460dbc3b9837281fb0d24046829306a203f41b4834b02a31be42ff805b154a03bc57e835d15f610dc180801710c6199c65140fd86a21be4046829300b60d2c55280ef15fa0d749398afb15fe13ac10140efae3e224c3bb87bf0a060eaa02dc5ff288e0214055859700b6218c42f87f1235e4f9cb8f8ab2811b096c01e8027052617fc077835700b621843ac942b011903be2cb803d004e4a0ca2380ef011a50ac43e91af2542166a077c03d0c2e21341a8824f0e4646fc4f58c1f24d61ee442f8150811b4a0c5c6403d8d3a2a64013c25b037a03f414985ff0c2e03bc47f83570e4646fca4780270b2e217c1b7837300e6511c91e816d017a047c04683cb0ee2359ca27803d0b0e277a077c15d01de07320dec0ef04b606f40e6d5e7069906f612d835102bb03bc07e82930bfe13f41a48b7f157206f422387110e1e05745b4971f1126005c3df84372bea35345ad415da4e602ac0418b75054605745ad40ef8696096416986a1039a03f414986170e3a18d4af38285171a0d5c8df859701de0dba169c1cd06a20d145c64285839a185c142923f0d5a0d2c5ef4285912e1d7444791c71126208c3df81cd06960d144f581451719073638081cd069a0534a03825a839b1c0414281cd04b103be18680ee850b0d1445685ff0c2e2da4356882c839b0aa435088ad0bfe579c1898b75294612ca07ec1cd049e185c38e8635050a2e341a686a10d2650aca56887d0b2e46bc12d8317120a2304077874b16d214f4260934501fa2d6a142c1cd049a57bc12c41cd849e093414985ff0692073400b81bd837a096a0e6c4fd16fe1be421b81cd16b506f635586ad054602ac5b4407980f250fc5c74079852617fc15e83230dee0a84037825b0d6e12c493997bd177e2f84224868b08b2115cba48301004a1a6c431962b050901be1498447049e17fc38885d300de2fec12d8079177e1b042e985ff0526093c5fd825b00f22efc1f4861101064a144398cbe80f3186421b83e1037a0c04610885f21de1fe4ba5406f8526093c15086f70bfe1c4430886f908be154c30a83870fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x13f401f8997151500fe27e8635007e02fc02f95e714a60894036405f89fa290201fc4fd145e1a6c226943f053e13f452983510cc61aac54480ab148100f601780152b1a00f4af3803f06a202ac04182a328fe293201fc44d09d60ccc0459261111e5a9c26491c70bae579c01f8cfb0106293201fc083145100f622684eb002a00f41a883330116498444784c9238e175c67d8a24807b0054a1f8a388067194cb53402f802a005c53c869d079a005400b8a79007a122400a84fd151e005c53c803d005e2a84af38a5b0d3a009c54284eb04f628dc1508a990b7600fc04183d914d60d1c54e96a7086e0f842a9882b105e4a0401987fd10464adc419841b0a6e15f431c863f0b960dac67d402f8d6a009c3a29327005e09ea01ec015149500ce00a84fd151e009c54284eb14c6563451b402f80be02c43a293da802b005c01384fd0d3a4dec3a285032b1a50fc54c802f006617fc30b8015052601bc34d803d04062d9c19280ab06be0a8ca3d92a10de60a44449829f104601e201ec02f2b1a50fc281869d153200542ff829300de009c01e8b6515fe0a4c2ff80270156020c151811b16ad00f634d82930bfe1d1422684eb0a0a00f45aa8afb0526185c2ff80ab06be0a8c355947b0de64e84148829f10be01e60ca954524e101be308802709fa1be455b8ab5156614142758ab10a4200348644033802e4dec017943f2b1a1d1427e8033160e2cec5558351004e5d8495b889700de2f4403c843480df13ac2294033a6f61d1400b802f287e140c39d802709fa00cc0378b7916da2e0c0558083182251fc5af406f8e8a1cec01384fd06a20e24608944701560d7c20382150db616c45ec82c9042500ceac6937b0e8a005c017943f004e13f45738ad1157a2b74bf796a701062b2a017c69d153250fcac685030e8a1cec01384fd005e306457b8b99046230145f4869b049e0a842dd844d09d61ad40588b510216069401f8033059214841ec838b242e2f2425296a70d1620a4417880d256e11bc195833101d60d3c09d818d2272024c047403f816203da017c69d153250fcac6873b004e13f40178bdd17aa2dc456a809700dd00beac6873b0d3a2a64a1f85030e8a13f4058802f04662e1c01f85bb044a03da017d58d0e76009c017958d0e760a4c2ff869d153250fc01380970a0a0294567806f16c5029639d958d0d3a2a6404b943f004e020c557806f161500be570802f04b100f605281bd0079029639d8a3105464a84449888f02ce1152017c153005d01e601383ee80db0d7c938821700da052c05291c080830efc93540338d6e1834187969f26aa079c0f186dd060d005e4cb869d01fa005c01985d3039a0af4020844f0dea140ca1f8a990506025c308807906e10a0e5508b99184a0a8412782430aa21a642cb8b51288e30ac357962b0ed61ef43eb87c5264a566c1b38588839b0af4020844f0dea11cc35195b1287e592c2dd8a9905060734169838b173230ac275869b2f620a8415f42d388e60af42dd86a32c960a0c1d981cd071612b4275869b2f621564407880b250214942eb83dd0b9e357465f8a6a857f5804405427f812e2bb2019c50304fe4e1cac686a32c96005c23985d30b760a0c57981cd071600ca141ca310d660ebc1e840338a0609fc9c380fd095a005c02089af2b1a2b042758a37049e00cc24e844f0d5e18546ae880f10322ea4234427fab1a005c13f85d315d909fe07e958d002e01042e980968067563428180170ba600cc57b4041804e0104ac682590ba62b8212cc503004e50fc9bd80330e7630145428bfb16fa51ecae88243180259c40774041805e01040a9c3230d4615840138a9925e21cec542874500de3012020c6a3004e56341c092f0805f1a8c013850325e226bc39d8b7c802f03f423980270df21ab4017860d0d46563402081530a06592c54c92f1135e29444cb85bb16f2185cb8f85ff0526224c00b8d5d086e093413f8b5682a71a8c239815325e207341c5825884ff1c541424259889e1ab4275869b2742202cbd84153932e1a8ca1f8a9925e22af451386172e3e13ac44981532bc1010607e83510082321c169404181fa56340138c87057e265c56e402fa87e010407e86f904b200bcb8f92a105460a0c55e8085160d00beac6889310461a745138ab90a062a640198abd293a00ba12cc04101fa0b6c12c40e7886e107420d827f01cd0b6e1a882d38d5a1c9444791c724b6224440b880d0a4a175c69542598d3a096415f80272b1a2b7215fc6ad06a21c9444b875d111e471c44888171126208c3df8027095a112c23e8145054f56345164041808203f2148c371007a2e2a142c0a91345097640a881724b6224442485cf24950106356871d08e6009c27e84ad08961a6c64386110a060974275805919e64e840e5880b2f6250541c582bf18f2104c94d95fb0a4e010434386df21f109762818611004e50fc019871b14a22dd45bc81bda8f600be01782a281fb1a74ac685d301fa08cc0de82598e8a4bc20dec2590c2206f212cc4fd287e321c5bf8a531706080ca3d971f054610c44494233804e13f45fa8097181d03f62e9958d09fa1a74306899726f606f454c943f2c9608cc5c3885501f908ce27e8473004e1be46438a531706080cb8f82930bfe185c35b81a51126208c0ca939703fe33dc33d41bd89fa2bac281943f0379) (ReplayFast.packedGroup 6 0xa4c17388850f7e093cafa80891b020212203c1db019a2b84602869307de2a1459a8cdf24c903360668a8487e71a7c2da8904819b076c1f98885110621f43df87c723ca0fe45be959b07ee2fec066810903de204a084c24f0c0a042450040cd87e621f48f283f916fa0a84066813b049e0af40de88850f7e301414995f5007e02241c380152bb50fe6af38b3487ef07d4127959b1a6228021f9d1cd03b506ae0ed81ab17f62cd4b4082a9062e165c18280f5186506ae2da96811669065e0eb817702f606aa021d455032e010a17ec0d123565362082c4ad0bb50336127833080a310dc46d82f514d900f627c82fd019a014436486df07e61cfc01e95d3020a04bcaea81711b5d00f617e83f30e7e146428e803c87e70bf41c386c92f7d0bf606686df09fe14242a44013829e004a04ec6fd013a0042066c4f905fa17d42f585e3029e033217ec4f905fa0fb43ea42fd80a21b2417e84d905a90bf6284851f070e069c0d486fd2586191c17e405180a20fc6bde814f0d1649d200ac0150a9d055600a8154841f00541074049802a0122010c01500410fbe00a961a87c7005466440fb802a03ea04dc01501350f7e00a8e8e87b300546de43d1802a33fa1e6c0150d950f2e00a931e8793005498543c5802a4ca21d8c01526450ebe00a884e875b00544bb4387802a1d2a1c1c01518190e0600a8a0286ef0054510436d802a26c21b3c01513590d4e00a8c26869b005450e434b802a2d2a1a4c01516110d1e00a8b32868700545934341802a2d8219bc01517450c9600a8acc8627005460b4311802a2fca187c015139d0bbe00a89ca85db00545b742eb802a2afa16dc01512a10b4e00a894c858b00545bd42bf802a2f4a15dc01517fd0ace00a8af4854f005459e4297802a2ba2148c01518250a0e00a8c1a84b3005458c4255802a2d4a119c015170908c600a8bda845700545dc4229802a2f0a112c01517c9088e00a8bea842f00545cd4215802a30b2109c01517cd082e00a8b4e8407005461141f9802a2f1a0fbc015179507ae00a8c2e83cf005455141e3802a2e5a0eec015175d076e00a8c0683b3005460141cd802a30a20dec0150699069600a8aac832b005457c4167802a2b4a0abc01515bd054e00a8a34825b0054578411d802a2a0a08dc01514ed045e00a8a688223005454640fd802a296207bc015153503ce00a8a9e81cf00545fc40e5802a2ef2067c015171902e600a8c1e814b37ec7a190451fca425c7c39131045655a2028c015069a0142050c0a1014a44d42308ee2814b118c22e8ee6814323c48a5408f802a2a5203ace9d1db214c476b4051ad92005436986c90dfa0ba4028854f0e96053c0c785412ba9014637e86d30dbe1b7439f874900a20c6c04786470c9a5bec050845707ee0bbc5c882eb0bee0bb40e889ff0dfa0fdc2fb845706ee01d4097826909aa071a03ac3c70772131cabd814f02fe571c0bd897b14fa02e40528ddb1baa370c6e88075016603ca05ccf7f1e723b5c81d90691cae01d406780e8814b02fc70980a51ee63c74836901d20d638fc75c8973045e1e6408e40a58172029205fc0bf1e76044476c40bf822e359205cc22904464102052c0b90eaa082c1a181dd1c710286047864711d6014404780a10dfa07ac5c8845904a20092050c64d0c8e1bf41fc82550bed023e36e80a080a31d2439f86df0dba023c02880a18c4e2704475405198c24dc43238c7500a604a405081f909a60142050c3f707e6135c26d84dd076204ba047cc3d0142094404740a18dba27049b8812918c2014c37e86c90da603942fa85e30bde09a40df408f8dfa0aec5c8845706a5022e159961280f30a843788891111e21bc3ac978280df165cb2b4027802a009c0378a41149213bcb188a3e804f005452480791496022c52385fd00de29040508a3d25c228fc3818a3b011e142c52280ed014a21f48d7926b069e02a4b88928503b60764013842b1bce108a052c0151492022c4128a4681430054524808b148e028444787591049028603c8a4b01165c7c523408f814249a41d6850b07e1022e0378743148101e603789db148101be03c969300dd01e603c8a3d01165c0c51f408b802a022c5238a4b149213b403c8a3d273e1aac52292b30aba28ea045c015149629242768079147a582c51d939f0d560d745224079802a292c52486ad011601e4525408ba73e28fa037c08b148e0994037408b84ca28ec00a8a3d14922e0410881570d2252e452b8a3e80f301e4b368a3a80f300545249345111e1d64448880d0d2613c4a3797b10bf20e2c1f6935a80df28ec00a8a4911b65aea02fc55500bd00f6313860b007a149a02fc05f27b600fa02fc6270c16017c36a865080bf189c305860900be1b84328405f8c165d2435b86e5060a04ac20481f712e900fe00a812c807b053c05d402fa3661ba2013c4b907465ed40cf84a0802f35dc7bf40158ba600f400a80172b1a28ac01784fd14de009c536844d0d3628f48ef8349149e0a84bf786f32d4e29cc3608a5c807b0054013803d007e265c540403f805e0054013803d287e294430b8015004e13f453d88b306a200fcac68a2d0542017c52f927b18ca22444478895235e1f1c8e38cfb0b96175c03787ff10be0c0414b80e680df0c44162405f802a009c0418a3e807f009c34d82a6807b00bc00a803d2b1a)) (q (ReplayFast.packedGroup 6 0x1a4cb6481038e0e21f48d783f117324a845838c110d8202ac5af934516d9026604c80c916f103c6602825306b214a49508b311822501c15898028193579c59840998052025427886932cc21c1a04ac09513b603240148693013203c4382887d235e040c27a8cef029e5be40b08143268a2d7c1a8842124da2f020a1c02916da0d44936842117c5040e01486930e0a21f48d781d72d2a040c0a18a81175a0e44af38b78828700a427794a31742579c5af96550659040e01497ad268a2eb2078c0950132075c014860501e233bc2888a812f5a03b453a40f1812a58c40148605012a026454080290c0a1ce453340998052276c04c85c92c62017c8db84068133276c04c9631180902664ed80991792314c0144099813203240eb85110a96075c00281752c650326b188b3101e200a42778b0716a20d442ae97ad080e2c5c592887d06ba46bc06440f180522cc42778b510aba03c458b40c9a4d62d2204dc0c70319025601480c9012a4f7c43e96c92502032404a8bf10582026a064c0c9170602540148c1901e74f7c057c32910f9026e9008bb6812b00a42778bf109d22a2ca15887d235e025460c809b2df22f6204dd3452cda2eda04ac02909de5b245f84037899a53cc1f08ba0805300a41af820a805303cc0578313012a00a40818523221602c404d9151030200da079c0f303c602bc189809503b200a40f5838706a25fbc8ab85212d4e07e2081c0f303c600a41a8969303d503ceaf3820a815f00a423b820a80db14340eb835f00d90256b818029815e00a416081ea805302540ec810303c600a409d821306a25c8c9db80f28207053401440af8416579c0fc80290276082c10981e3012a07641f094c5105620a44179261256e225408181eb0d7a0d8c05782b305420cc412695910c62467469281af09c20732057c20b06c600a410986d7015e073468c945882071ab430f8351247d02560a78029841602540f580290e6a0c4a014c09503d600a4b6481d88053082c04a81eb0d7a564404a81eb058207e410583630426113c37d802928e6512404280f90412066c0e64029871e050c04a81eb0416467422f81e3058207e41f083630426113c37a80290372138410181cc805302540f58631041611c416081f906c606fc07c8103020e00a40e6821d21de10cc140828b2726178c91140298416084c357861d0336071410486d30051050e04a81eb041646741b181a3034e13840e681430407080c3698506840702540f582c103f2187410986af041611c4263845f03c60f841b1844f0dea1af40e282b50616082404d92fe838b0acc15080f3049e0094b2582030d32115204ac1c504761c742948387012a082c1db81d90a3a0d7c8ab43b784161c740e28529280e084c356823b0e4a224440b8387089e0d7c689803e838b082c1af83132f82025611d82130d5a082c0fc861f247e11744498891111e1ff440b91c708be078c22c835f076e107c04a84610626075c0df81c501f22a440ec446184261ab40fc823b0c3e48fc448881708b2057a22fd407041508ee1a8823a88bb0824109820b18d608740e643b78416084c2eb8cfb05660aa4225847f01f20eda22cc20b04260e641cd90ef0399071628481c488ab1544a49419b873618740cd42d985b20b7a0e2c14f0389114e3568342888f0bec902840c887304c4663443585560b82218c1732d850c562cc83828477082ca0381e2838f08cc1a8828280db0aa405b810b0d8649c4036823b062a071c25484a3013e331a215c7670f1253642d2442384221c2a20ec5272201106e22686ad095a342215bc691056d0ae634f8048856f07d424a4135856e0ae2004c1d70011010e444875d06e9002636f8009016247a436f8009016205f409a8181008510461c384df00090e361c687a3111e2aea19ec0c312010c0e3a189db07de1d0c4ed8aa106060cf4b0e80f100be28dc535944d10fa4a0498c430393b61d0c55085fd03ae00fc17388851046009c35b88c1062e0aa41af8597118e0c0c31d821d0c2a2a721cfc889112e472a0a0c1cf087e14da068d6c904ca297c4ed8a7b0ad21cfc54088db2d5901c6807878302ea061c0c48a171df6382c068807111c21dc43b687870f2e0e7c0a082bd081f0c8c01f406180d2018425f8438880f13bc9ef4109a39a2214441887d0f7e1f1c8f281092b350fe64f4888f193a4ab48e5438da4b61d6428d42b98d160ae440f8024850f1ac43a0926684c7208c3df82930bae173c1f083e72bea48f46ff925284971b4412541ab93f60a8a06ac6e9007a1b8a066ca512946293202fc05f080e1d245fa81db019a2b843498d1509e2220c4068b3505520c5c06a834f24662f54bd89415071603ac2b988c281ab033457081db00be101c3a48bf509e20fe45be8d15166a0c5c441880d0d262a14b92866b01aa2fec2b991a907e503561fc8b7d03b6017c0668ae1150a5c94152866b080e1d245fa8d1510fa47949db80d5049e18142788885166a0c5c15487bf0eee26d44dc826303de33b412080eb1a3a12ac0d542638c0a1a4c13197cf0ada01c4aa6838d2d0d017e59a8407019a2b840ed80050c4e0aa418b88c11312165c5fd828718660e2c0c3805e880f076c1fc8b7d019a2b846028693150a093c1498b3510620aa40f78407062e0902203c0cd15c2076c1fc8b7d180a2a1459a84071802) (q (ReplayFast.packedGroup 6 0x7b603b835906be0d2203bc365069e01dc15281c506be07b40318271069a095407083bb06ed0ef619d88fe8777185c93f8893111e225c3df8823238e1d740a24377822210dc08b966d279e268c08e8521073203c408d434d84aa009c30b85ff0c7a1c8c42f421b83ce044408b811b01ee086cbd542a588be0a4c22f807706ca0d3c15285292c625a5402f82cd869a0ddc10781f7049e17fc37b83e10cd21f8c43083bc854b117c2948077069e0a94166832f8c2e093c2ff83ba859b0d7c1a342a58c2e093c2ff850909ea053c27183dd1d6501de03b81ed86be07b2133c4f1151d07b6149802680ef117c1b28461069e208412787e307de018c002826704d609c41af807710820b3443e8661054a479424a832f03de0dcc1b784511d6a061c83c889d1cf501de349972509e213bc24a829f167e017c0f781ed00ed118630b834f02b6117e1af802688bb17f418088610eb24d2a22cc6af19791156349934b272a505217ec3e705f90fe61a883f888a322243ae887d23ca0cac1b7829f1645110e120828e86ff1ab4256825d252d00be1bf9549005d013631a804c8053155401443f387e600a2210cbcd005100b60168028802b18d400a427384e600a2113c227005108b6116802882ab0554014441f8b5200a20e8c1d10051045608a8028843f18d410f404b809600a2051c0a300510fbe31a83ee882f25a40144001800200a2208d791005110166cf8028880327dc01443d9998200a21e9d57d00510f1e2f48028876f105c01443a7aeda00a21c3c5df00510df6202802886c70e9c014435b878e00a2182c30500510cd639380288663179401443298c6a3cb2190c6352c0d0c4e3b1802885ff18d441f42f78c6a57c2179c98900510bc631a83d8858318d42e1427984f200a215ac8ab00510ace4d280288563204c014429985fe00a202ec05d00510a56bcd8028851f21440144287a94200a2140c7430051064e0c9802884a75df40144249ad8a00a211dc8e3005108e6ada8028846b18d4ae1422f904e00a2109cc510051082e9878028840f4acc01442038ae600a20fcc2f3005107c6445802883d74ac401441e9a43a00a20f1c5830051078631a95be83b316ac01441cd8b6a00a20e2c635070d06be2d7802883371d24014418d8c9e00a20b0c6490051051e32380288287190c014413f8c4e00a209ec625005104d63058028821f170401441038b7e00a2079c6352335036e14c8028815f195c01440a58caa00a2047c6510051014632c8028809b4b6c12981470c620d6c09e95e7029a0e3ca028257009a1b74028820702050146318837d028e0d6c05788a1034e556414d840102690136028814d02b20d6c12b863104a65a64a028677009a5824143802901e6365434596932bce4b6c0a3813d0d621bfcb3e808f12220c8463080db015e228463981a7194a043cb5089291b0e04fc05296bf0312050c85c9029218a3cac6f4822f2ad1050e14a836b046a4504ab48f44814b04fc05281431d863b040c485312bb2373a0a1c29306d60dc445e8eb0814b04fc23180a5215236640c495d91bc902966c38d8d06d60624052413f9d1604fc80684631fed04fe7af8463119a4002028c631029a50141be85f9050e00a412495e703d204f40288347004e0a4c12c82a707c20c04a8484cc80a30a1c014969304925a640f4813d104a221443e8823250204fc9e98ad700a22b0a09fc029027a18c40ac828706b603cc6ca814d280a19dc12b882510fa4a040a19699009a579c358813f04b5050e9e980d0827f0a7c33b8c552cf6258a09ec1e906b604f42788cc52bce13bc595413d998a04f4af382a6827b13acaf3834682071ccc0818cc5005203cc6ca919b02b24ec4a039405011e0434b3e8f2d2d79040e31886ba81e70534ac140798d2a01e203dc67f00f503c627581e0819317cc11940af86b60bc204cc6b507a502563788891111e21bc3ac85c70e0901c60eb80ec806f053c19a4029813200a404a84f10d26032401b8071015e3012038c029012a14a401b80f1089a0e1c04c86930f46332c0028be90b920f741f084ad26ee52dc5e48b51039604ec1af80a9197e01c40df945523d235aa078c44d012a00dc04c802909e21a4c3d1870710fa4a048f682f7179100de07883630d7a0b040648095005234544418817006e2eb4ac8969317a212b44fd8bfd21de13841cc80f9089611e201bc2c10052025468a887d250213c422691ed12de220c406856b110e1d6c07880990d265a4c01b8ba1199604fc09e93772f6200648eb83e5039e0f0c37784432d6a0a3c402849503e21d4a078c2c1019200a404a84f11a2a21f4940818d16610326b6480f30132032404a80f116a214a41c3835f19c903ce04a80990a520e1c20740f1812a14a4228851907da1042064c029012a13c407940af815e1c1a04cc14301e200a404a84f10d2602645bc82c10e0e2d7cbba887c813303c404c813b005202542788693280e0324383887d25020b04014809509e20632078c099027600a404a84f10d261c1c43e928102060584a0391af25022d440ac8359280e025429492a1182203c491b88fb06ba08e48cd8547021a347a078c029012a13c4078818d889a47b458b4161812a00a4278869316f22e6422691ed0cb624e41c641038052025427886930a52040a04cc099028700a404a84f10a52) (ReplayFast.packedGroup 6 0x5874a038031002e001400a923b053e05341ac825703ae59fc0ac94072c3a0334586971f089e1ab404a838f041a1a4434a8ac6802f001403d81c5002e05341a28039a80e00c600e8026802f00140e2803f0bfa00c42768709110e1d6c43e9281002e001415e807500722dc49e991b500320bf422a4039800a07145b180a900f6001c29080390b7101d62fe84ed0e122214411838d08da018c2cb89c7149a1b040134063a88e5e9a018c017000a01ec0e28013006258743508b870192294c30b82210d2652b45b38597000e4f92018c005038a0074018804f829a501c0134031800a013a00bc031002d013e0e2803e807305f40c08d62806300e400281c50bfa0af402784ed0f461c24441880d102e00c434980270d82020c54e845914f100c62fe8005038a00e402784ed0e12221441187bf0f4602a4149824f00c6098457780f303de01d4349803106ba2d34932949d0b2e50ec12d4031811213b459484ad285a00c44d18e7d016a39da03ac005038a01dc03a404f80ee013c59f807581063392027c5fd0d265eb4456835124da009c537927d151100e60028039177622b45304039800a005c03b82bd0bfa13b43d1870911061a4c4068817163600e43338cbd1a6e2e9201cc0050f4617f4276870910fa479400b8a6b16360714009947d00720c5c05b841c80730c341b480b726ee2e9200bc005038a103a002c0130de20134132804f000a005c01c89db158a2d6434a944d05422214441887d0f7e1f1c8f29693173e113cb158b11176a56145d983f714c100e613289db174d005e002804f0026211c30c804d007e03443a0829315ae2dcc34a8109056e52b40f7967917d90016027804d037a005c149828d013610dc00286b1009e099402685fd0de203445148a4d06ca5a4cb47869528960a8452e8883089e58ac0138a65043a5f8c27040178d625a3c04d86d9000a0994291872f087e10dc21e85fd09e21c2444388890eb61d7409081250a6a0dd401c81a7036606e47dc80171e120c840698c5f06123ea201cc123007206740d180751eea39141448f2480eb068c09380c5095a2c3201cc1231f723f7471780f3007250b46ef8173030a031c11a840300ea035c50f8e051b2210aa092c1cb0a622522090c437061a0dd42989093048a0bfc17b86788137026c0278005051a2c1439786b10df617f40ad845d1d0607840e58df31d0650b436982e91cae06cc0c5409b86ca42442fe829301a2338c1b59104809f01dc6628265009a004cb4980e3009e026c09080d10d260a4c22e8b57173a125422a8b0f03de03ac67641218bfa038c37d86b1189e17f43848883102e20343508121052617f438488870eb60504444875d10fa4a04441880d110a208c3df8693089a52dc8da85d70b9e0f945778261248e494caa685970ee21ba43f4830d2c5e0dd4298846682430af452e8693004e11640428a64813717f466280e3009e1c2443e9281110a5cb4349809b236a52d41318a60813717f40278709110a208c5d380d10c32494cb448b2a809f17f427883cd05260b9c2778885174e208c59596892bd5004eb6482b92c62071403d834500ee13e4009809b00c60a4c027817d23d6099c34984f105ba0d44529409b829e09dc03b963101360b5c0bc81250f62048412386ea824b5be4b18814f013e06fc67281248137087c0ea809a84ef19fc34582d509c9013e31b8293082612141c584e6802713e40a79631038a0ae403d80772f7a56cc3458013034e07540bc817d28a2087c027401380ee09dc00981e118ce018a15cd63107e200fcb6481c4854b01dca05429d8d420ae20fec1e7052651548f487b100c5070e1cc839b21de08520b1c16307f902ce059874e832f104c20582fb1ab617840fe4177a7b20c5c350890507e65fb2000c55f0dd60b940e689ff000101ee0e28004803f008c00f83b300f658820adc4f110fd044e2568336821b59f418340a38146040c1ad40c3862a0a42050c4050801016e02d81c30302442a02dc05b014202c488540a18386075c050805b9f1607240e180c300b6074c0eb8f4722a24514086914d22e21fcc0bb8475227a104ca2891a3272646cc21994d305e2092202dc1c303ae454402d810d832e3ba469783d508ca44da02dc1c922a2016c8a640a183860724b49833d038a1284061813503a602a46cb80a102ee104a076c0b10009038603b803e8057125c1d4829c803b00fcaf3829300c603cc9b8803f06b2056419f814d24ea19dc079801d022600ac0868329037d037e4ed81d72c62038401f80770d2603b4bf8887d2502056c52d8b7d05264c640318b6301e6037a0add7f110fa46bcb8f8afc81db1a4c27f97f110fa4a0407680ef09de40541a8836921fa4c6496f82ca81db4554277805f0c2e056c01340e1ac6200fc03b81d726ba130c4ed8529069203ec07081e700be0a4c16680dfabd2144406f970481c3009c07d8293065e0d1a066c50d01d901de0f6807706ca0d3c3508359019a071415280e114b60014349844123dd0a961ac836506be07b403b834f16161a4c30b85fd27361ab457e40cd86ca07b406683ef069e038634982dc819b01dc1b281ed00e2075c06685112e9d03361ac85292c6217f41a780cd0526018c13880e1054a18641a68c5316f90d361cf927f0f86201c1df42a596aa33545b140cd819a296a038c50d00e1)))) (q (q (ReplayFast.packedGroup 6 0x140e68203125209ac1d080d9029206fa016c3e9250a0014a2a91e900820fa419a813500720a149a1842505f610e401681ad08623afc0df85ef18ee32546788e231a7101061f48d6b04f206e41d3403b800a0a0201cc6df000a1b840f1841f00a200ec1408e890072568c1ff4039800a1b841e38039044d00ee00286e1078e00b401cc005026e0f5414084c4806b14a42938c9b2216008627580ee803b00141b281f8802b04d408081cd070d004e0028028800f5e4c5fb4005800a001c026801d038a075c066811b07de004c07e8c8702a607b41a886172c6204749258891102e1ab42269695022e009c1549449114e082463580f68027013c003c04d003a0fbc00380130042579c00a40218bfe0a4c30b83510e4623fc12787e110be3acc1b78373247a01cc08f80bd2ac90056009804d003a07140eb80cd07de185c002803505da224c448844b0d5a208c40b92530b2e00540f68d112d010056026801d07de185c00281c52c62075c06680351126208c929859705da0b143df877700260a4c00a8007037a0bac13183ab117e0234b4a94470b3604ec34f943b27020d041da839b032208d48474013809a00740e281d7019a00541f78007000a00e44498891111e225c3df8823102e471c3ae834308961ab401d814500820084009404191261efc3bb8293029a0a9440383bf069e095c0d2815907420eac106808c8073185c9258342806b492c176401d803a001c0268005006a32341414035800a00740038c8d022200d4191835106ae00fc02085970d42191201ac039046500762558007000a007401a832306a200fc0708d6900da0a9c0da80de80db0d44002808500da0106003800505de0c3c0888041052101b61a8861700da0f2491f88931122223c44b87bf256a208c40b91c70eba01d49898145023627ecb4a811680eb225c3ae888f238e224c41187bf0702051407b40358c2e00140038039007e08cc1a4963100da0b14176924b196222441cc9695102e43bc0d58340803b001402681e7006a085c152801c806b01340038005050658c402f844d03ce0a4c191803f01c25a5410781f7059a03ec036822303860aa418b8d6f1986087410a4007809a001429481c5006a01ec03a800703f901d6002804d0a52071403a8323006a00fc9ed8254806b01d4002807701120d44bd588970eba223c8e3925b1126208c3df8095052617fc0a280350759025608b96a70239022603a83510646013429481c5000a03840548e63077a0ddc8a44077acda01d41a88323009a14a40e2800500ee022407084f922a90226680811680ef01d41a886170646013429481c5000a10dc93d8893104648f403b84e92df25ef401f821b0cfa115c1d0809d0c5a086408c40779a5a5c0c08d4075809a001403b821701fa022442f91af2e3e0bb403a8348811317fc1498301068259b41f4863301520b14942842d0a420e6407882ec80ef013429481c500730534152803880e3113427584d0809b001402682652d9201c41a082c513b608cc082969305d901c600289db00e204441278265009a5b244ed822b06220f8430c83c52d260224aef85510aa60e0c14885ad00ed0226127859700ee030ca2382a680ef17fc115823d28764e4c0f7939915de0a44b2787b880e3001413286b100ee01c434f860f01125a4c07180950b2e50ec374953704b211c4b4081fe812b001402696c904ca01dc038808903ba5a4c0898337022e093c2ff84eb089a0f1412c95850452154c30a86af24a62204aef886310c20dec1f38817245a496c3dd847b0b0a132c12f80d301d1022621b96c92d26022408e82bf05ea12b44318347102e56144fd82ba8113141408285ff023501de00296c904ca0a4c08b811d2d26041408d40719e1e0014b6480710602141401a8861023a039cb4987bb049e0d1c15f9325095a01dc0ab4071800a0134b64826503ba045c07284eb2d260d94071811304b211c40388077064a06f410281f5207901deb4980e30d625a3c1b286fb055202141b083172d0244e40d18fcf0582035a038c11701ca5744883909d22960c94ae081de806b14141b3836d02da047200bc5cf0bae0a841a881fb0655004e16d82d3077e03f2002c017000a17f4a518693000a01c41528017002600d403b4005802e001400985fd18a6017a038c00500e2004c02f80170bfa0fbc627801d006101de57f88ad004d01c600b86932fe221f48d79345002601dc39c8b1d000a009c00e8071038901de39c8035abce5fc443e91af268a00d45b2807581562aea01ad7f110fa46bc1a8927a80630c0c54740178d26004c002801700be5fc443e91af00ea00d41a880310d82579c55d4031800a01dc0e28013002e017c432961d006100d6bf8887d235e17f4920926d0d5a12dc01a835d163901d60098005002e017c30b85fd00e901de0098005002e017c30b85fd2d2a01d634997f1110a208c58795e706be2d5c1a887d324da09349558baa806b17f49368b2e802f00d403a80170a520c0c43e9281110a098c8da40758bfa145a01ac075002e00d409d814900ee5a540444077888a14a42fe851709de1e9c442832d04c6293201ac075002e075c01a963306be5934bd68a5d115a2d5201ac075002e075c01a80772bd2022201ac075002e075c002803f037a00540c780890a22486c01a4089804e22b457d4075829a) (q (ReplayFast.packedGroup 6 0x142010c3e900ee268a00ec113019100461cc805c8007000c0d481a102f605a40c0817f1bee3e0c76e911f1e7e553c7ab876c800700449078003000a074c0ea802480070044010803d02d206040bf8003033e0072001c1d7006a001435a81d3039209b41ad81f1097a026400184a2807b075c01a8005026a05ec0b4818102fe00c40ea81d327e6042c0e4803d04d2051c1d285f704da02041f58392807b0a6401e806b06320b8a01ec299083202842504021802205ec0c0817f03ae07540e98021033e00f40028299008609e412983d91ab61acc15a404380620e940028135006a09a40a385f704da0fec0f8835b01b6080c8cf83db0dbe3bdc76e8f3f18ba504a01ec005004b0a6409a813f01490086008818102fe00766fb833b1cb900460bf800503ae07540e981a70022034409e83e904a610b417d8d5b2686468c1e783b7050e09140174011800a00440e981d5053201cc24093d10346069c0b4817f003a1084001c0031aa5007634586b508520c2a008c079000a074c0ea8299034e004425e835b0841004629086b5000a074c0ea8299026a068c0d3801302f605a40c0817f09d226046cb80a10406089c043842f07ba0e14008801d004203bc01f8693236e108a010c2750da60be200ec005040600149548d791caa37c405f9103221a02b481c400383aa0fd418e86dd0012072c0028029027e0c3409a85bb07420294137828d000613a40c0816902f60e74aa3820103ca0a2ca86819f0086016a001c00503ae1b7409f81d507ea16ec345831d007a00c4014800302fa0594618954704020794145950d033e016c0109128800700140eb81330dba04fc09a80a5051a07541fa800904de16ec01e803100520c340cb82490006067c0cc81a700b61284010801c8007075c002805d0d160ee40e58029027e000c002802500a6010e01f821100861c22029ce6122863e2447b80b2804b00c41e88021262a13ac02f4003829605244af802500ca000c0f2828a807f0ebc07d80c0803b14a401e80d10ede014c1d286d30d921b744888d53057a502c01f82c7003900fe7ad826f08b60374a098efc806b00c403c803f0b71007600e8034804300740104117803a0a7202fc01d00bd044e00e827e81df00740774111803a09ea083c01d02a9012600e8048812f007404b4105803a0f8a080c01d093d03ee00e80fa81e7007409740ed803a347a074c01d0761039600e89f281c700741a940e1803a2dc206fc01d1749036600e8ad481af007458d40d3803a2d8a068c01d0a4d033600e8b288193007457040c7803a2ec2062c01d04a9030e00e82228183007410b40bd803a085205bc01d03ed02d600e81e6815f00740ed40a9803a065204fc01d159d027600e8a78811f00745c7408d803a2f82028c01d177d012e00e8c20807f03b403c8051000a47a4a2a813f011a104400281350072004c0f182710bde0f1c14c812b026207040ba804b007d023603c80ed2b6600e48ab801d20320da420e408b826a04fc1ad80ae80f70aa4b8e85b280f300140e981d5053204d409f808e80a300c402881d30d0d0146002830500a2001403c822d06b501e6002803106aa074c18286eb00a2001409a80532b4608ba039cc0b00122042023c029007d00c6039803109120a9c0188073000a00a42448b01006201cc24480470116009a023c01d0062352c0394031803a01cc002807900f60d7c105809d28920824046809f008e3054018966d2856529c5dd409f80f2001403d820b013a0234bd6809f15122fbc1c8966d1769027e03c800500f6082c039809d011a5eb41a8835f2892082442d8c6b14f659b4530408d803a2f745eb885b14dd01ee58f8079000a01ecbd6809b165501e6153801d0462001401481c7050601cc1af820b28920a4410497ff18d6165c1158075809a5a02039c01d000a00a40468075050608cc0e3829704621ab4640888f054e082c0394075803a0234002802900f22e1c04d807480f301e4046807b163e321c553407b800a01ea03cc08d000a082c04e807900f7026c023407986a25f9c03d86ab10b649ac03c8a2e813b00740028029170e2d9cbd68b730137053c0c9408d803a0014014809b0416020c24d809d013e02345c380c916b215745b9409f803a2bac56b87391589023600e80050052026c105808309360274349810b06be0a8404f8543011a2eec5fa80c105621a7c46c8237027608e4685409f85420d44adb89e90d56223c93d8bb4813b00741418233038e0a5c148822b06220a8434d85530d565ba4baa409b854e026c00280292e062cac203887d235e4794be28b008137007459f408d803a303c04b970300bd022e002885b07222c441038b3881130d7c0028029007e06f40428905021e06341648182810b0d7c36e831b00ae0d6c04f842080f72f5c4f18ae480eb2d9c5b9823301920882023c01d008e00a45c34047803a0a0c0188bf509de21045ee8b3f07621a4c44186b700ea082c43e92812f2e2eec682835f28e6041c02380a9026a00b44d1817700ef468cbed4075803a113c57580970542303cb15869f082e3052039d26b052101b60ec82b327260f4a02ac1cf078607cc377404f811607fa015c05d005607c2026c03b00590106100920904a25d72016d1e928aa001409e8335008200b410182b1039a16ec17980550d8e483c142842528ca) (ReplayFast.packedGroup 6 0x1400180311a2a220c406869309e2006410182b1071607bcbd880d9013a04240704019800a025c00180311a2a220c406856b0046221c3ad869309e20234047811302220394bd8937723ae006402a8108804b0014001802300623454441880d0d2613c406f94152f6203ac1c5820306be230c012400d800a00bc015805f00020044001803109e21a4c68a8883101a001c226803300461f1c35b810b2bce00d410182b1071607bcaa284670956043418682c301a61484006403581060092017c0010022000c01884f10d263454441880d0056001c02f844d0066008c01740338d420c5cb408d070956598c9f1402f8106027a015c00100225bec0a7824a802300140158003006213c43498d151106203440b80cd095a112ca0a97b10716080c12d802f057a504c002847b08f20044080402f800a025c04d805e8057000c00080312e06017c278802b0a42003425586df01620014290800300621a4c68a844d11062034233846b071603ac0d8820304b6001404b83c1014e07aa015c0032e06017c06b80238ae200c2010c00305760f7c038401d8062000c03883e104b1005e00184eb00e2184c00b83248037000c1a08033058900260028029007d00060008005008d00060008061007100060048015006a00b4000831f0071000600293db027a1bac05180f50272000413e81bb26c5000600281e307d20002004c00500361a8400a81d503a6007401a86b506fa0024372401d800a0a5400dc00503aa074c14c4015800a026a005c00306a20d02003c0050016001c0018597033600c402f84ed002a5e4c0f783d707165eec44287770d22180400286dd021e07340c6814302c2008c15682af008a0a3cbed802108190056002800b033600c4003805f000613b436e81af0206043c0e6818d0096000c108870910fa0dc4164825b064e023c12796d500a20aa4020835f04820a6a005c005000e017c3678103039a1b6c04b808904b5001e002801b033600c436e81af021e073436d8597002a001c08e801d058a31041a2800a803b00140d782bb0c36073407386030b2e123c3918347107a0aa42b381ef0045001e68a887d235e47940038345003a1774be282a2800f345427882df000e0074005c43528ce05bc0b14007801617740f78006803b03bc5978d4f04b5005600281cd003a5fb400a81af033600c400f801b0dba06340a180e900460a7c1548027079600ac1a8824f06560d2c12d87d70d561134a014023800a008a015c0050546033c3558603089a1a5c27585ed00b24e841a0829f107a0fa4221401d800a006c36e82ad003a008e4698241060900760028015035e066c018801f00360734904801d069e512401f401d800a079400d82ad00461b74081810f039a058400e88d50be20e5c21797db081200860c282de803b00140cd80310d0609cc1ee8070802b001400d86dd0206043c0e6818d055631041a282e128ce05bc0b58014803700140cd80310d9e06bc08181cd0db6165c00d801f0796007401080132542224c3bb88910d5600ac067838906e100ae9f380fd0542316a010c0890349007600f801d0259007e0028029071900760028029071a0a8c07b82430171006e00d8211003a007c56d8bf71ae229fa00ec0050052007200fc6ab0c364e6c6a78ad8803b0224432401b800a055c073811d048600a4162400d800a00341b1801b039a0a64aab809304a5006e0028279074600341ad8330801b00340188521000a04d435a813d04f207ac1d2801b084e01fc128843a801b019c03482c9000a04d409e800d09f25a0c05d817101e5003600283e9026a00340338069006204f465f802105f6111c18981ad012206140b98d3d084a00bc09c965d01fe00740dd802b031a5caa00ec0050042019c17d8313026a01a42238185035a3bdc04883e9027a0cc433882d9022a007400f8151024a3cda017c0050252084c0764021800a01a410181cd234600bc18f8854801b001401d80690062078c01e81af000a04d40f483e9001a219c4d18021088e21cc0bf9336807b001414a403b800a04f417940038006031201cc005027e04d4117808a806b034401a4003800a000c35b828100625c0cbde966d2b66030c33a84490d1602dc256803b00ba02f46a3815d0b2e082406a8039266500ee002966d2f7a0fb427c81351145000e002803b0092080c1ca8003063602140454003800a000c061803b050200c405780a902160124101838b05621a6c361804f07e608fc25583350ab202da01dc0030912030a001c003007600c2001c0af0006001427584ad08e61a3c34d86970152038c18b86b707e6013405b806d06f202f2001c005015e13ac256852908e6000c01c91e928aa1adc08b804d016e0f841bc8339017a03ac02e806d1ad601ec0244003800a02bc27584ad0a5211cc09a80031b42462c068813d253608ec05a838b2f62203c3bb8005007a0c5c0e88048807b001408b83f3120a01bc0714003800a14a4001803d030e062402183172cba1adc083968107e6041414c88c300f606dc0654043800a00f409a84ad08e602bc024804304060ac40e685bb0716015c2ac80b7027a0cc444697a32c31010e00283f2807b02bc256852908e600f402480051aae4494068813d03a208ea01ec4eb095a0c5c002813527c603ac0c2833902ee5a041f983dd00465dda012c0c7012e))) (q (ReplayFast.packedGroup 4 0x5c0c00f800300620d443d1802100462b0c5c9927a8047001400180310f4600441038adb0d56186c5ca402180060fe400fc005000600040188015000e003400f888f25420a8c1058afe803f215c0184019a936004200ad7030021004e00380030062003600284ed00520032008c005000600c400880130032005401f835104160bb41e482a309d65f3412e815f0c3657841a0839907ba32fa00ac019002a000c018801100260ccc40d801f00360bb41f491e7197d007e00280310032000c199881b0022007c02e820b0732114c0af8342803f006400a8003006200440118021044a105400f80248047000c01880110032008c1a1807d004b004400c800300620d0c03880f107ba0e6465f8258804700040018015006200441e48725111e00642268007004613ac30988b9066e01d40b340238006005400c801f806213ac168837f083604ec07c81cb06be03b200cc005002a000c01880110026000400382bf058a1ab464383510e4a055c448881702be0e641a3805d2d020aec026839b03b900460028013000200540038003006213c400693df10fa46bc00893fb24d62f3c1058b1c8023001400a800301de0d441058aba801b08843d1801f0eae018a001c005013600340008011000e017c00980192d02000a00cc011001a017c01680248007) (q (ReplayFast.packedGroup 3 0x1c0088009006e003c00580030062000468a887d235e49ec58740018002004400480370026002a003c0010022002401b8007001e002c0018031001a03ba005c0190012004435a84a70016003e00884890011002e018803f0006096493d888f24b65a9c1a34009800600241a8800f003e002c00480170061003e0018015003e002c004803102ae0774bf7927b111e471cacd80948017002c04180108017006400a801f068e007c00e4009800a00c400f8015058a000c007801f002a0b140088003006200240558083054651fc005400f85d60b6c16980110666498400d820705461aac038869b0cca003c02c401f8022) (ReplayFast.packedGroup 1 0xa0a0400280290022002400380370062002c2788003059e0014008800b0002081c007800315fe2cbc42d80268003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35469 : (runProg 6 (evenMask 217) (s35469,get4 s35469 0) p35469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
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
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h42 h47 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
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
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35469 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R Z7474 u104 104),(R u1 Z4 1)⟩,⟨(R Z913 u86 86),Z4702,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1967 102),Z5831,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u53 Z2758 53),Z6854,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,Z7638,(R u65 Z214 65)⟩,⟨(R u87 Z1176 87),(R Z5168 u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2216,(R Z6160 u47 47),Z2216,Z2216⟩,⟨(R u121 Z2939 121),Z7037,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z523,Z4306,(R (R Z7731 u47 47) u64 64),Z523⟩,⟨Z1388,(R Z5424 u27 27),Z1388,Z1388⟩,⟨(R u78 Z2390 78),(R Z6398 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3158,(R Z7169 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z694 78),Z4590,(R (R Z7837 u47 47) u104 104),(R u78 Z694 78)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6638,Z2623,Z2623⟩,⟨Z3390,(R Z7357 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R Z7500 u64 64),(R u65 Z32 65)⟩,⟨Z970,Z4731,Z970,Z970⟩,⟨Z2014,Z5856,Z2014,Z2014⟩,⟨(R u117 Z2833 117),(R Z6907 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4126 u86 86),Z7658,(R u79 Z316 79)⟩,⟨(R u57 Z1242 57),(R Z5189 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,(R Z6222 u47 47),Z2237,Z2237⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7075,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4354 u27 27),(R (R (R Z7758 u30 30) u64 64) u104 104),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),(R Z5475 u27 27),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u79 Z2445 79),(R Z6454 u30 30),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7224 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4626,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1794,Z5721,Z1794,Z1794⟩,⟨Z2678,Z6676,Z2678,Z2678⟩,⟨Z3470,(R Z7394 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R Z7529 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5095 u27 27) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2052 u38 38),(R Z6006 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2885 u64 64),Z6964,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4167 u86 86),(R (R Z7677 u64 64) u104 104),(R u68 Z361 68)⟩,⟨Z1302,Z5339,Z1302,Z1302⟩,⟨(R u124 Z2285 124),Z6294,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3040 121),(R Z7112 u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4398,(R Z7782 u104 104),(R (R Z620 u14 14) u15 15)⟩,⟨Z1498,(R Z5494 u27 27),Z1498,Z1498⟩,⟨Z2490,(R Z6510 u104 104),Z2490,Z2490⟩,⟨(R u124 Z3296 124),(R (R Z7256 u30 30) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 Z753 79),Z4653,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1828 4),Z5743,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2710 124),Z6716,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3533,Z7429,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3827,Z7576,(R u68 Z168 68)⟩,⟨(R Z1100 u30 30),(R Z5141 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u42 Z2149 42),Z6084,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2918 57),Z7005,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4254 u27 27),Z7701,(R u65 Z427 65)⟩,⟨Z1336,Z5396,Z1336,Z1336⟩,⟨Z2344,Z6342,Z2344,Z2344⟩,⟨(R u124 Z3098 124),(R (R Z7136 u30 30) u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z641 79),Z4524,(R Z7804 u104 104),(R u79 Z641 79)⟩,⟨(R u87 Z1597 87),Z5540,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2560,(R (R Z6568 u30 30) u64 64),Z2560,Z2560⟩,⟨Z3351,(R Z7292 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z833,Z4676,Z833,Z833⟩,⟨(R u53 Z1885 53),Z5806,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),(R Z6787 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3614,(R Z7451 u30 30),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R (R Z7478 u64 64) u104 104),(R u1 Z14 1)⟩,⟨Z917,Z4706,Z917,Z917⟩,⟨(R (R u102 Z1971 102) u104 104),Z5838,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u117 Z2781 117),(R (R Z6873 u64 64) u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z228,Z3879,(R Z7642 u64 64),Z228⟩,⟨(R u87 Z1180 87),(R Z5173 u86 86),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2221,Z6174,Z2221,Z2221⟩,⟨(R u121 Z2943 121),(R Z7047 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4326 u27 27),(R Z7737 u30 30),(R u79 Z532 79)⟩,⟨Z1392,(R Z5429 u27 27),Z1392,Z1392⟩,⟨(R u79 Z2431 79),(R Z6410 u30 30),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7192 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4600,(R (R Z7842 u64 64) u104 104),(R u78 Z698 78)⟩,⟨Z1706,Z5572,Z1706,Z1706⟩,⟨Z2649,(R Z6650 u64 64),Z2649,Z2649⟩,⟨Z3417,Z7366,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,Z7507,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z5077 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2024 u104 104),Z5864,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2843 117),Z6928,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4136 u86 86),Z7663,(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 Z1265 121),(R Z5321 u27 27),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨Z2999,Z7080,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),(R Z4362 u27 27),(R (R Z7763 u30 30) u47 47),(R u68 Z580 68)⟩,⟨Z1464,(R Z5480 u27 27),Z1464,Z1464⟩,⟨Z2454,(R Z6469 u104 104),Z2454,Z2454⟩,⟨(R Z3237 u47 47),(R Z7232 u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z741 79),Z4634,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1803,Z5726,Z1803,Z1803⟩,⟨(R Z2692 u60 60),Z6684,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3477,(R Z7401 u30 30),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,Z7535,(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R (R Z5100 u27 27) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨Z2896,Z6978,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z377 68),(R Z4171 u86 86),(R Z7682 u47 47),(R u68 Z377 68)⟩,⟨(R Z1314 u30 30),Z5368,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2316 u47 47),Z6306,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u124 Z3085 124),Z7119,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4406,(R (R Z7786 u64 64) u104 104),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u78 Z1536 78),(R Z5499 u27 27),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2502 u104 104),(R Z6530 u64 64),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u124 Z3307 124),(R Z7264 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z757 79),Z4660,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1836 4),Z5749,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),(R Z6730 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3568,(R Z7433 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3832,(R (R Z7591 u30 30) u104 104),(R u68 Z172 68)⟩,⟨(R u87 Z1158 87),(R Z5146 u86 86),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u42 Z2158 42),(R Z6098 u64 64),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 Z2927 57),Z7018,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,Z4280,Z7708,Z436⟩,⟨Z1340,Z5401,Z1340,Z1340⟩,⟨Z2348,Z6350,Z2348,Z2348⟩,⟨(R u124 Z3102 124),(R Z7142 u47 47),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4532,Z7813,(R u78 Z682 78)⟩,⟨(R u32 Z1612 32),Z5553,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2583,(R Z6600 u64 64),Z2583,Z2583⟩,⟨Z3357,(R Z7301 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),Z4686,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5813,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2744 117),Z6824,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3620,Z7457,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z7483 u47 47),(R u65 Z22 65)⟩,⟨(R u87 Z944 87),Z4714,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u102 Z1975 102),Z5843,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6883 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3883,(R (R Z7646 u30 30) u104 104),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u32 Z1196 32),(R Z5178 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2226,Z6186,Z2226,Z2226⟩,⟨(R u57 Z2951 57),Z7053,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4337 u27 27),(R Z7743 u30 30),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),(R Z5457 u27 27),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u79 Z2436 79),(R Z6428 u104 104),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3200,Z7198,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z702 78),Z4614,(R (R Z7847 u47 47) u64 64),(R u78 Z702 78)⟩,⟨(R Z1735 u38 38),Z5577,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2662,(R Z6658 u104 104),Z2662,Z2662⟩,⟨Z3427,Z7379,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R Z7512 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z5082 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2028 u104 104),Z5954,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6940 u104 104),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4156 u86 86),Z7669,(R u4 Z340 4)⟩,⟨(R u121 Z1274 121),Z5329,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,Z6266,Z2247,Z2247⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7086,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4367 u27 27),(R Z7770 u104 104),(R u68 Z587 68)⟩,⟨(R Z1472 u30 30),(R Z5484 u27 27),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2472,Z6486,Z2472,Z2472⟩,⟨Z3258,(R Z7242 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u79 Z745 79),Z4643,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z5731,Z1814,Z1814⟩,⟨(R u124 Z2700 124),Z6694,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3491,Z7412,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3794,(R Z7551 u64 64),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5107 u86 86),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u121 Z2121 121),Z6044,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2906 u104 104),Z6988,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4176 u86 86),(R Z7687 u64 64),(R u1 Z392 1)⟩,⟨Z1320,Z5386,Z1320,Z1320⟩,⟨(R Z2321 u47 47),Z6320,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3090 124),(R Z7125 u47 47),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4415,(R Z7791 u47 47),(R u78 Z631 78)⟩,⟨(R u32 Z1557 32),(R Z5505 u27 27),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6542 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,Z7276,Z3319,Z3319⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4668,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1853 68),Z5792,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R Z6738 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3586,Z7440,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3839,(R Z7604 u64 64),(R u1 Z180 1)⟩,⟨(R u87 Z1163 87),(R Z5159 u86 86),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u42 Z2162 42),Z6114,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2931 121),(R (R Z7024 u47 47) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4291,(R Z7719 u104 104),(R Z461 u14 14)⟩,⟨Z1373,Z5410,Z1373,Z1373⟩,⟨(R u42 Z2360 42),(R Z6364 u30 30),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7148,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4540,(R Z7824 u47 47),(R u78 Z686 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5558,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2606,Z6610,Z2606,Z2606⟩,⟨Z3375,(R Z7306 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z865,Z4690,Z865,Z865⟩,⟨(R u117 Z1909 117),Z5819,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),(R Z6839 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3641,Z7461,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R (R Z7487 u47 47) u64 64),(R u65 Z27 65)⟩,⟨(R u87 Z956 87),Z4719,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1990,Z5849,Z1990,Z1990⟩,⟨(R u53 Z2809 53),(R Z6895 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3910,Z7653,(R Z303 u15 15)⟩,⟨(R u87 Z1215 87),(R Z5183 u86 86),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2233,(R Z6210 u104 104),Z2233,Z2233⟩,⟨(R u57 Z2955 57),Z7070,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4346 u27 27),(R (R Z7753 u30 30) u64 64),(R u4 Z557 4)⟩,⟨(R u124 Z1429 124),(R Z5462 u27 27),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u79 Z2440 79),Z6442,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3208,(R Z7212 u47 47),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z733 79),Z4619,(R (R Z7852 u47 47) u64 64),(R u79 Z733 79)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨Z2667,(R Z6668 u104 104),Z2667,Z2667⟩,⟨Z3443,(R (R Z7387 u64 64) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R Z7522 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5088 u27 27) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2039,Z5982,Z2039,Z2039⟩,⟨(R Z2880 u64 64),(R Z6949 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4161 u86 86),(R Z7673 u104 104),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),Z5334,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2273,(R Z6284 u47 47),Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R Z7097 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z595,Z4389,(R Z7775 u64 64),Z595⟩,⟨Z1478,(R Z5489 u27 27),Z1478,Z1478⟩,⟨Z2481,(R Z6496 u30 30),Z2481,Z2481⟩,⟨Z3263,(R (R Z7251 u30 30) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z749 79),Z4647,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨Z2705,(R Z6704 u47 47),Z2705,Z2705⟩,⟨Z3527,(R Z7424 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R Z7560 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z5113 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2910 u104 104),(R Z6996 u30 30),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4185 u86 86),(R (R Z7694 u30 30) u47 47),(R u65 Z418 65)⟩,⟨Z1328,Z5391,Z1328,Z1328⟩,⟨Z2332,Z6330,Z2332,Z2332⟩,⟨(R u124 Z3094 124),(R Z7132 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 Z637 79),Z4420,(R Z7796 u64 64),(R u79 Z637 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5535,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6554 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,(R (R Z7282 u64 64) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z791 79),Z4672,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1864 68),Z5798,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),(R Z6763 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3594,(R (R Z7447 u30 30) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3866,(R Z7629 u64 64),(R u65 Z207 65)⟩,⟨(R u87 Z1169 87),(R Z5164 u86 86),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2211 u47 47),Z6142,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u121 Z2935 121),(R Z7031 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z493,Z4296,(R Z7727 u47 47),Z493⟩,⟨Z1378,Z5417,Z1378,Z1378⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z6378 u104 104),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7162 u64 64) u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4548,(R Z7833 u104 104),(R u78 Z690 78)⟩,⟨(R u1 Z1663 1),Z5562,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6626 u64 64),Z2611,Z2611⟩,⟨Z3384,Z7339,Z3384,Z3384⟩⟩,⟨⟨Z888,Z4694,Z888,Z888⟩,⟨(R u117 Z1917 117),Z5826,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,(R (R Z6847 u30 30) u64 64),Z2753,Z2753⟩,⟨Z3680,(R Z7468 u104 104),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R Z7475 u104 104),(R u1 Z8 1)⟩,⟨Z914,Z4703,Z914,Z914⟩,⟨(R u102 Z1968 102),Z5833,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2760 53),(R Z6855 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,Z7639,(R u65 Z218 65)⟩,⟨(R u87 Z1177 87),(R Z5170 u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2217,Z6162,Z2217,Z2217⟩,⟨(R u121 Z2940 121),Z7038,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z525 79),Z4310,(R Z7733 u30 30),(R u79 Z525 79)⟩,⟨Z1389,(R Z5425 u27 27),Z1389,Z1389⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6400 u64 64),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R Z3179 u64 64),(R Z7187 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4592,(R (R Z7839 u64 64) u104 104),(R u78 Z695 78)⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z6642 u47 47),Z2634,Z2634⟩,⟨Z3412,(R (R Z7359 u30 30) u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,Z7501,(R u65 Z33 65)⟩,⟨(R u4 Z973 4),Z4732,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2016,Z5858,Z2016,Z2016⟩,⟨(R u117 Z2834 117),Z6910,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u87 Z317 87),(R (R Z4130 u27 27) u86 86),(R Z7659 u64 64),(R u87 Z317 87)⟩,⟨(R u57 Z1244 57),(R Z5192 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2238,(R Z6224 u47 47),Z2238,Z2238⟩,⟨(R u121 Z2977 121),(R Z7076 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4355 u27 27),(R Z7759 u30 30),(R u4 Z566 4)⟩,⟨Z1447,(R Z5476 u27 27),Z1447,Z1447⟩,⟨(R u79 Z2446 79),Z6458,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3233 u64 64),Z7227,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4628,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1796,Z5723,Z1796,Z1796⟩,⟨Z2679,(R Z6678 u47 47),Z2679,Z2679⟩,⟨Z3471,(R Z7397 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,(R (R Z7530 u30 30) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5096 u27 27) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2053 u38 38),Z6010,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2890,(R Z6970 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z365 68),(R Z4168 u86 86),Z7678,(R u68 Z365 68)⟩,⟨(R Z1310 u30 30),Z5365,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2287 124),Z6298,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3041 121),Z7114,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4400,(R Z7783 u104 104),(R (R Z621 u14 14) u15 15)⟩,⟨Z1499,(R Z5495 u27 27),Z1499,Z1499⟩,⟨Z2492,Z6518,Z2492,Z2492⟩,⟨Z3298,Z7257,Z3298,Z3298⟩⟩,⟨⟨(R u79 Z754 79),Z4655,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1831 4),Z5745,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,(R Z6721 u30 30),Z2715,Z2715⟩,⟨Z3534,Z7430,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3828,(R Z7577 u64 64),(R u68 Z169 68)⟩,⟨(R Z1101 u30 30),(R Z5142 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u42 Z2151 42),(R Z6090 u47 47),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2920 57),(R Z7008 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4256 u27 27),Z7703,(R u65 Z428 65)⟩,⟨Z1337,Z5397,Z1337,Z1337⟩,⟨Z2345,Z6344,Z2345,Z2345⟩,⟨(R u124 Z3099 124),Z7137,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4526,(R Z7806 u104 104),(R u78 Z679 78)⟩,⟨(R u79 Z1598 79),Z5541,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2576,Z6570,Z2576,Z2576⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),Z4678,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1887 53),Z5807,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2741 117),(R Z6792 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3615,(R (R Z7452 u30 30) u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R Z7480 u47 47),(R u1 Z15 1)⟩,⟨(R (R Z938 u23 23) u27 27),Z4707,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5839,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6877 u64 64),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3880,(R Z7643 u30 30),(R Z249 u14 14)⟩,⟨(R u87 Z1181 87),(R Z5174 u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2222,Z6176,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z7049,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4328 u27 27),(R (R Z7738 u30 30) u47 47),(R u79 Z538 79)⟩,⟨Z1393,(R Z5430 u27 27),Z1393,Z1393⟩,⟨Z2432,Z6418,Z2432,Z2432⟩,⟨(R Z3183 u30 30),Z7194,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z699 78),Z4604,(R Z7843 u47 47),(R u78 Z699 78)⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨Z2659,(R Z6652 u64 64),Z2659,Z2659⟩,⟨Z3422,(R Z7367 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,Z7508,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z5079 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2025 u104 104),Z5865,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2844 117),(R Z6931 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,(R Z4145 u86 86),Z7665,Z334⟩,⟨(R u121 Z1268 121),(R Z5323 u27 27),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7081 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4364 u27 27),(R (R Z7765 u30 30) u64 64),(R u68 Z581 68)⟩,⟨(R Z1469 u30 30),(R Z5481 u27 27),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2465,(R Z6470 u104 104),Z2465,Z2465⟩,⟨Z3243,Z7233,Z3243,Z3243⟩⟩,⟨⟨(R u79 Z742 79),Z4636,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1805,Z5727,Z1805,Z1805⟩,⟨Z2693,(R Z6686 u64 64),Z2693,Z2693⟩,⟨Z3481,Z7407,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R Z7538 u64 64),(R u4 Z154 4)⟩,⟨Z1018,(R (R Z5101 u27 27) u86 86),Z1018,Z1018⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6028 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2898,(R Z6979 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R Z384 u104 104),(R Z4172 u86 86),Z7683,(R Z384 u104 104)⟩,⟨Z1315,Z5369,Z1315,Z1315⟩,⟨(R Z2318 u47 47),(R Z6310 u30 30),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u124 Z3086 124),Z7120,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4408,Z7787,(R u79 (R u78 Z627 78) 79)⟩,⟨(R u78 Z1545 78),(R Z5501 u27 27),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2504 u104 104),(R Z6532 u64 64),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R Z3314 u96 96),(R Z7269 u47 47),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z758,Z4665,Z758,Z758⟩,⟨(R u4 Z1837 4),Z5752,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z6733,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3569,(R Z7434 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3833,(R Z7592 u30 30),(R u68 Z173 68)⟩,⟨(R u87 Z1160 87),(R Z5147 u86 86),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u42 Z2159 42),(R Z6100 u64 64),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z2928 57),Z7020,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,Z4285,(R Z7709 u47 47),Z440⟩,⟨Z1368,Z5402,Z1368,Z1368⟩,⟨(R u42 Z2349 42),Z6354,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u124 Z3103 124),Z7143,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4536,(R Z7819 u104 104),(R u78 Z683 78)⟩,⟨(R u32 Z1614 32),Z5554,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2584,Z6602,Z2584,Z2584⟩,⟨Z3359,Z7302,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z854 65),Z4687,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5816,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2745 117),(R Z6828 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3627,(R Z7458 u47 47),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7484,(R u65 Z24 65)⟩,⟨(R u87 Z948 87),Z4716,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5845,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2806,Z6884,Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3884,(R Z7647 u30 30),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u32 Z1197 32),(R Z5179 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2228,Z6190,Z2228,Z2228⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7056,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4338 u27 27),(R Z7744 u30 30),(R u4 Z551 4)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5458 u27 27),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u79 Z2437 79),Z6430,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3205,(R Z7199 u47 47),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z703 78),Z4616,(R Z7849 u47 47),(R u78 Z703 78)⟩,⟨(R u102 Z1744 102),Z5579,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2663,(R (R Z6662 u47 47) u104 104),Z2663,Z2663⟩,⟨Z3428,(R Z7384 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,Z7518,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R Z5083 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2029,Z5958,Z2029,Z2029⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6942,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4157 u86 86),(R Z7670 u47 47),(R u4 Z341 4)⟩,⟨(R u121 Z1276 121),Z5331,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,(R Z6270 u104 104),Z2249,Z2249⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7087,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4368 u27 27),Z7771,(R u68 Z589 68)⟩,⟨Z1473,(R Z5486 u27 27),Z1473,Z1473⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6490 u64 64),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3259,Z7244,Z3259,Z3259⟩⟩,⟨⟨(R u79 Z746 79),Z4644,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,Z5732,Z1815,Z1815⟩,⟨(R u124 Z2701 124),(R Z6698 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3498,(R Z7417 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R Z7553 u104 104),(R u68 Z161 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5108 u86 86),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u121 Z2123 121),Z6046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2907,(R Z6991 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z398 1),(R Z4181 u86 86),(R Z7688 u30 30),(R u1 Z398 1)⟩,⟨Z1322,Z5388,Z1322,Z1322⟩,⟨Z2323,Z6322,Z2323,Z2323⟩,⟨(R u124 Z3091 124),Z7126,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4416,Z7792,(R u78 Z633 78)⟩,⟨(R u87 Z1590 87),(R Z5508 u27 27),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6546 u30 30) u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,(R Z7277 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4669,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1854 68),Z5794,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2731 53),(R Z6747 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3589,Z7442,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3841,(R Z7615 u47 47),(R u1 Z182 1)⟩,⟨(R u87 Z1164 87),(R Z5160 u86 86),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R (R Z7026 u64 64) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4292,(R (R Z7720 u47 47) u104 104),(R u78 Z472 78)⟩,⟨Z1374,Z5411,Z1374,Z1374⟩,⟨(R u102 Z2376 102),Z6366,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7159 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4545,(R Z7827 u47 47),(R u78 Z687 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5559,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2607,Z6612,Z2607,Z2607⟩,⟨Z3378,(R Z7322 u30 30),Z3378,Z3378⟩⟩,⟨⟨Z875,Z4691,Z875,Z875⟩,⟨(R u117 Z1911 117),Z5821,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2750 117),(R (R Z6842 u30 30) u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3642,(R Z7462 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R Z7488 u64 64),(R u65 Z28 65)⟩,⟨Z958,Z4720,Z958,Z958⟩,⟨(R Z1998 u47 47),Z5852,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2817 53),Z6897,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z3914 u27 27),(R Z7654 u104 104),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1218 87),(R Z5185 u86 86),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2234,Z6214,Z2234,Z2234⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7071,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4349 u27 27),(R (R Z7754 u30 30) u104 104),(R u4 Z560 4)⟩,⟨(R u124 Z1430 124),(R Z5463 u27 27),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2441,(R Z6446 u64 64),Z2441,Z2441⟩,⟨Z3209,(R Z7214 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z734 79),Z4620,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1782,Z5586,Z1782,Z1782⟩,⟨Z2670,(R (R Z6670 u64 64) u104 104),Z2670,Z2670⟩,⟨Z3445,(R Z7391 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R (R Z7525 u30 30) u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5091 u27 27) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2040,Z5986,Z2040,Z2040⟩,⟨(R Z2881 u64 64),Z6955,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4164 u86 86),(R Z7674 u104 104),(R u4 Z351 4)⟩,⟨Z1282,Z5335,Z1282,Z1282⟩,⟨(R u124 Z2274 124),Z6286,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3037 121),Z7107,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z599,Z4392,Z7778,Z599⟩,⟨Z1495,(R Z5490 u27 27),Z1495,Z1495⟩,⟨Z2483,Z6498,Z2483,Z2483⟩,⟨(R u124 Z3291 124),(R Z7252 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u79 Z750 79),Z4648,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1822 4),Z5737,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2706 124),(R (R Z6706 u47 47) u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3528,Z7426,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3808,(R Z7563 u64 64),(R u68 Z165 68)⟩,⟨Z1088,(R Z5114 u86 86),Z1088,Z1088⟩,⟨(R Z2131 u106 106),(R Z6078 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2911 u104 104),(R Z6997 u30 30),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4186 u86 86),(R Z7695 u30 30),(R u65 Z421 65)⟩,⟨Z1330,Z5392,Z1330,Z1330⟩,⟨Z2336,Z6332,Z2336,Z2336⟩,⟨(R u124 Z3095 124),(R Z7133 u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4518,(R Z7797 u104 104),(R u79 Z638 79)⟩,⟨(R u87 Z1594 87),Z5536,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6560 u30 30) u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,(R Z7287 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z793 79),Z4673,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1865 u104 104),Z5800,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2737 117),(R Z6769 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3595,(R Z7448 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3868,(R Z7633 u30 30),(R u65 Z208 65)⟩,⟨(R u87 Z1172 87),(R Z5165 u86 86),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2212 u47 47),(R Z6146 u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2936 121),(R Z7033 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4298,Z7728,(R (R Z514 u15 15) u27 27)⟩,⟨Z1381,(R Z5420 u27 27),Z1381,Z1381⟩,⟨(R u78 Z2384 78),Z6382,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7166 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4550,(R (R Z7834 u47 47) u104 104),(R u78 Z691 78)⟩,⟨(R u1 Z1672 1),Z5564,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6628 u64 64),Z2613,Z2613⟩,⟨Z3385,(R Z7342 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z899,Z4695,Z899,Z899⟩,⟨(R u102 Z1955 102),Z5827,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u53 Z2754 53),Z6848,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3683,Z7469,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R (R Z7476 u47 47) u104 104),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),Z4704,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u102 Z1969 102),Z5834,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2762 53),Z6859,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,(R Z7640 u47 47),(R u65 Z219 65)⟩,⟨(R u87 Z1178 87),(R Z5171 u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2219,(R Z6166 u64 64),Z2219,Z2219⟩,⟨(R u121 Z2941 121),Z7042,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4314 u27 27),(R (R Z7735 u30 30) u104 104),(R u79 Z526 79)⟩,⟨Z1390,(R Z5426 u27 27),Z1390,Z1390⟩,⟨Z2428,Z6402,Z2428,Z2428⟩,⟨(R (R Z3180 u30 30) u64 64),Z7190,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4596,(R (R Z7840 u47 47) u104 104),(R u78 Z696 78)⟩,⟨(R u65 Z1698 65),Z5570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z6644 u47 47),Z2635,Z2635⟩,⟨Z3413,(R (R Z7361 u30 30) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7502 u30 30),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R (R Z5073 u27 27) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2021,Z5859,Z2021,Z2021⟩,⟨(R u117 Z2835 117),(R Z6914 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R Z4132 u27 27) u86 86),(R Z7661 u104 104),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u57 Z1253 57),(R Z5313 u27 27),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2239,Z6226,Z2239,Z2239⟩,⟨(R u121 Z2979 121),Z7078,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4356 u27 27),(R (R Z7760 u30 30) u47 47),(R u68 Z574 68)⟩,⟨Z1459,(R Z5477 u27 27),Z1459,Z1459⟩,⟨(R u79 Z2447 79),Z6462,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7228 u30 30),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z739 79),Z4629,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1799,Z5724,Z1799,Z1799⟩,⟨(R Z2690 u60 60),(R Z6680 u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3472,Z7398,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,Z7531,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5097 u27 27) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2055,(R Z6020 u47 47),Z2055,Z2055⟩,⟨Z2892,(R Z6972 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z366 68),(R Z4169 u86 86),Z7680,(R u68 Z366 68)⟩,⟨(R Z1311 u30 30),Z5366,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2290 u106 106),Z6300,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3083 124),(R Z7117 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4402,(R (R Z7784 u47 47) u104 104),(R (R Z622 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),(R Z5497 u27 27),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2499,(R Z6524 u47 47),Z2499,Z2499⟩,⟨(R u124 Z3301 124),Z7260,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u79 Z755 79),Z4656,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1833 4),Z5746,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R Z6725 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3563,(R Z7431 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3829,Z7584,(R u68 Z170 68)⟩,⟨(R Z1102 u30 30),(R Z5143 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u42 Z2154 42),(R Z6092 u47 47),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2921 57),(R Z7010 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4258,(R Z7704 u64 64),(R u65 Z430 65)⟩,⟨Z1338,Z5398,Z1338,Z1338⟩,⟨Z2346,(R Z6346 u64 64),Z2346,Z2346⟩,⟨(R u124 Z3100 124),Z7140,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4528,Z7810,(R u78 Z680 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5551,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2581,(R Z6578 u104 104),Z2581,Z2581⟩,⟨Z3353,(R Z7297 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z4680,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1888 53),Z5809,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),Z6821,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3617,Z7453,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,Z7481,(R u1 Z17 1)⟩,⟨(R Z941 u27 27),Z4708,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5841,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u117 Z2784 117),(R Z6880 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3881,(R Z7644 u30 30),(R (R Z250 u14 14) u38 38)⟩,⟨Z1182,(R Z5176 u86 86),Z1182,Z1182⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨(R u121 Z2945 121),(R Z7050 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z543,(R Z4334 u27 27),(R Z7739 u30 30),Z543⟩,⟨Z1394,(R Z5455 u27 27),Z1394,Z1394⟩,⟨(R u79 Z2434 79),Z6422,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3197,Z7195,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z700 78),Z4608,Z7844,(R u78 Z700 78)⟩,⟨(R u42 Z1720 42),Z5575,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2660,(R Z6654 u104 104),Z2660,Z2660⟩,⟨Z3424,(R Z7369 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,Z7510,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z5080 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2026 u104 104),Z5868,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6934,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4146 u86 86),(R Z7666 u64 64),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R Z5325 u27 27),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2243 42),Z6246,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3011 57),Z7083,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4365 u27 27),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u68 Z583 68)⟩,⟨(R Z1470 u30 30),(R Z5482 u27 27),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2467,Z6474,Z2467,Z2467⟩,⟨Z3245,(R Z7235 u47 47),Z3245,Z3245⟩⟩,⟨⟨(R u79 Z743 79),Z4641,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z5728,Z1808,Z1808⟩,⟨(R u124 Z2694 124),(R Z6688 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3488,Z7409,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,Z7541,(R u4 Z155 4)⟩,⟨Z1023,(R Z5104 u86 86),Z1023,Z1023⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6030,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2900,(R Z6981 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z387,(R Z4174 u86 86),(R Z7684 u64 64),Z387⟩,⟨Z1317,Z5371,Z1317,Z1317⟩,⟨(R Z2319 u47 47),Z6314,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u124 Z3088 124),Z7121,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4413,(R Z7788 u47 47),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5502 u27 27),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2505 u104 104),(R Z6534 u30 30),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3317,Z7274,Z3317,Z3317⟩⟩,⟨⟨(R u32 Z777 32),Z4666,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1838 4),Z5789,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),Z6734,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3581,(R Z7438 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3835,(R Z7595 u30 30),(R u68 Z174 68)⟩,⟨(R u87 Z1161 87),(R Z5157 u86 86),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u42 Z2160 42),Z6106,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2929 57),(R Z7021 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u42 Z450 42),Z4288,Z7714,(R u42 Z450 42)⟩,⟨Z1369,Z5407,Z1369,Z1369⟩,⟨Z2351,Z6358,Z2351,Z2351⟩,⟨(R u124 Z3104 124),(R Z7144 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4538,(R (R Z7820 u47 47) u104 104),(R u78 Z684 78)⟩,⟨(R u32 Z1623 32),Z5555,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2585,(R Z6606 u104 104),Z2585,Z2585⟩,⟨Z3372,Z7303,Z3372,Z3372⟩⟩,⟨⟨Z859,Z4688,Z859,Z859⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5817,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2747 117),(R Z6829 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3635,Z7459,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R Z7485 u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z950 87),Z4717,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1977,Z5846,Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z6886,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,Z3885,(R (R Z7651 u30 30) u64 64),Z281⟩,⟨(R u32 Z1200 32),(R Z5181 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2230,(R Z6196 u30 30),Z2230,Z2230⟩,⟨(R u57 Z2953 57),Z7057,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4340 u27 27),(R (R Z7745 u30 30) u47 47),(R u4 Z554 4)⟩,⟨Z1423,(R Z5459 u27 27),Z1423,Z1423⟩,⟨Z2438,Z6432,Z2438,Z2438⟩,⟨Z3206,Z7200,Z3206,Z3206⟩⟩,⟨⟨(R u78 Z704 78),Z4617,(R (R Z7850 u47 47) u64 64),(R u78 Z704 78)⟩,⟨(R u102 Z1750 102),Z5580,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2665,(R (R Z6664 u47 47) u104 104),Z2665,Z2665⟩,⟨Z3430,(R (R Z7385 u47 47) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,Z7520,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z5086 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2036,Z5970,Z2036,Z2036⟩,⟨Z2859,Z6944,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),(R Z4158 u86 86),Z7671,(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),Z5332,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2255 42),Z6274,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7090,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4380,Z7772,(R u68 Z590 68)⟩,⟨Z1474,(R Z5487 u27 27),Z1474,Z1474⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6492 u64 64),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3260,(R Z7245 u47 47),Z3260,Z3260⟩⟩,⟨⟨(R u79 Z747 79),Z4645,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1816,Z5733,Z1816,Z1816⟩,⟨(R u124 Z2703 124),(R Z6700 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3501,Z7421,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R Z7555 u104 104),(R u68 Z162 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5109 u86 86),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u121 Z2125 121),Z6054,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2908 u104 104),(R Z6992 u30 30),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4182 u86 86),(R (R Z7691 u30 30) u104 104),(R u1 Z404 1)⟩,⟨Z1325,Z5389,Z1325,Z1325⟩,⟨Z2325,(R Z6326 u104 104),Z2325,Z2325⟩,⟨(R u124 Z3092 124),(R Z7129 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4417,(R Z7793 u64 64),(R u78 Z634 78)⟩,⟨(R u79 Z1591 79),Z5533,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6550 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3323,(R Z7279 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4670,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u68 Z1859 68),Z5795,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z6754 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3591,(R Z7443 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3854,(R Z7619 u104 104),(R u1 Z186 1)⟩,⟨(R u87 Z1165 87),(R Z5161 u86 86),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2198,(R Z6130 u30 30),Z2198,Z2198⟩,⟨(R u121 Z2933 121),(R Z7028 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4293,(R Z7721 u104 104),(R u78 Z478 78)⟩,⟨Z1375,Z5413,Z1375,Z1375⟩,⟨(R u78 Z2378 78),Z6370,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7160 u47 47) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4546,(R Z7829 u64 64),(R u78 Z688 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5560,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2608,Z6614,Z2608,Z2608⟩,⟨Z3380,(R Z7333 u30 30),Z3380,Z3380⟩⟩,⟨⟨Z882,Z4692,Z882,Z882⟩,⟨(R u117 Z1913 117),Z5822,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),(R Z6843 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3647,(R Z7465 u47 47),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3725,(R Z7491 u30 30),(R u65 Z30 65)⟩,⟨(R u87 Z961 87),Z4729,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2001 u47 47),Z5853,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),(R Z6900 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3954,Z7655,(R (R Z307 u15 15) u23 23)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5186 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2235,Z6216,Z2235,Z2235⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7072 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4350 u27 27),(R (R Z7755 u30 30) u104 104),(R u4 Z561 4)⟩,⟨(R u124 Z1435 124),(R Z5473 u27 27),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u79 Z2442 79),(R Z6448 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3211,(R Z7217 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z735 79),Z4622,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1787,Z5717,Z1787,Z1787⟩,⟨Z2672,(R (R Z6672 u64 64) u104 104),Z2672,Z2672⟩,⟨Z3446,(R Z7392 u47 47),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,(R Z7526 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5093 u27 27) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2047,(R Z5990 u30 30),Z2047,Z2047⟩,⟨(R Z2883 u64 64),(R Z6958 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4165 u86 86),(R (R Z7675 u47 47) u104 104),(R u4 Z352 4)⟩,⟨Z1288,Z5336,Z1288,Z1288⟩,⟨(R u124 Z2276 124),(R Z6290 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3038 121),(R Z7108 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z618,Z4393,(R Z7779 u47 47),Z618⟩,⟨Z1496,(R Z5492 u27 27),Z1496,Z1496⟩,⟨Z2486,Z6502,Z2486,Z2486⟩,⟨Z3292,(R Z7253 u30 30),Z3292,Z3292⟩⟩,⟨⟨(R u79 Z751 79),Z4650,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1825 4),Z5741,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2707 124),(R (R Z6708 u47 47) u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3530,Z7427,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,(R (R Z7565 u47 47) u64 64),(R u68 Z166 68)⟩,⟨(R Z1097 u30 30),(R Z5139 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u42 Z2147 42),(R Z6080 u104 104),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2914 57),(R (R Z6998 u30 30) u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4187 u86 86),(R (R Z7696 u30 30) u64 64),(R u65 Z422 65)⟩,⟨Z1331,Z5393,Z1331,Z1331⟩,⟨Z2339,Z6334,Z2339,Z2339⟩,⟨(R u124 Z3096 124),(R (R Z7134 u30 30) u47 47),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u79 Z639 79),Z4520,Z7801,(R u79 Z639 79)⟩,⟨(R u79 Z1595 79),Z5537,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6562 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3339,(R Z7289 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),Z4674,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5801,Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z6781,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3596,(R Z7449 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3873,Z7636,(R u65 Z212 65)⟩,⟨(R u87 Z1174 87),(R Z5166 u86 86),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2213,Z6150,Z2213,Z2213⟩,⟨(R u121 Z2937 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4300,(R Z7729 u64 64),(R Z515 u15 15)⟩,⟨Z1384,(R Z5422 u27 27),Z1384,Z1384⟩,⟨(R u102 Z2388 102),Z6386,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7167 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4551,(R Z7835 u104 104),(R u78 Z692 78)⟩,⟨Z1680,Z5565,Z1680,Z1680⟩,⟨Z2621,(R Z6630 u104 104),Z2621,Z2621⟩,⟨Z3386,(R Z7347 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z905,Z4696,Z905,Z905⟩,⟨(R u102 Z1957 102),Z5828,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2755 53),(R Z6850 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3684,Z7472,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R Z7477 u104 104),(R u1 Z13 1)⟩,⟨(R Z916 u86 86),Z4705,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u102 Z1970 102),Z5837,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u117 Z2780 117),(R (R Z6871 u47 47) u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z225,Z3878,Z7641,Z225⟩,⟨(R u87 Z1179 87),(R Z5172 u86 86),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2220,(R Z6168 u64 64),Z2220,Z2220⟩,⟨(R u121 Z2942 121),(R Z7043 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4316 u27 27),(R Z7736 u30 30),(R u79 Z531 79)⟩,⟨Z1391,(R Z5427 u27 27),Z1391,Z1391⟩,⟨Z2429,Z6406,Z2429,Z2429⟩,⟨(R (R Z3181 u30 30) u64 64),Z7191,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4598,(R (R (R Z7841 u47 47) u64 64) u104 104),(R u78 Z697 78)⟩,⟨(R u65 Z1700 65),Z5571,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6646,Z2639,Z2639⟩,⟨Z3415,Z7362,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,Z7504,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z5074 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2022,Z5862,Z2022,Z2022⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6916 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4134 u86 86),Z7662,(R u79 Z322 79)⟩,⟨(R u57 Z1254 57),(R Z5320 u27 27),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2240,(R Z6232 u64 64),Z2240,Z2240⟩,⟨(R u121 Z2981 121),(R Z7079 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4361 u27 27),(R (R Z7762 u30 30) u64 64),(R u68 Z577 68)⟩,⟨Z1461,(R Z5479 u27 27),Z1461,Z1461⟩,⟨Z2448,Z6466,Z2448,Z2448⟩,⟨(R (R Z3235 u47 47) u64 64),Z7229,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z740 79),Z4632,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1802,Z5725,Z1802,Z1802⟩,⟨(R Z2691 u60 60),Z6682,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3475,Z7399,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3783,(R Z7533 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5098 u27 27) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2056 u38 38),Z6022,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2894,(R Z6976 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z372 68),(R Z4170 u86 86),(R Z7681 u64 64),(R u68 Z372 68)⟩,⟨(R Z1313 u30 30),Z5367,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨(R u124 Z3084 124),(R Z7118 u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4404,(R Z7785 u104 104),(R (R Z623 u14 14) u15 15)⟩,⟨Z1533,(R Z5498 u27 27),Z1533,Z1533⟩,⟨(R Z2501 u104 104),Z6526,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u124 Z3302 124),(R Z7262 u47 47),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z756 79),Z4658,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1834 4),Z5748,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),(R Z6728 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3566,Z7432,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3830,Z7586,(R u68 Z171 68)⟩,⟨(R u87 Z1157 87),(R Z5144 u86 86),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u42 Z2157 42),Z6094,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2922 57),(R Z7015 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4272,(R Z7706 u104 104),(R u65 Z431 65)⟩,⟨Z1339,Z5399,Z1339,Z1339⟩,⟨Z2347,(R Z6348 u64 64),Z2347,Z2347⟩,⟨(R u124 Z3101 124),Z7141,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4530,(R Z7812 u47 47),(R u78 Z681 78)⟩,⟨(R u32 Z1611 32),Z5552,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,Z6594,Z2582,Z2582⟩,⟨Z3355,Z7299,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z4685,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1891 53),Z5812,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2743 117),(R Z6823 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3619,(R Z7455 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R Z7482 u64 64),(R u1 Z18 1)⟩,⟨(R (R Z942 u23 23) u27 27),Z4713,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5842,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z6882 u47 47) u64 64),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3882,(R Z7645 u30 30),(R (R Z254 u14 14) u38 38)⟩,⟨(R u32 Z1193 32),(R Z5177 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨Z2946,(R Z7052 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z546,(R Z4336 u27 27),(R (R Z7740 u30 30) u64 64),Z546⟩,⟨(R u32 Z1405 32),(R Z5456 u27 27),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2435,(R Z6426 u104 104),Z2435,Z2435⟩,⟨Z3199,(R Z7196 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z701 78),Z4613,(R Z7845 u64 64),(R u78 Z701 78)⟩,⟨(R u42 Z1726 42),Z5576,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2661,(R Z6656 u104 104),Z2661,Z2661⟩,⟨Z3425,(R Z7371 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R Z7511 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z5081 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2027 u104 104),Z5871,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2846 117),(R Z6936 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4148 u86 86),(R Z7667 u104 104),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R Z5326 u27 27),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2246 42),(R Z6254 u30 30),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z3013 57),(R Z7085 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4366 u27 27),(R (R Z7768 u30 30) u64 64),(R u68 Z586 68)⟩,⟨(R Z1471 u30 30),(R Z5483 u27 27),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2469,Z6478,Z2469,Z2469⟩,⟨Z3247,(R Z7237 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u79 Z744 79),Z4642,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z5730,Z1813,Z1813⟩,⟨(R u124 Z2697 124),(R Z6692 u47 47),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3489,Z7411,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R Z7545 u64 64),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R Z5106 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2095 57),Z6042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2903,(R Z6986 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z389 1),(R Z4175 u86 86),(R (R Z7686 u47 47) u64 64),(R u1 Z389 1)⟩,⟨Z1319,Z5372,Z1319,Z1319⟩,⟨Z2320,Z6318,Z2320,Z2320⟩,⟨(R u124 Z3089 124),(R Z7122 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4414,(R Z7790 u64 64),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1553,(R Z5504 u27 27),Z1553,Z1553⟩,⟨(R Z2506 u104 104),(R Z6538 u30 30),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3318,(R Z7275 u47 47),Z3318,Z3318⟩⟩,⟨⟨(R u32 Z778 32),Z4667,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1848 68),Z5791,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z6736,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3585,Z7439,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3837,(R (R Z7596 u30 30) u64 64),(R u1 Z176 1)⟩,⟨(R u87 Z1162 87),(R Z5158 u86 86),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u42 Z2161 42),Z6110,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2930 121),(R Z7023 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4290,(R Z7715 u47 47),(R u42 Z456 42)⟩,⟨Z1370,Z5408,Z1370,Z1370⟩,⟨(R u42 Z2354 42),(R Z6362 u30 30),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3105,(R Z7146 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z685 78),Z4539,(R Z7821 u104 104),(R u78 Z685 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5557,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2602,(R Z6608 u104 104),Z2602,Z2602⟩,⟨Z3373,Z7305,Z3373,Z3373⟩⟩,⟨⟨Z864,Z4689,Z864,Z864⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5818,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2748 117),(R Z6838 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3639,(R Z7460 u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R Z7486 u47 47),(R u65 Z26 65)⟩,⟨(R u87 Z954 87),Z4718,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1984,Z5848,Z1984,Z1984⟩,⟨(R u53 Z2808 53),Z6890,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3886,Z7652,(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1202 32),(R Z5182 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2232,Z6206,Z2232,Z2232⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7067 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4344 u27 27),(R (R Z7747 u30 30) u64 64),(R u4 Z555 4)⟩,⟨(R u124 Z1424 124),(R Z5460 u27 27),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2439,(R Z6440 u47 47),Z2439,Z2439⟩,⟨Z3207,(R Z7201 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u79 Z732 79),Z4618,(R Z7851 u64 64),(R u79 Z732 79)⟩,⟨(R Z1762 u106 106),Z5582,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2666,(R Z6666 u104 104),Z2666,Z2666⟩,⟨Z3441,(R Z7386 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7521 u64 64),Z88⟩,⟨(R u68 Z999 68),(R Z5087 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2038,Z5974,Z2038,Z2038⟩,⟨Z2878,(R Z6945 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),(R Z4160 u86 86),(R Z7672 u64 64),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),Z5333,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u60 60),Z6276,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7094 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4388,(R Z7773 u47 47),(R u68 Z592 68)⟩,⟨Z1476,(R Z5488 u27 27),Z1476,Z1476⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6494 u30 30),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3261,Z7246,Z3261,Z3261⟩⟩,⟨⟨(R u79 Z748 79),Z4646,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z5734,Z1817,Z1817⟩,⟨Z2704,(R Z6702 u47 47),Z2704,Z2704⟩,⟨Z3505,Z7423,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,Z7557,(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z5110 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),(R Z6062 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2909 u104 104),(R (R Z6995 u30 30) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4184 u86 86),(R Z7692 u30 30),(R u65 Z415 65)⟩,⟨Z1326,Z5390,Z1326,Z1326⟩,⟨Z2330,(R Z6328 u104 104),Z2330,Z2330⟩,⟨(R u124 Z3093 124),(R (R Z7131 u30 30) u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4419,(R (R Z7795 u47 47) u64 64),(R u78 Z635 78)⟩,⟨Z1592,Z5534,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6552 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3325,(R (R Z7280 u47 47) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4671,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u68 Z1860 68),Z5797,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z6761 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3593,(R Z7444 u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3861,(R (R Z7620 u47 47) u104 104),(R u65 Z202 65)⟩,⟨(R u87 Z1167 87),(R Z5163 u86 86),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2210 u47 47),(R Z6132 u30 30),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2934 121),(R Z7030 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4294,(R (R Z7722 u64 64) u104 104),(R Z490 u106 106)⟩,⟨Z1377,Z5414,Z1377,Z1377⟩,⟨(R u102 Z2382 102),Z6374,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7161 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4547,(R (R Z7831 u47 47) u64 64),(R u78 Z689 78)⟩,⟨Z1659,Z5561,Z1659,Z1659⟩,⟨Z2610,Z6622,Z2610,Z2610⟩,⟨Z3382,(R Z7337 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z885,Z4693,Z885,Z885⟩,⟨(R u117 Z1914 117),Z5823,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),(R (R Z6845 u30 30) u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3651,Z7466,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3727,(R Z7495 u104 104),(R u65 Z31 65)⟩,⟨Z967,Z4730,Z967,Z967⟩,⟨(R Z2003 u47 47),Z5855,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2820 53),Z6904,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3958,Z7656,(R u87 (R u79 Z315 79) 87)⟩,⟨Z1235,(R Z5188 u86 86),Z1235,Z1235⟩,⟨Z2236,Z6218,Z2236,Z2236⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7073,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4352 u27 27),(R (R (R Z7756 u30 30) u47 47) u104 104),(R u4 Z563 4)⟩,⟨(R u124 Z1436 124),(R Z5474 u27 27),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u79 Z2443 79),Z6450,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3229,Z7220,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z736 79),Z4624,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1789,Z5718,Z1789,Z1789⟩,⟨Z2673,Z6674,Z2673,Z2673⟩,⟨Z3469,Z7393,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R (R Z7528 u30 30) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5094 u27 27) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2050,Z6002,Z2050,Z2050⟩,⟨(R Z2884 u64 64),(R Z6961 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4166 u86 86),(R Z7676 u104 104),(R u4 Z353 4)⟩,⟨Z1291,Z5338,Z1291,Z1291⟩,⟨(R u124 Z2278 124),(R Z6292 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3039 121),Z7109,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z619,Z4396,(R Z7781 u64 64),Z619⟩,⟨Z1497,(R Z5493 u27 27),Z1497,Z1497⟩,⟨Z2487,Z6506,Z2487,Z2487⟩,⟨(R u124 Z3295 124),(R (R Z7254 u30 30) u47 47),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4651,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1827 4),Z5742,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2709 124),(R Z6710 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3531,(R Z7428 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3826,Z7567,(R u68 Z167 68)⟩,⟨(R Z1098 u30 30),(R Z5140 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u42 Z2148 42),Z6082,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u57 Z2917 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4188 u86 86),(R Z7699 u104 104),(R u65 Z424 65)⟩,⟨Z1335,Z5395,Z1335,Z1335⟩,⟨Z2342,(R Z6340 u47 47),Z2342,Z2342⟩,⟨(R u124 Z3097 124),(R Z7135 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 Z640 79),Z4522,(R Z7803 u104 104),(R u79 Z640 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5538,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6566 u30 30) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R Z7290 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z825 1),Z4675,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u53 Z1883 53),Z5805,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2739 117),(R Z6783 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3613,(R (R Z7450 u30 30) u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3874,(R Z7637 u104 104),(R u65 Z213 65)⟩,⟨(R u87 Z1175 87),(R Z5167 u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2215 u47 47),(R Z6158 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7036 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4305,(R Z7730 u47 47),(R u79 Z520 79)⟩,⟨Z1387,(R Z5423 u27 27),Z1387,Z1387⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6394,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7168,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4552,(R (R Z7836 u64 64) u104 104),(R u78 Z693 78)⟩,⟨(R u65 Z1689 65),Z5566,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2622,Z6634,Z2622,Z2622⟩,⟨Z3388,(R (R Z7356 u30 30) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z911 u86 86),Z4701,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u102 Z1959 102),Z5830,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2757 53),Z6852,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3686,(R Z7473 u64 64),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35469 ok35469)
