import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s27363 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950455947342) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 1022407285298987028) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061571270) (lf 1153011674090078222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 8560081975002093977638) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1384593) (lf 1144016568389681196) (lf 1384593) (lf 1384593)) (node (lf 1532083) (lf 140754333990944) (lf 1532083) (lf 1532083)) (node (lf 57731139018789) (lf 7969786154746709934100) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 140750776483900) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 119858847760436) (lf 12013723795) (lf 12013723795)) (node (lf 17114325179) (lf 17180680252) (lf 17114325179) (lf 17114325179)) (node (lf 909355) (lf 936831191234347030) (lf 909355) (lf 909355)) (lf 3342673)) (node (node (lf 1812127759) (lf 136354743648356) (lf 1812127759) (lf 1812127759)) (node (lf 15638143177) (lf 7231844329804901122060) (lf 15638143177) (lf 15638143177)) (node (lf 8892402629997261095088) (lf 1153012774809681952) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 98959536521223))) (node (node (node (lf 1204359) (lf 16107044871) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1022407285433204758) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311374549144) (lf 1044913185855340558) (lf 119311374549144) (lf 119311374549144)) (node (lf 2089087) (lf 96761050234928) (lf 2089087) (lf 2089087))) (node (node (lf 11476885643) (lf 1144034160575987756) (lf 11476885643) (lf 11476885643)) (node (lf 134152566751380) (lf 124805710282790) (lf 134152566751380) (lf 134152566751380)) (node (lf 57731273252903) (lf 999907978860085268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 1153030369009254462) (lf 3309863) (lf 3309863))) (node (node (lf 963853893275631750) (lf 981886979388588090) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17181311136) (lf 140752723673156) (lf 17181311136) (lf 17181311136)) (node (lf 2056363) (lf 999913476552523798) (lf 2056363) (lf 2056363)) (lf 3408225)) (node (node (lf 11476967587) (lf 1022399588180606988) (lf 11476967587) (lf 11476967587)) (node (lf 14832672909) (lf 122055186415628) (lf 14832672909) (lf 14832672909)) (node (lf 2007251) (lf 8117423164328507850784) (lf 2007251) (lf 2007251)) (lf 131950321729580))) (node (node (node (lf 1351813) (lf 126452897726560) (lf 1351813) (lf 1351813)) (node (lf 105015240155303) (lf 1022407285701640218) (lf 105015240155303) (lf 105015240155303)) (node (lf 9224371956933029675210) (lf 8117540248023215046670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249067249) (lf 999920075367219248) (lf 17249067249) (lf 17249067249))) (node (node (lf 95667176464518) (lf 9150422825756193669166) (lf 95667176464518) (lf 95667176464518)) (node (lf 1107989973884518550) (lf 138003608895536) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 57731273498697) (lf 8117261029244364079126) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178809) (lf 7969930297422576746566) (lf 3178809) (lf 3178809))) (node (node (lf 14563877013) (lf 9371972912422530613306) (lf 14563877013) (lf 14563877013)) (node (lf 1630279) (lf 124809469689944) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 1153011674895384602) (lf 7584211023) (lf 7584211023)) (lf 3391851)) (node (node (lf 1026919682161262724) (lf 1130524462145044492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12396644407632502259728) (lf 5682272792713718054926) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 1153040262600785952) (lf 958565) (lf 958565)) (lf 837768495663366196))) (node (node (node (lf 204817) (lf 981880382318559276) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 1022413883174158368) (lf 1450033) (lf 1450033)) (node (lf 53332555800609) (lf 6051252713483388846100) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178765) (lf 1044953867785797688) (lf 3178765) (lf 3178765))) (node (node (lf 14026940559) (lf 9372026949020989390894) (lf 14026940559) (lf 14026940559)) (node (lf 1126004372998078618) (lf 124807320944700) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 132506789388457) (lf 747680005542428694) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 140752388227152) (lf 3227973) (lf 3227973))) (node (node (lf 14832328845) (lf 131955757547606) (lf 14832328845) (lf 14832328845)) (node (lf 7047028807) (lf 639588116927201292) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510992432) (lf 1153025968546758682) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3219847)) (node (node (lf 3825541159) (lf 1022421578547707918) (lf 3825541159) (lf 3825541159)) (node (lf 12617969311018801217558) (lf 7674539167076483022862) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2040055) (lf 1044925280483213348) (lf 2040055) (lf 2040055)) (lf 12483354682)))) (node (node (node (node (lf 548871) (lf 139647037456462) (lf 548871) (lf 548871)) (node (lf 12550791339) (lf 124804502355988) (lf 12550791339) (lf 12550791339)) (node (lf 9076798002144061472918) (lf 792711603769704462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 122056931246118) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1646761) (lf 126450682937388) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 124805576097828) (lf 12550824083) (lf 12550824083)) (node (lf 130307766132933) (lf 972858889278521364) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522847) (lf 140751447654460) (lf 3522847) (lf 3522847))) (node (node (lf 7748434236364146507923) (lf 136351522422836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325103) (lf 1022431477373730878) (lf 12819325103) (lf 12819325103)) (node (lf 1958125) (lf 1044917583901851670) (lf 1958125) (lf 1958125)) (lf 3227993)) (node (node (lf 1288063580436119574) (lf 139653412798566) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1794251) (lf 1153009474932572172) (lf 1794251) (lf 1794251)) (node (lf 974965) (lf 855771894291824672) (lf 974965) (lf 974965)) (lf 9060335660))) (node (node (node (lf 1335435) (lf 16644104312) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 124804636573718) (lf 1433647) (lf 1433647)) (node (lf 136354006106264) (lf 8117423154432903200782) (lf 136354006106264) (lf 136354006106264)) (node (lf 210015244632126) (lf 855780690384879664) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 9887652990688889487364) (lf 1117019159478976556) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819259559) (lf 1022431475763118118) (lf 12819259559) (lf 12819259559)) (node (lf 131407277777095) (lf 8560262109091584475156) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522861) (lf 1153035866567475262) (lf 3522861) (lf 3522861))) (node (node (lf 3825410071) (lf 117660227125306) (lf 3825410071) (lf 3825410071)) (node (lf 13624713411) (lf 124809469542470) (lf 13624713411) (lf 13624713411)) (node (lf 7584194661) (lf 1153040261929697302) (lf 7584194661) (lf 7584194661)) (lf 3391845)) (node (node (lf 8338730055520019054755) (lf 1022407284762116108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062970472298791052) (lf 999907978323214348) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 2023635) (lf 7969876233336327274528) (lf 2023635) (lf 2023635)) (lf 810743599364210734))) (node (node (node (lf 188423) (lf 1035953267681312868) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 124804905009178) (lf 131403519221903) (lf 131403519221903)) (node (lf 9224371956382669815962) (lf 1153042460416114702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 108856349261880) (lf 3195139) (lf 3195139))) (node (node (lf 2214731791) (lf 1026916379263615022) (lf 2214731791) (lf 2214731791)) (node (lf 1405189058262794264) (lf 15234203704) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66528037642341) (lf 720658407509721110) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309881) (lf 8560262136579375169606) (lf 3309881) (lf 3309881))) (node (node (lf 6107389979) (lf 14630469710) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821732469624815622) (lf 140754334449752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735119) (lf 999895884634652698) (lf 8523735119) (lf 8523735119)) (lf 3408241)) (node (node (lf 88859811084653856798556166) (lf 140752723214348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948497) (lf 675618013457858574) (lf 16174948497) (lf 16174948497)) (node (lf 16712114357) (lf 1044957170078908448) (lf 16712114357) (lf 16712114357)) (lf 12080701492))) (node (node (node (lf 598057) (lf 12080021548) (lf 598057) (lf 598057)) (node (lf 11216124826914660876304) (lf 1022421579755667488) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1585320401323098144) (lf 7231844334202947633172) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293453) (lf 127558247841848) (lf 3293453) (lf 3293453))) (node (node (lf 11879587985) (lf 7896044232040197341236) (lf 11879587985) (lf 11879587985)) (node (lf 33539064504365) (lf 124807857881148) (lf 33539064504365) (lf 33539064504365)) (node (lf 136905372803241) (lf 792716001816215574) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 1153042465382170712) (lf 3162439) (lf 3162439))) (node (node (lf 14832279693) (lf 125358956118106) (lf 14832279693) (lf 14832279693)) (node (lf 5973352521) (lf 1152999579327774732) (lf 5973352521) (lf 5973352521)) (node (lf 141303419363505) (lf 999917874867535898) (lf 141303419363505) (lf 141303419363505)) (lf 3441021)) (node (node (lf 7046766629) (lf 1022435872199081998) (lf 7046766629) (lf 7046766629)) (node (lf 119311441748167) (lf 1153006176531857422) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 122056797028388) (lf 16577781975) (lf 16577781975)) (lf 1035930177937129530)))) (node (node (node (node (lf 286739) (lf 1089632) (lf 286739) (lf 286739)) (node (lf 837765199679471754) (lf 1022435872601735188) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 66526963769417) (lf 855761998687174670) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089211) (lf 999907980068044838) (lf 2089211) (lf 2089211))) (node (node (lf 1812045835) (lf 14630469676) (lf 1812045835) (lf 1812045835)) (node (lf 31339638464533) (lf 1022435873675477028) (lf 31339638464533) (lf 31339638464533)) (node (lf 128108474179749) (lf 972858889278554132) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178789) (lf 140751984590908) (lf 3178789) (lf 3178789))) (node (node (lf 1243022086067363844) (lf 8486529193584326639668) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819243169) (lf 1044959920871243838) (lf 12819243169) (lf 12819243169)) (node (lf 1941675) (lf 8117423158830949711894) (lf 1941675) (lf 1941675)) (lf 3359067)) (node (node (lf 6509830169) (lf 9150621008329054142554) (lf 6509830169) (lf 6509830169)) (node (lf 14027415749) (lf 999890386136907788) (lf 14027415749) (lf 14027415749)) (node (lf 974947) (lf 855771894291857440) (lf 974947) (lf 974947)) (lf 1105964))) (node (node (node (lf 1597603) (lf 1035945571099918422) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 1022431474689376278) (lf 34637770711055) (lf 34637770711055)) (node (lf 1558296054712582170) (lf 999906878945787918) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 141304358887615) (lf 999903582692556848) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1187981) (lf 98967723868206) (lf 1187981) (lf 1187981)) (node (lf 16577454247) (lf 124806381371440) (lf 16577454247) (lf 16577454247)) (node (lf 135805189808295) (lf 140752387735572) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506479) (lf 999920076306743358) (lf 3506479) (lf 3506479))) (node (node (lf 5972893717) (lf 126456320278586) (lf 5972893717) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 140754334302278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315693613) (lf 140752387751958) (lf 7315693613) (lf 7315693613)) (lf 3359079)) (node (node (lf 55528894341157) (lf 76972458213388) (lf 55528894341157) (lf 55528894341157)) (node (lf 43435743043599) (lf 999920072951300108) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859795) (lf 999907979665391648) (lf 1859795) (lf 1859795)) (lf 11678031918))) (node (node (node (lf 1237127) (lf 1080990363332509798) (lf 1237127) (lf 1237127)) (node (lf 105015105872015) (lf 1022438072027676698) (lf 105015105872015) (lf 105015105872015)) (node (lf 1810651) (lf 5903633724897170210836) (lf 1810651) (lf 1810651)) (node (lf 3514795) (lf 17180360760) (lf 3514795) (lf 3514795))) (node (node (lf 3288473613) (lf 11677728814) (lf 3288473613) (lf 3288473613)) (node (lf 11584834534455804051498) (lf 124809065988152) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 132506789404901) (lf 7969714098252183502870) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440955) (lf 140752388145222) (lf 3440955) (lf 3440955))) (node (node (lf 14698111115) (lf 16643981390) (lf 14698111115) (lf 14698111115)) (node (lf 1035937878814244998) (lf 140752723869788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114734831) (lf 855768595756974106) (lf 17114734831) (lf 17114734831)) (lf 3539313)) (node (node (lf 11745419427) (lf 1022401787338113038) (lf 11745419427) (lf 11745419427)) (node (lf 14698602707) (lf 7969669057857863204878) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 792723698129174564) (lf 8121147495) (lf 8121147495)) (lf 1035926877187244039))) (node (node (node (lf 1253511) (lf 1035926877187244076) (lf 1253511) (lf 1253511)) (node (lf 16174686377) (lf 1022435873407041568) (lf 16174686377) (lf 16174686377)) (node (lf 843875) (lf 1153009475469443092) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 936853181466918972) (lf 3178773) (lf 3178773))) (node (node (lf 1543675923) (lf 9150422829054728552500) (lf 1543675923) (lf 1543675923)) (node (lf 1423171021246464044) (lf 124809065988156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9150634525732254580904) (lf 1153018271696814102) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342663)) (node (node (lf 120956615032972) (lf 139652607492186) (lf 120956615032972) (lf 120956615032972)) (node (lf 14027399367) (lf 1153002877862707212) (lf 14027399367) (lf 14027399367)) (node (lf 141303419347121) (lf 140752387784730) (lf 141303419347121) (lf 141303419347121)) (lf 3359103)) (node (node (lf 11342766245) (lf 138003608616974) (lf 11342766245) (lf 11342766245)) (node (lf 122610110881943) (lf 7674566188674247294990) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 999907979933827108) (lf 66527500640313) (lf 66527500640313)) (lf 1105998)))) (node (node (node (node (lf 1204357) (lf 15301927012) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 140752723279892) (lf 26941055082509) (lf 26941055082509)) (node (lf 12691900407449987383320) (lf 936826793187835918) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 208914994790460) (lf 999917875672842278) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 11476770955) (lf 16107044908) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 1044959919126413348) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707908163813707907236) (lf 999903580813508628) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309861) (lf 17181687868) (lf 3309861) (lf 3309861))) (node (node (lf 1237015) (lf 9150620987438333214772) (lf 1237015) (lf 1237015)) (node (lf 12752126112) (lf 1022438074846249028) (lf 12752126112) (lf 12752126112)) (node (lf 1958059) (lf 999906879482658838) (lf 1958059) (lf 1958059)) (lf 3539291)) (node (node (lf 1319057) (lf 9372063008604333998182) (lf 1319057) (lf 1319057)) (node (lf 14027366541) (lf 999895883695128588) (lf 14027366541) (lf 14027366541)) (node (lf 679987) (lf 122056528592928) (lf 679987) (lf 679987)) (lf 125351036813319))) (node (node (node (lf 303109) (lf 1080983766262743130) (lf 303109) (lf 303109)) (node (lf 91277957943849737030778894) (lf 1044959918186889238) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122610379350171) (lf 7969930266636251168782) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445881521099733975230) (lf 1153030368069730352) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5301985295) (lf 8855247898978539700270) (lf 5301985295) (lf 5301985295)) (node (lf 135252682358950) (lf 1022425978875985968) (lf 135252682358950) (lf 135252682358950)) (node (lf 9076870067985174806694) (lf 693636810013884438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260721) (lf 140752388079678) (lf 3260721) (lf 3260721))) (node (node (lf 10268893333) (lf 8412679170193105797178) (lf 10268893333) (lf 10268893333)) (node (lf 1459221259480481796) (lf 138003609157712) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941733) (lf 7969714100451206758426) (lf 1941733) (lf 1941733)) (lf 3260777)) (node (node (lf 125906229436579) (lf 1022425976460066828) (lf 125906229436579) (lf 125906229436579)) (node (lf 12322920480632667160590) (lf 7010429358823966933006) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007157) (lf 1153035864554209312) (lf 2007157) (lf 2007157)) (lf 1116988374025961518))) (node (node (node (lf 139271) (lf 1144050653250650119) (lf 139271) (lf 139271)) (node (lf 8781442908838841073806) (lf 140752723329050) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 139652943790294) (lf 999881590580625428) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227913) (lf 122059078811704) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 139649654702126) (lf 5436219409) (lf 5436219409)) (node (lf 11584834533905444192282) (lf 127558583386168) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 132506789404873) (lf 1153009475603660822) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 999920077514702928) (lf 3350935) (lf 3350935))) (node (node (lf 10805797005) (lf 1144046255204073550) (lf 10805797005) (lf 10805797005)) (node (lf 1646665) (lf 17181728990) (lf 1646665) (lf 1646665)) (node (lf 17114718383) (lf 7674701303260138422298) (lf 17114718383) (lf 17114718383)) (lf 3424633)) (node (node (lf 8486285992611741450374) (lf 1022413881966198798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698569875) (lf 1153003977508569102) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 8560081973902582349860) (lf 7986798679) (lf 7986798679)) (lf 1144013270325116980))) (node (node (node (lf 1253509) (lf 12482723884) (lf 1253509) (lf 1253509)) (node (lf 1482931) (lf 124809469231136) (lf 1482931) (lf 1482931)) (node (lf 1892579) (lf 1153011674492731412) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 140750239547452) (lf 3293461) (lf 3293461))) (node (node (lf 10403094675) (lf 1080962874132250676) (lf 10403094675) (lf 10403094675)) (node (lf 8523341883) (lf 15235530812) (lf 8523341883) (lf 8523341883)) (node (lf 893003) (lf 140747555143702) (lf 893003) (lf 893003)) (lf 3490127)) (node (node (lf 4228128795) (lf 16643981408) (lf 4228128795) (lf 4228128795)) (node (lf 14564270277) (lf 1153003977374351372) (lf 14564270277) (lf 14564270277)) (node (lf 132506789224625) (lf 8117306070738196004896) (lf 132506789224625) (lf 132506789224625)) (lf 3473791)) (node (node (lf 15637749925) (lf 1022399588717477908) (lf 15637749925) (lf 15637749925)) (node (lf 122609976631447) (lf 8560009904213916385294) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956299993) (lf 140752387866660) (lf 141303956299993) (lf 141303956299993)) (lf 125353251864654))))) (node (node (node (node (node (lf 90119) (lf 136348368306254) (lf 90119) (lf 90119)) (node (lf 3959791659) (lf 1022413882368851988) (lf 3959791659) (lf 3959791659)) (node (lf 8191327264458147414166) (lf 999890386271125518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 1153018272770555942) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1646737) (lf 639020) (lf 1646737) (lf 1646737)) (node (lf 1466531) (lf 1022413883442593828) (lf 1466531) (lf 1466531)) (node (lf 107598678076773038304280644) (lf 1153018271562596372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 972891874627551292) (lf 3293463) (lf 3293463))) (node (node (lf 14161207443) (lf 12080382004) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 17181728828) (lf 1564847) (lf 1564847)) (node (lf 811083) (lf 972859988790181910) (lf 811083) (lf 811083)) (lf 3424599)) (node (node (lf 4228079639) (lf 139653278580836) (lf 4228079639) (lf 4228079639)) (node (lf 6107553867) (lf 7674566187574735667212) (lf 6107553867) (lf 6107553867)) (node (lf 9445818464107209818288) (lf 999895885037305888) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 102263507337260))) (node (node (node (lf 1335431) (lf 16107233392) (lf 1335431) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 1022408384944848918) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 136354006220952) (lf 140747018305550) (lf 136354006220952) (lf 136354006220952)) (node (lf 210015244697710) (lf 855780690384846896) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 13624369291) (lf 1080989262411497516) (lf 13624369291) (lf 13624369291)) (node (lf 1098977826827436180) (lf 91266109374502) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 108203214782563847118798918) (lf 999913476418306068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326247) (lf 7969930293024530235454) (lf 3326247) (lf 3326247))) (node (node (lf 1253401) (lf 1026922976333381690) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 1022431477910601798) (lf 4765294659) (lf 4765294659)) (node (lf 1663147) (lf 1153035863883120662) (lf 1663147) (lf 1663147)) (lf 3490145)) (node (node (lf 12013838499) (lf 1022401787203895308) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472298791108) (lf 140746884087820) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 2007219) (lf 999903581618815008) (lf 2007219) (lf 2007219)) (lf 131948911886343))) (node (node (node (lf 1613957) (lf 139646903238752) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 1022413882771505178) (lf 97318524477583) (lf 97318524477583)) (node (lf 9224371956933029675162) (lf 999917874062229518) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 140752387964976) (lf 17249018097) (lf 17249018097))) (node (node (lf 95667109314694) (lf 9371783754641110941742) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524279119913) (lf 1044959919931719728) (lf 66524279119913) (lf 66524279119913)) (node (lf 57731273498665) (lf 999883789738131478) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211577) (lf 999913479773749318) (lf 3211577) (lf 3211577))) (node (node (lf 14563942553) (lf 9372026955618059157562) (lf 14563942553) (lf 14563942553)) (node (lf 56630687899719) (lf 138003609223256) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584210991) (lf 999890387076431898) (lf 7584210991) (lf 7584210991)) (lf 3457387)) (node (node (lf 1026919682362613892) (lf 124809469067276) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12396716465226540187664) (lf 5903633721598635327502) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958517) (lf 999920074293477408) (lf 958517) (lf 958517)) (lf 98965106835508))) (node (node (node (lf 335889) (lf 1144009971319816236) (lf 335889) (lf 335889)) (node (lf 62125695688749) (lf 124805307629600) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332555735073) (lf 720657307998093332) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 140751984590904) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 9372062977818008420398) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998013082) (lf 107758783856700) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136904835899593) (lf 999890386807996438) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 1153049061915164752) (lf 3260741) (lf 3260741))) (node (node (lf 10805747853) (lf 136353804124246) (lf 10805747853) (lf 10805747853)) (node (lf 5436416069) (lf 7010402336126691033100) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488510795824) (lf 999907979262738458) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375485)) (node (node (lf 7046766631) (lf 1022424877082640398) (lf 7046766631) (lf 7046766631)) (node (lf 12618104419557713788950) (lf 8117261024846317568014) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783975) (lf 140748494667812) (lf 17114783975) (lf 17114783975)) (lf 102261024309255)))) (node (node (node (node (lf 155659) (lf 14362402902) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 1022424877485293588) (lf 11745452171) (lf 11745452171)) (node (lf 9076798001593970114710) (lf 7010555459613533536270) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933528) (lf 140748628918310) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7379454317793767374980) (lf 136347495546924) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482805) (lf 1022424878559035428) (lf 1482805) (lf 1482805)) (node (lf 130307766132901) (lf 990873288056438804) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211553) (lf 990910671452045372) (lf 3211553) (lf 3211553))) (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 1022435875420307518) (lf 17114325179) (lf 17114325179)) (node (lf 1941731) (lf 140747555176470) (lf 1941731) (lf 1941731)) (lf 3277145)) (node (node (lf 1288063580436119566) (lf 136355548954736) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1663115) (lf 7010501415318493364236) (lf 1663115) (lf 1663115)) (node (lf 958563) (lf 972865486348288032) (lf 958563) (lf 958563)) (lf 360453))) (node (node (node (lf 1597579) (lf 17046741118) (lf 1597579) (lf 1597579)) (node (lf 26941189349391) (lf 137998776107030) (lf 26941189349391) (lf 26941189349391)) (node (lf 1794139) (lf 999903580410855438) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640382) (lf 972874282441343024) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1206973497100812292) (lf 1144040757645852716) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12819259543) (lf 1022435873809694758) (lf 12819259543) (lf 12819259543)) (node (lf 131407277777063) (lf 1153040261795479572) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359023) (lf 8117540274411494113342) (lf 3359023) (lf 3359023))) (node (node (lf 5972893719) (lf 119859250413626) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 138003609075782) (lf 14161584323) (lf 14161584323)) (node (lf 925805) (lf 999920073622388758) (lf 925805) (lf 925805)) (lf 3424613)) (node (node (lf 1351717) (lf 1022408384273760268) (lf 1351717) (lf 1351717)) (node (lf 1062970471896088716) (lf 1153035863212032012) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2023603) (lf 8117450185926272122912) (lf 2023603) (lf 2023603)) (lf 837765197128482862))) (node (node (node (lf 319495) (lf 1080989263820882020) (lf 319495) (lf 319495)) (node (lf 105015105904807) (lf 1022424877887946778) (lf 105015105904807) (lf 105015105904807)) (node (lf 1810525) (lf 1044957168870948878) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 120952453562424) (lf 3227907) (lf 3227907))) (node (node (lf 3288473615) (lf 1116988373153202222) (lf 3288473615) (lf 3288473615)) (node (lf 11511308765289616048152) (lf 124807723647032) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66527500738601) (lf 720658407778156566) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326265) (lf 1153040265150922822) (lf 3326265) (lf 3326265))) (node (node (lf 12550627475) (lf 786510) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 124809469722716) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735087) (lf 1153018271965249562) (lf 8523735087) (lf 8523735087)) (lf 3441009)) (node (node (lf 10847144904496058220550) (lf 140754333827084) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131955422724240) (lf 7010438366023221690382) (lf 131955422724240) (lf 131955422724240)) (node (lf 16443547829) (lf 140752387833888) (lf 16443547829) (lf 16443547829)) (lf 98962489376775))) (node (node (node (lf 79791760605869320014184452) (lf 981883680853491756) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702697) (lf 1022424878290599968) (lf 11879702697) (lf 11879702697)) (node (lf 1585320401323032608) (lf 7969714097152671875092) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326221) (lf 17181687864) (lf 3326221) (lf 3326221))) (node (node (lf 14027071633) (lf 8043618184630142189620) (lf 14027071633) (lf 14027071633)) (node (lf 4094124085) (lf 114355853721660) (lf 4094124085) (lf 4094124085)) (node (lf 9150666052579048063176) (lf 7010555464011580047382) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211591) (lf 140752388292696) (lf 3211591) (lf 3211591))) (node (node (lf 87971266199692) (lf 126458467762266) (lf 87971266199692) (lf 87971266199692)) (node (lf 7047094345) (lf 5903624713299868942348) (lf 7047094345) (lf 7047094345)) (node (lf 132507191877809) (lf 1153040262198132762) (lf 132507191877809) (lf 132507191877809)) (lf 3473789)) (node (node (lf 3825606697) (lf 1022438071222370318) (lf 3825606697) (lf 3825606697)) (node (lf 119311441748119) (lf 720654009463209998) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023655) (lf 140748494700580) (lf 2023655) (lf 2023655)) (lf 1144016568860000314)))) (node (node (node (node (lf 548899) (lf 786439) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 1022438071625023508) (lf 26941055131661) (lf 26941055131661)) (node (lf 12691792317210438467608) (lf 122055320600590) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056411) (lf 1153030367398641702) (lf 2056411) (lf 2056411))) (node (node (lf 1812062219) (lf 786476) (lf 1812062219) (lf 1812062219)) (node (lf 33538661720085) (lf 1022438072698765348) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705543946405) (lf 990873288056471572) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195173) (lf 122060555386940) (lf 3195173) (lf 3195173))) (node (node (lf 12147925139) (lf 8855464075059188760628) (lf 12147925139) (lf 12147925139)) (node (lf 17248542897) (lf 1022425980218163268) (lf 17248542897) (lf 17248542897)) (node (lf 1958115) (lf 999903580947726358) (lf 1958115) (lf 1958115)) (lf 3391835)) (node (node (lf 6509830161) (lf 9150621013826612281444) (lf 6509830161) (lf 6509830161)) (node (lf 14027415693) (lf 1153012773467504652) (lf 14027415693) (lf 14027415693)) (node (lf 974931) (lf 936836688792485920) (lf 974931) (lf 974931)) (lf 119855693643820))) (node (node (node (lf 7158066364012550996100) (lf 119853210615815) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 1022438071759241238) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12765561280206010400794) (lf 1153029266276384782) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141304358756543) (lf 1153025970023153712) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1171471) (lf 8043591159733843034158) (lf 1171471) (lf 1171471)) (node (lf 16577454231) (lf 96763667513392) (lf 16577454231) (lf 16577454231)) (node (lf 9076870068535266394310) (lf 1153049057888632852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178801) (lf 8560280146579838173246) (lf 3178801) (lf 3178801))) (node (node (lf 3825475609) (lf 131953878499386) (lf 3825475609) (lf 3825475609)) (node (lf 1613893) (lf 1022435876628267088) (lf 1613893) (lf 1613893)) (node (lf 892973) (lf 1153049058022850582) (lf 892973) (lf 892973)) (lf 3424615)) (node (node (lf 88253503491431971867082756) (lf 124803965485068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 61028197523471) (lf 140752387670028) (lf 61028197523471) (lf 61028197523471)) (node (lf 1859763) (lf 1153030366995988512) (lf 1859763) (lf 1859763)) (lf 95666572099630))) (node (node (node (lf 1368199) (lf 1117019160351539302) (lf 1368199) (lf 1368199)) (node (lf 131403384938639) (lf 124809469181978) (lf 131403384938639) (lf 131403384938639)) (node (lf 140202699612375) (lf 675621311724306452) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 990896377800671288) (lf 3383707) (lf 3383707))) (node (node (lf 5435957261) (lf 125356003328046) (lf 5435957261) (lf 5435957261)) (node (lf 11584834534455804051482) (lf 124809334456376) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136904835916005) (lf 8117288050842128351254) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506491) (lf 999917878491414608) (lf 3506491) (lf 3506491))) (node (node (lf 14698373275) (lf 17046683726) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 140754334482524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194287) (lf 936833390257602586) (lf 16175194287) (lf 16175194287)) (lf 3252619)) (node (node (lf 127005338427555) (lf 1022405085873045518) (lf 127005338427555) (lf 127005338427555)) (node (lf 14430134467) (lf 8117243010447808053262) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 792723698397610020) (lf 8121147479) (lf 8121147479)) (lf 1035926879402246196))) (node (node (node (lf 1384583) (lf 1080962874132037676) (lf 1384583) (lf 1384583)) (node (lf 16174686353) (lf 1130522264463933472) (lf 16174686353) (lf 16174686353)) (node (lf 811075) (lf 6493992585651732906004) (lf 811075) (lf 811075)) (node (lf 3195157) (lf 972881979022753852) (lf 3195157) (lf 3195157))) (node (node (lf 1812111379) (lf 9371783757939645825076) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 120952923586620) (lf 1564735) (lf 1564735)) (node (lf 9150666052579047833768) (lf 82467399073814) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162443)) (node (node (lf 120957017686156) (lf 15301640288) (lf 120957017686156) (lf 120957017686156)) (node (lf 14564270279) (lf 675616913946230796) (lf 14564270279) (lf 14564270279)) (node (lf 132507057660081) (lf 1153049058291286042) (lf 132507057660081) (lf 132507057660081)) (lf 3383707)) (node (node (lf 11879653543) (lf 1044959917650018318) (lf 11879653543) (lf 11879653543)) (node (lf 135804250415303) (lf 7969714093854136991758) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 1153030367264423972) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 117656804573262)))) (node (node (node (node (lf 1335429) (lf 15436128358) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 140754333892628) (lf 33538393350157) (lf 33538393350157)) (node (lf 136903762043081) (lf 972855590743670798) (lf 136903762043081) (lf 136903762043081)) (node (lf 208914994659388) (lf 1153040263003439142) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10403045515) (lf 16643981356) (lf 10403045515) (lf 10403045515)) (node (lf 134702322458773) (lf 140752723410980) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003056068993060733092) (lf 1153025968144105492) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162407) (lf 140753058463804) (lf 3162407) (lf 3162407))) (node (node (lf 10256777027746147745798) (lf 9371981916323250487348) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17181425840) (lf 124809469526084) (lf 17181425840) (lf 17181425840)) (node (lf 1859787) (lf 1153029266813255702) (lf 1859787) (lf 1859787)) (lf 3195229)) (node (node (lf 1335331) (lf 16845135932) (lf 1335331) (lf 1335331)) (node (lf 15906611409) (lf 1153018271025725452) (lf 15906611409) (lf 15906611409)) (node (lf 2023669) (lf 140748226265120) (lf 2023669) (lf 2023669)) (lf 125353386082348))) (node (node (node (lf 565253) (lf 1144034160575987719) (lf 565253) (lf 565253)) (node (lf 97318524510375) (lf 140752723296278) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510733439179) (lf 8117504219226196017166) (lf 121510733439179) (lf 121510733439179)) (node (lf 9408965512754617893054) (lf 1153035865627951152) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 81605370723237347941498886) (lf 9371756733043346669614) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135252682358934) (lf 1022431476434206768) (lf 135252682358934) (lf 135252682358934)) (node (lf 1908841) (lf 7010456384819777716246) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 1153049060707205182) (lf 3309873) (lf 3309873))) (node (node (lf 10805780631) (lf 9150566947541339553850) (lf 10805780631) (lf 10805780631)) (node (lf 15369543875) (lf 1044959922079203408) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 8117288053041151606810) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 810740302977712260) (lf 1022431474018287628) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1712209) (lf 999880490666328078) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 8117540257918819696672) (lf 991349) (lf 991349)) (lf 1116988373152940039))) (node (node (node (lf 204807) (lf 810743593928343596) (lf 204807) (lf 204807)) (node (lf 8781505959783715651726) (lf 140754333941786) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 17047478490) (lf 1153003977911222292) (lf 17047478490) (lf 17047478490)) (node (lf 3260681) (lf 122059749982264) (lf 3260681) (lf 3260681))) (node (node (lf 9731956877) (lf 9150566940944269787182) (lf 9731956877) (lf 9731956877)) (node (lf 105015911276699) (lf 17181728824) (lf 105015911276699) (lf 105015911276699)) (node (lf 132506789404841) (lf 738672806287671318) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 8560280156475442823248) (lf 3547567) (lf 3547567))) (node (node (lf 14832378011) (lf 119861129461846) (lf 14832378011) (lf 14832378011)) (node (lf 4899528773) (lf 17181925598) (lf 4899528773) (lf 4899528773)) (node (lf 1974385) (lf 7969849208440028119066) (lf 1974385) (lf 1974385)) (lf 3449251)) (node (node (lf 1384489) (lf 124804099670030) (lf 1384489) (lf 1384489)) (node (lf 981902380672499858) (lf 5903651735997144842254) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114800375) (lf 1153018272636338212) (lf 17114800375) (lf 17114800375)) (lf 1144013269854748679))) (node (node (node (lf 1384581) (lf 981886979388424236) (lf 1384581) (lf 1384581)) (node (lf 12550840499) (lf 138003608764448) (lf 12550840499) (lf 12550840499)) (node (lf 1859779) (lf 1153012774004375572) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 122058944577596) (lf 3326229) (lf 3326229))) (node (node (lf 12013707411) (lf 1116991671688085556) (lf 12013707411) (lf 12013707411)) (node (lf 8523341871) (lf 16846143548) (lf 8523341871) (lf 8523341871)) (node (lf 892971) (lf 855766396733718550) (lf 892971) (lf 892971)) (lf 3211601)) (node (node (lf 2214780943) (lf 17046683744) (lf 2214780943) (lf 2214780943)) (node (lf 15638012101) (lf 1153006176397639692) (lf 15638012101) (lf 15638012101)) (node (lf 141303419117745) (lf 999889287967440928) (lf 141303419117745) (lf 141303419117745)) (lf 3506559)) (node (node (lf 15637815465) (lf 1022401787740766228) (lf 15637815465) (lf 15637815465)) (node (lf 118211661586583) (lf 1153009475066789902) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 1153049058962374692) (lf 136905775456473) (lf 136905775456473)) (lf 126452763508814))))) (node (node (node (node (node (lf 155655) (lf 136348502523982) (lf 155655) (lf 155655)) (node (lf 3959808043) (lf 124804502323220) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061571222) (lf 1153012773601722382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 1044926379994841126) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1384601) (lf 119852807864364) (lf 1384601) (lf 1384601)) (node (lf 1466515) (lf 124805576065060) (lf 1466515) (lf 1466515)) (node (lf 107598678076773038304280612) (lf 81367887446036) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408159) (lf 990906273405468732) (lf 3408159) (lf 3408159))) (node (node (lf 12013756563) (lf 125356405981236) (lf 12013756563) (lf 12013756563)) (node (lf 2089151) (lf 17181925436) (lf 2089151) (lf 2089151)) (node (lf 614443) (lf 990874387568099350) (lf 614443) (lf 614443)) (lf 3178841)) (node (node (lf 4228079631) (lf 131956831289446) (lf 4228079631) (lf 4228079631)) (node (lf 12175256455500754599946) (lf 7969714092754625363980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9445818464106941382832) (lf 1153018272367902752) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 102263641554988))) (node (node (node (lf 1597575) (lf 16644087928) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 1022413882503069718) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1117012018962432152) (lf 7674701296663068655630) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720444884563640382) (lf 1044931877552980016) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7453250302387237781643) (lf 1144039658134208556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 1022424878693253158) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 108203214782563847118798886) (lf 1153035863748902932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440941) (lf 8117504245614475083838) (lf 3440941) (lf 3440941))) (node (node (lf 1677910037) (lf 1116994970222968890) (lf 1677910037) (lf 1677910037)) (node (lf 5033730115) (lf 1022435875957178438) (lf 5033730115) (lf 5033730115)) (node (lf 9224444023323630321834) (lf 999917874599100438) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3514795)) (node (node (lf 11476983971) (lf 1022405085738827788) (lf 11476983971) (lf 11476983971)) (node (lf 990906280788394124) (lf 999903580276637708) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2056439) (lf 8560145022098342395936) (lf 2056439) (lf 2056439)) (lf 136348368306220))) (node (node (node (lf 1105927) (lf 1035953267547095140) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 124804904976410) (lf 131403519221927) (lf 131403519221927)) (node (lf 9224371956933029609626) (lf 1153040261392826382) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304291852528) (lf 1153049059767681072) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1187857) (lf 11677581358) (lf 1187857) (lf 1187857)) (node (lf 1405154423310975000) (lf 140754334122032) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66528037642343) (lf 8559982887014198624278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227961) (lf 8560226107782356140102) (lf 3227961) (lf 3227961))) (node (node (lf 972865490711134356) (lf 9372062984415078187066) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 56630687948871) (lf 1044959922616074328) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735143) (lf 1153012774407028762) (lf 8523735143) (lf 8523735143)) (lf 3285391)) (node (node (lf 1368103) (lf 138003608600588) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078722576) (lf 6493929531958414721038) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7852564533) (lf 8560280130087163756576) (lf 7852564533) (lf 7852564533)) (lf 12080685108))) (node (node (node (lf 598033) (lf 837768490630152236) (lf 598033) (lf 598033)) (node (lf 11215841098488869093392) (lf 87967574491168) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287299617) (lf 720657308266528788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 122060555386936) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 837768491972378676) (lf 11879456909) (lf 11879456909)) (node (lf 1126002723126591642) (lf 124807723647036) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904835899561) (lf 1153012774138593302) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 999920078051573848) (lf 3293509) (lf 3293509))) (node (node (lf 14832378005) (lf 139652339056726) (lf 14832378005) (lf 14832378005)) (node (lf 5973286981) (lf 7674485122781442850828) (lf 5973286981) (lf 5973286981)) (node (lf 132507192074417) (lf 999913476820959258) (lf 132507192074417) (lf 132507192074417)) (lf 3391869)) (node (node (lf 3288670245) (lf 1022425976594284558) (lf 3288670245) (lf 3288670245)) (node (lf 12618104419007622332438) (lf 999883789201260558) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783959) (lf 855774093315112996) (lf 17114783959) (lf 17114783959)) (lf 1026922978548154426)))) (node (node (node (node (lf 286731) (lf 14630821978) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 1022425976996937748) (lf 12550758563) (lf 12550758563)) (node (lf 1777753) (lf 999895883829346318) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186392) (lf 999903582021468198) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1138699) (lf 139646433083436) (lf 1138699) (lf 1138699)) (node (lf 33538930286629) (lf 1022425978070679588) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705812644037) (lf 140747420925972) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244321) (lf 122060286918716) (lf 3244321) (lf 3244321))) (node (node (lf 1243006692703223812) (lf 8043744285419708792884) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 140200551866543) (lf 124809469476926) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056429) (lf 7674701301061115166742) (lf 2056429) (lf 2056429)) (lf 3293529)) (node (node (lf 1288063580033433614) (lf 139654083887216) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14698504387) (lf 999889286625263628) (lf 14698504387) (lf 14698504387)) (node (lf 958547) (lf 122056528560160) (lf 958547) (lf 958547)) (lf 1089580))) (node (node (node (lf 1335443) (lf 17046683655) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 1022424877619511318) (lf 26941189316623) (lf 26941189316623)) (node (lf 1558296054712647754) (lf 8560145012202737745934) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 141304358953183) (lf 122057602334768) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1206988890464952324) (lf 1144046255204073516) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12013854871) (lf 1022438072832983078) (lf 12013854871) (lf 12013854871)) (node (lf 128108608413863) (lf 999920073488171028) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 999917877283455038) (lf 3408175) (lf 3408175))) (node (node (lf 2214797333) (lf 12483035194) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 1044959921408114758) (lf 13624729795) (lf 13624729795)) (node (lf 7584194605) (lf 1153042460952985622) (lf 7584194605) (lf 7584194605)) (lf 3457381)) (node (node (lf 29140078370853) (lf 1022413881831981068) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062970472298741900) (lf 999917873928011788) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 2056403) (lf 999906880153747488) (lf 2056403) (lf 2056403)) (lf 95666437734446))) (node (node (node (lf 581639) (lf 1117018060839911524) (lf 581639) (lf 581639)) (node (lf 96218744414351) (lf 1022431474957811738) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510321755) (lf 140752387686414) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 14898659384) (lf 3260675) (lf 3260675))) (node (node (lf 5435957263) (lf 117659421818926) (lf 5435957263) (lf 5435957263)) (node (lf 1531963) (lf 124807857881144) (lf 1531963) (lf 1531963)) (node (lf 108807751456828358694338600) (lf 7010483406417541988374) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 999920076843614278) (lf 3359035) (lf 3359035))) (node (node (lf 14698111123) (lf 15301640270) (lf 14698111123) (lf 14698111123)) (node (lf 127008023044291) (lf 138003609256028) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449731119) (lf 122056125906970) (lf 7449731119) (lf 7449731119)) (lf 3457393)) (node (node (lf 11745435815) (lf 1022398488803180558) (lf 11745435815) (lf 11745435815)) (node (lf 1728595) (lf 7305586271203111387150) (lf 1728595) (lf 1728595)) (node (lf 136355885383860) (lf 1153049058693939232) (lf 136355885383860) (lf 136355885383860)) (lf 1026919680013271092))) (node (node (node (lf 1106053) (lf 98962489376812) (lf 1106053) (lf 1106053)) (node (lf 11879702673) (lf 1022425977802244128) (lf 11879702673) (lf 11879702673)) (node (lf 1585320401054597152) (lf 8117288049742616723476) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162383) (lf 140753058463800) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 8412553066105004310580) (lf 14027202705) (lf 14027202705)) (node (lf 4094124077) (lf 124808529051708) (lf 4094124077) (lf 4094124077)) (node (lf 9150666052579048063144) (lf 7969786155846221561878) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227975) (lf 140752388325468) (lf 3227975) (lf 3227975))) (node (node (lf 120957017735316) (lf 131956025983066) (lf 120957017735316) (lf 120957017735316)) (node (lf 7047159881) (lf 6051198665889813790732) (lf 7047159881) (lf 7047159881)) (node (lf 132507057856689) (lf 1153042461221421082) (lf 132507057856689) (lf 132507057856689)) (lf 3506557)) (node (node (lf 7046832169) (lf 122055320952846) (lf 7046832169) (lf 7046832169)) (node (lf 122610110881991) (lf 720654009731645454) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023639) (lf 999903581887250468) (lf 2023639) (lf 2023639)) (lf 1144016568389681159)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1106016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 138003608666132) (lf 33538124898341) (lf 33538124898341)) (node (lf 12691900403601495359512) (lf 140747018272782) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 999913477626265638) (lf 2056379) (lf 2056379))) (node (node (lf 9597722763) (lf 15301640236) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 124809469263908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003074085041039229124) (lf 122055723286548) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227941) (lf 140752253059132) (lf 3227941) (lf 3227941))) (node (node (lf 12147957909) (lf 9150611980239078457396) (lf 12147957909) (lf 12147957909)) (node (lf 17248542881) (lf 1022431477776384068) (lf 17248542881) (lf 17248542881)) (node (lf 2056431) (lf 8560145016600784257046) (lf 2056431) (lf 2056431)) (lf 3473755)) (node (node (lf 1297089471455625232) (lf 9371981942711529554020) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14832771269) (lf 792710504258076684) (lf 14832771269) (lf 14832771269)) (node (lf 974899) (lf 972865486348320800) (lf 974899) (lf 974899)) (lf 9060483116))) (node (node (node (lf 106501) (lf 1026940570734198874) (lf 106501) (lf 106501)) (node (lf 91277957880799342247591950) (lf 124809469149206) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1558295504352788506) (lf 999907978457432078) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9445881521099734106334) (lf 1153029268558086192) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3154255887) (lf 8412526041208705155118) (lf 3154255887) (lf 3154255887)) (node (lf 16577257623) (lf 124806381404208) (lf 16577257623) (lf 16577257623)) (node (lf 9076870068535266394278) (lf 5903651740395191353366) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211569) (lf 1153042463637340222) (lf 3211569) (lf 3211569))) (node (node (lf 5972959257) (lf 136351925076026) (lf 5972959257) (lf 5972959257)) (node (lf 1459205866317692932) (lf 1022438075651555408) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16175177957) (lf 720660606801412122) (lf 16175177957) (lf 16175177957)) (lf 3457383)) (node (node (lf 88255274378863047984037892) (lf 1022421578413490188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920481182758551566) (lf 1153049057351761932) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1728691) (lf 999913477223612448) (lf 1728691) (lf 1728691)) (lf 1026916381478387758))) (node (node (node (lf 1630343) (lf 1144040758115811430) (lf 1630343) (lf 1630343)) (node (lf 7010555477762724118670) (lf 138003608715290) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 139652943790294) (lf 675621311992741908) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178761) (lf 122058541875256) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 131953073193006) (lf 3288604689) (lf 3288604689)) (node (lf 11584834534455803985946) (lf 15235530808) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 128108608659657) (lf 999887088273063958) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522875) (lf 8560262142076933308496) (lf 3522875) (lf 3522875))) (node (node (lf 981886983751221386) (lf 131948912312398) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1035945575462789254) (lf 127558584352872) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 17114718439) (lf 122056125939738) (lf 17114718439) (lf 17114718439)) (lf 3375481)) (node (node (lf 15503515811) (lf 1022407284896333838) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 999881590177972238) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 7010555471708161441828) (lf 8523800679) (lf 8523800679)) (lf 1080962874132037637))) (node (node (node (lf 1646727) (lf 1144013269854748716) (lf 1646727) (lf 1646727)) (node (lf 1080961229026295952) (lf 1022438072430329888) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 811043) (lf 7010501419716539875348) (lf 811043) (lf 811043)) (node (lf 3227925) (lf 122058541875260) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 1026919677798498356) (lf 1812127763) (lf 1812127763)) (node (lf 4228341807) (lf 124809334456380) (lf 4228341807) (lf 4228341807)) (node (lf 9150666052578913616040) (lf 855766396733685782) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440975)) (node (node (lf 2214813719) (lf 15435874400) (lf 2214813719) (lf 2214813719)) (node (lf 15638012103) (lf 7010438364923710062604) (lf 15638012103) (lf 15638012103)) (node (lf 141303419314385) (lf 738678303577374752) (lf 141303419314385) (lf 141303419314385)) (lf 3408255)) (node (node (lf 15637749927) (lf 140752723230734) (lf 15637749927) (lf 15637749927)) (node (lf 119311441649815) (lf 8117288046444081840142) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 999917875538624548) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 119855827861582)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 1022401787874983958) (lf 59926672416781) (lf 59926672416781)) (node (lf 136903762043033) (lf 990869989521588238) (lf 136903762043033) (lf 136903762043033)) (node (lf 208914457788476) (lf 140752387883046) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 11476787339) (lf 17046683692) (lf 11476787339) (lf 11476787339)) (node (lf 99517749035156) (lf 140754334023716) (lf 99517749035156) (lf 99517749035156)) (node (lf 9003074083391570215076) (lf 999906879348441108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211559) (lf 999906882167013438) (lf 3211559) (lf 3211559))) (node (node (lf 14429659287) (lf 9150666023434607001652) (lf 14429659287) (lf 14429659287)) (node (lf 17181425824) (lf 138003609059396) (lf 17181425824) (lf 17181425824)) (node (lf 1859755) (lf 999907978994302998) (lf 1859755) (lf 1859755)) (lf 3318163)) (node (node (lf 2617548835) (lf 1022395190134030348) (lf 2617548835) (lf 2617548835)) (node (lf 14832771213) (lf 140746884055052) (lf 14832771213) (lf 14832771213)) (node (lf 2056437) (lf 7674701306558673305632) (lf 2056437) (lf 2056437)) (lf 126450682658823))) (node (node (node (lf 1155205) (lf 125353251864672) (lf 1155205) (lf 1155205)) (node (lf 105015240155307) (lf 140754333909014) (lf 105015240155307) (lf 105015240155307)) (node (lf 122610245066907) (lf 999913476015652878) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358969585) (lf 999917876343930928) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 783705509597364358) (lf 102266258800686) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135251876954262) (lf 1022435874480783408) (lf 135251876954262) (lf 135251876954262)) (node (lf 62129454243941) (lf 7674539171474529533974) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 999917877686108228) (lf 3424565) (lf 3424565))) (node (node (lf 14563877015) (lf 8855464078357723643962) (lf 14563877015) (lf 14563877015)) (node (lf 15369576645) (lf 140752723771472) (lf 15369576645) (lf 15369576645)) (node (lf 7584211047) (lf 999887088541499418) (lf 7584211047) (lf 7584211047)) (lf 3342697)) (node (node (lf 1026913085091496068) (lf 1022435872064864268) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62128917192783) (lf 8559955861018387841038) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121131109) (lf 999917875270189088) (lf 8121131109) (lf 8121131109)) (lf 1144009971790233646))) (node (node (node (lf 335879) (lf 837765192095219756) (lf 335879) (lf 335879)) (node (lf 8781505959783715618958) (lf 1022407286104293408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 17047478486) (lf 999883789603913748) (lf 17047478486) (lf 17047478486)) (node (lf 3293449) (lf 140751447654456) (lf 3293449) (lf 3293449))) (node (node (lf 10805715087) (lf 8855464071760653877294) (lf 10805715087) (lf 10805715087)) (node (lf 105015911211163) (lf 17181925432) (lf 105015911211163) (lf 105015911211163)) (node (lf 136905372803301) (lf 999889287296352278) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 1153042464845299792) (lf 3178821) (lf 3178821))) (node (node (lf 10403094669) (lf 14362083414) (lf 10403094669) (lf 10403094669)) (node (lf 5436416071) (lf 140753059471464) (lf 5436416071) (lf 5436416071)) (node (lf 62129454063665) (lf 999903581216161818) (lf 62129454063665) (lf 62129454063665)) (lf 3473785)) (node (node (lf 2751782949) (lf 78071969841166) (lf 2751782949) (lf 2751782949)) (node (lf 1761367) (lf 6493947546356924235790) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 855774093315080228) (lf 16712130791) (lf 16712130791)) (lf 102263641718842))) (node (node (node (lf 1646725) (lf 1080966172666970156) (lf 1646725) (lf 1646725)) (node (lf 12148170915) (lf 1044959918857977888) (lf 12148170915) (lf 12148170915)) (node (lf 1859747) (lf 792714902036152340) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 140750642249788) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 1144013269854961716) (lf 14161191059) (lf 14161191059)) (node (lf 1564859) (lf 127550328954940) (lf 1564859) (lf 1564859)) (node (lf 909411) (lf 882787994900594710) (lf 909411) (lf 909411)) (lf 3244369)) (node (node (lf 4228128791) (lf 126459138850916) (lf 4228128791) (lf 4228128791)) (node (lf 14564335817) (lf 6051252709085342334988) (lf 14564335817) (lf 14564335817)) (node (lf 9445818464107210014928) (lf 1153011675298037792) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 95666437472300)) (node (node (lf 1044931881915957412) (lf 1022405086275698708) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 122609976533143) (lf 999889286759481358) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956283625) (lf 792724797640802342) (lf 141303956283625) (lf 141303956283625)) (lf 126452897726542))))) (node (node (node (node (node (lf 286727) (lf 139646903238734) (lf 286727) (lf 286727)) (node (lf 11745452195) (lf 81370504724500) (lf 11745452195) (lf 11745452195)) (node (lf 9076770979996205891734) (lf 792711603501269006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315284712) (lf 140748628885542) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1646745) (lf 125351037091884) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 90166597746724) (lf 12550824099) (lf 12550824099)) (node (lf 107598678076771388835266596) (lf 855765297222058004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 122059749982268) (lf 3490079) (lf 3490079))) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (node (lf 17114325167) (lf 1022424880303865918) (lf 17114325167) (lf 17114325167)) (node (lf 13355938164704931299370) (lf 122055857504278) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3211609)) (node (node (lf 4228046863) (lf 136354877866086) (lf 4228046863) (lf 4228046863)) (node (lf 1663171) (lf 999887087601975308) (lf 1663171) (lf 1663171)) (node (lf 9445818463007429755056) (lf 87964957212704) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 8926117932))) (node (node (node (lf 1204363) (lf 16643981319) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 82470016352278) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1117012018962432152) (lf 7969849201842958352398) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 210015244697662) (lf 140749299974192) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1155085) (lf 1080990361923141676) (lf 1155085) (lf 1155085)) (node (lf 134152566636692) (lf 1022425978204897318) (lf 134152566636692) (lf 134152566636692)) (node (lf 108203214782563297027211302) (lf 999917874464882708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457325) (lf 999913479236878398) (lf 3457325) (lf 3457325))) (node (node (lf 2214797335) (lf 1144016568389845050) (lf 2214797335) (lf 2214797335)) (node (lf 13356277955) (lf 1022438074980466758) (lf 13356277955) (lf 13356277955)) (node (lf 1941613) (lf 8560262110191096102934) (lf 1941613) (lf 1941613)) (lf 3375461)) (node (node (lf 12013887651) (lf 1130491476795719692) (lf 12013887651) (lf 12013887651)) (node (lf 1062963874826322060) (lf 1153025967607234572) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2023651) (lf 1153025968949411872) (lf 2023651) (lf 2023651)) (lf 139646903238700))) (node (node (node (lf 122887) (lf 1035953265466703879) (lf 122887) (lf 122887)) (node (lf 105015240155279) (lf 84669039607834) (lf 105015240155279) (lf 105015240155279)) (node (lf 9224362949183415074970) (lf 999920073085517838) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 104457765879864) (lf 3162371) (lf 3162371))) (node (node (lf 1140973581) (lf 95663954706478) (lf 1140973581) (lf 1140973581)) (node (lf 1405189058262892584) (lf 6644269112) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 66527500754985) (lf 1153006177068728342) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277113) (lf 999917877820325958) (lf 3277113) (lf 3277113))) (node (node (lf 1269787) (lf 14362001486) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 140752723837016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 7010555466210603302938) (lf 7449927759) (lf 7449927759)) (lf 3375473)) (node (node (lf 10846892702916925472774) (lf 1044959917515800588) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16174948553) (lf 675618013189423118) (lf 16174948553) (lf 16174948553)) (node (lf 16712114405) (lf 1153042461624074272) (lf 16712114405) (lf 16712114405)) (lf 12080021511))) (node (node (node (lf 598041) (lf 98961281417260) (lf 598041) (lf 598041)) (node (lf 11216124826914795094032) (lf 124805307662368) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1585320401323098192) (lf 7010483405318030360596) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260685) (lf 140752253059128) (lf 3260685) (lf 3260685))) (node (node (lf 14026940557) (lf 102266661453876) (lf 14026940557) (lf 14026940557)) (node (lf 9224227823600260169882) (lf 108858295500860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803273) (lf 792716001547780118) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 8560280160873489334360) (lf 3342661) (lf 3342661))) (node (node (lf 14832377997) (lf 14630518874) (lf 14832377997) (lf 14832377997)) (node (lf 7047028805) (lf 999877191997177868) (lf 7047028805) (lf 7047028805)) (node (lf 141303419363537) (lf 1153035864151556122) (lf 141303419363537) (lf 141303419363537)) (lf 3416479)) (node (node (lf 3825541157) (lf 1022431474152505358) (lf 3825541157) (lf 3825541157)) (node (lf 122610110882003) (lf 8559982882616152113166) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089207) (lf 990882084149493796) (lf 2089207) (lf 2089207)) (lf 1026922978682372154)))) (node (node (node (node (lf 548875) (lf 14630838362) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 1022431474555158548) (lf 12550758539) (lf 12550758539)) (node (lf 66526963769431) (lf 1153018271159943182) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410180968664) (lf 1153025969352065062) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1006739467) (lf 14362001452) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 1022431475628900388) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705812644005) (lf 855765297222090772) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277089) (lf 1044953867785797692) (lf 3277089) (lf 3277089))) (node (node (lf 10182836929063844724740) (lf 1035926877187604532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 17114325167) (lf 138003609010238) (lf 17114325167) (lf 17114325167)) (node (lf 1941707) (lf 7969849206241004863510) (lf 1941707) (lf 1941707)) (lf 3342681)) (node (node (lf 1318945) (lf 139654620758136) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 1153011673955860492) (lf 14698504331) (lf 14698504331)) (node (lf 958515) (lf 140748226232352) (lf 958515) (lf 958515)) (lf 360455))) (node (node (node (lf 1597587) (lf 17046757502) (lf 1597587) (lf 1597587)) (node (lf 34637904994319) (lf 1022425977131155478) (lf 34637904994319) (lf 34637904994319)) (node (lf 1558296054712647706) (lf 1153025967741452302) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 141304358887647) (lf 140749300006960) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1155211) (lf 6862999539014284247086) (lf 1155211) (lf 1155211)) (node (lf 12819161239) (lf 140754334040102) (lf 12819161239) (lf 12819161239)) (node (lf 131407143297191) (lf 1153042460818767892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 1153040264614051902) (lf 3457327) (lf 3457327))) (node (node (lf 3825410069) (lf 125356808634426) (lf 3825410069) (lf 3825410069)) (node (lf 14161600707) (lf 140752723689542) (lf 14161600707) (lf 14161600707)) (node (lf 893029) (lf 1044957169407819798) (lf 893029) (lf 893029)) (lf 3539301)) (node (node (lf 55528357437477) (lf 124803965452300) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535523106831) (lf 1153040261258608652) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056371) (lf 1153029267484344352) (lf 2056371) (lf 2056371)) (lf 95666571952174))) (node (node (node (lf 1171591) (lf 1144039658604183652) (lf 1171591) (lf 1171591)) (node (lf 105015105904783) (lf 1022435873004388378) (lf 105015105904783) (lf 105015105904783)) (node (lf 191321466445914) (lf 1153049057485979662) (lf 191321466445914) (lf 191321466445914)) (node (lf 3416479) (lf 127550328635448) (lf 3416479) (lf 3416479))) (node (node (lf 2214731789) (lf 119858445107246) (lf 2214731789) (lf 2214731789)) (node (lf 34638710399003) (lf 124808529051704) (lf 34638710399003) (lf 34638710399003)) (node (lf 108807751488355205487591464) (lf 7674566193072293806102) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391803) (lf 1044957172629045318) (lf 3391803) (lf 3391803))) (node (node (lf 12550627467) (lf 16107044942) (lf 12550627467) (lf 12550627467)) (node (lf 963880284776317062) (lf 1044959922884509788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175194343) (lf 140747823579162) (lf 16175194343) (lf 16175194343)) (lf 3482023)) (node (node (lf 15503532199) (lf 1022399588314824718) (lf 15503532199) (lf 15503532199)) (node (lf 6107619411) (lf 7674521152677973508110) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1153012775078117412) (lf 8523817079) (lf 8523817079)) (lf 1026919677798285319))) (node (node (node (lf 1187975) (lf 1026919677798285356) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 1022431475360464928) (lf 16174686383) (lf 16174686383)) (node (lf 827491) (lf 999887088138846228) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 891817184522125372) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 8855274923874838855732) (lf 1204243) (lf 1204243)) (node (lf 4094074925) (lf 118753900298300) (lf 4094074925) (lf 4094074925)) (node (lf 8855486620552901755048) (lf 999895884366217238) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 140753059430504) (lf 3293511) (lf 3293511))) (node (node (lf 120957017735308) (lf 136354072559706) (lf 120957017735308) (lf 120957017735308)) (node (lf 13490512069) (lf 666609714691473420) (lf 13490512069) (lf 13490512069)) (node (lf 141303419347153) (lf 1044957169676255258) (lf 141303419347153) (lf 141303419347153)) (lf 3539325)) (node (node (lf 7046897705) (lf 124809469083662) (lf 7046897705) (lf 7046897705)) (node (lf 135804653084887) (lf 7010483402019495477262) (lf 135804653084887) (lf 135804653084887)) (node (lf 2039929) (lf 1153025969217847332) (lf 2039929) (lf 2039929)) (lf 1089614)))) (node (node (node (node (lf 1138821) (lf 15301910628) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 1044959918052671508) (lf 33538393350181) (lf 33538393350181)) (node (lf 103972048137830297584074776) (lf 855761998687207438) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 208914994790492) (lf 1153035864956862502) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10403029131) (lf 15435874348) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025196665124454420) (lf 138003608797220) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003074085041039229092) (lf 140747420958740) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260709) (lf 127558247841852) (lf 3260709) (lf 3260709))) (node (node (lf 810731505810817156) (lf 8855473082258443518004) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17248428193) (lf 1022435875822960708) (lf 17248428193) (lf 17248428193)) (node (lf 1958091) (lf 1153025968278323222) (lf 1958091) (lf 1958091)) (lf 3490139)) (node (node (lf 1319065) (lf 9372063007504822370404) (lf 1319065) (lf 1319065)) (node (lf 15906513093) (lf 7010555458514021908492) (lf 15906513093) (lf 15906513093)) (node (lf 811091) (lf 990879885126238240) (lf 811091) (lf 811091)) (lf 125353251864620))) (node (node (node (lf 172037) (lf 1035947770123173978) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169870) (lf 138003608682518) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610379350227) (lf 1153030365788028942) (lf 122610379350227) (lf 122610379350227)) (node (lf 9445881521099734106302) (lf 999907980739133488) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154239499) (lf 8486313017503677579310) (lf 3154239499) (lf 3154239499)) (node (lf 104465551376534) (lf 1022424879364341808) (lf 104465551376534) (lf 104465551376534)) (node (lf 9076843046387410583718) (lf 6493947550754970746902) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244337) (lf 1044957172092174398) (lf 3244337) (lf 3244337))) (node (node (lf 5973155865) (lf 139650460008506) (lf 5973155865) (lf 5973155865)) (node (lf 11953940559313576148996) (lf 124809469624400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1974509) (lf 7010483408616565243930) (lf 1974509) (lf 1974509)) (lf 3211625)) (node (node (lf 88255274414891845003001860) (lf 1022424876948422668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12322920481182758518798) (lf 5534689832924518449166) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9224480056518695862450) (lf 8560226086891635212320) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035923580733145134))) (node (node (node (lf 57349) (lf 1144046255673950320) (lf 57349) (lf 57349)) (node (lf 8781505959783715651750) (lf 1044959918455324698) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967062742) (lf 7010438369321756573716) (lf 14967062742) (lf 14967062742)) (node (lf 3211529) (lf 140750239547448) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 136351119769646) (lf 5436088337) (lf 5436088337)) (node (lf 11584825526706189451290) (lf 16846143544) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136905372803303) (lf 8560009908611962896406) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309885) (lf 1153040265822011472) (lf 3309885) (lf 3309885))) (node (node (lf 10805797013) (lf 1117019159478976590) (lf 10805797013) (lf 10805797013)) (node (lf 1035945575395639430) (lf 138004280361064) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 140747823611930) (lf 16040911023) (lf 16040911023)) (lf 3408249)) (node (node (lf 15503581351) (lf 1022408384407977998) (lf 15503581351) (lf 15503581351)) (node (lf 14698569923) (lf 8559964868217642598414) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 999895885305741348) (lf 8523800663) (lf 8523800663)) (lf 1080962874132037639))) (node (node (node (lf 1187973) (lf 102259816349740) (lf 1187973) (lf 1187973)) (node (lf 3959857203) (lf 1130524463487221792) (lf 3959857203) (lf 3959857203)) (node (lf 1876195) (lf 8117306064141126238228) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 1044939574134423612) (lf 3277077) (lf 3277077))) (node (node (lf 10134659219) (lf 1035926877187457076) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 14898978876) (lf 69823216705583) (lf 69823216705583)) (node (lf 909421) (lf 122055857471510) (lf 909421) (lf 909421)) (lf 3457359)) (node (node (lf 2214813711) (lf 16107044960) (lf 2214813711) (lf 2214813711)) (node (lf 14027399365) (lf 999881590043754508) (lf 14027399365) (lf 14027399365)) (node (lf 141303419314353) (lf 738678303845810208) (lf 141303419314353) (lf 141303419314353)) (lf 3441023)) (node (node (lf 11879653541) (lf 140754333843470) (lf 11879653541) (lf 11879653541)) (node (lf 135804250415255) (lf 999887087736193038) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956300009) (lf 1153042461892509732) (lf 141303956300009) (lf 141303956300009)) (lf 9060483150)))) (node (node (node (node (lf 1138823) (lf 16107217008) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 1022405086409916438) (lf 33538124849165) (lf 33538124849165)) (node (lf 136354006221000) (lf 122055320633358) (lf 136354006221000) (lf 136354006221000)) (node (lf 1711431637323710524) (lf 1153049059096592422) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 13624270987) (lf 1117012562409111596) (lf 13624270987) (lf 13624270987)) (node (lf 134152566751396) (lf 1022413883576811558) (lf 134152566751396) (lf 134152566751396)) (node (lf 1892455) (lf 1153029266679037972) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 999907981678657598) (lf 3227943) (lf 3227943))) (node (node (lf 14429642899) (lf 12482887738) (lf 14429642899) (lf 14429642899)) (node (lf 140750240481440) (lf 1044959921273897028) (lf 140750240481440) (lf 140750240481440)) (node (lf 2056395) (lf 1153030366324899862) (lf 2056395) (lf 2056395)) (lf 3375457)) (node (node (lf 11208532131) (lf 1022398488668962828) (lf 11208532131) (lf 11208532131)) (node (lf 15906513037) (lf 855760899175579660) (lf 15906513037) (lf 15906513037)) (node (lf 2007267) (lf 7969849211738563002400) (lf 2007267) (lf 2007267)) (lf 126452897726508))) (node (node (node (lf 1220741) (lf 125353386082400) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 1022405086678351898) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610245001371) (lf 1153035863346249742) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067257) (lf 1153040263674527792) (lf 17249067257) (lf 17249067257))) (node (node (lf 79174434898054) (lf 8855274920576303972398) (lf 79174434898054) (lf 79174434898054)) (node (lf 135252682260630) (lf 1022438073504071728) (lf 135252682260630) (lf 135252682260630)) (node (lf 66527500755045) (lf 7969687076654419230742) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 140752388128836) (lf 3473717) (lf 3473717))) (node (node (lf 10805780629) (lf 9150611983537613340730) (lf 10805780629) (lf 10805780629)) (node (lf 1026930679425286276) (lf 1022438076188426328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523751535) (lf 1153009475872096282) (lf 8523751535) (lf 8523751535)) (lf 3359083)) (node (node (lf 8412526037914533249156) (lf 1130522263121756172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192777) (lf 1153002877996924942) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131061) (lf 8560262115688654241824) (lf 8121131061) (lf 8121131061)) (lf 1144009971924451374))) (node (node (node (lf 598023) (lf 11677319212) (lf 598023) (lf 598023)) (node (lf 8781505959233624260750) (lf 1022408385615937568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555800657) (lf 1153006176934510612) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 122060286918712) (lf 3326217) (lf 3326217))) (node (node (lf 11879456911) (lf 9371981913024715604014) (lf 11879456911) (lf 11879456911)) (node (lf 1126004372998078634) (lf 104460248924220) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 132506789388489) (lf 1153011674626949142) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 1044957173300133968) (lf 3195205) (lf 3195205))) (node (node (lf 14832328853) (lf 125358687682646) (lf 14832328853) (lf 14832328853)) (node (lf 5973286983) (lf 5903597691702104670220) (lf 5973286983) (lf 5973286983)) (node (lf 13577312605488510992464) (lf 8560145018799807512602) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3187075)) (node (node (lf 3288670247) (lf 124804099702798) (lf 3288670247) (lf 3288670247)) (node (lf 48934106488855) (lf 7010456380421731205134) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 990882084149461028) (lf 16712130775) (lf 16712130775)) (lf 12483338298))) (node (node (node (lf 1253521) (lf 1116994970222805036) (lf 1253521) (lf 1253521)) (node (lf 12148170899) (lf 140752723378208) (lf 12148170899) (lf 12148170899)) (node (lf 1876069) (lf 792714902304587796) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 122059078811708) (lf 3211543) (lf 3211543))) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (node (lf 12819325103) (lf 127558583386172) (lf 12819325103) (lf 12819325103)) (node (lf 909387) (lf 891795194289553430) (lf 909387) (lf 909387)) (lf 3260753)) (node (node (lf 4228128783) (lf 131956697071716) (lf 4228128783) (lf 4228128783)) (node (lf 15638077641) (lf 7010483400919983849484) (lf 15638077641) (lf 15638077641)) (node (lf 9445818464107210014896) (lf 999890387479085088) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 98964972404780)) (node (node (lf 1400875) (lf 1130491477332590612) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 8560027918612425900046) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283609) (lf 999895885439959078) (lf 141303956283609) (lf 141303956283609)) (lf 131950321729614))))))
set_option maxRecDepth 524288 in
private def p27363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10e40aa46538ca61b32807c03f00820a72790c03f00823c82396c2950d7f1cb43a786bea01b14642c1500b86d23fea355c7730d553fee7fd806aa01301ac7fd80ac9fef0bf415c45518aa218da7f0c54f09692a762a9826f0afd1fa62f08606892b11dc24a479b85020ae224ac5c709ba12523c9c7e9007a010c7f0879b0c22147c7fb85790756112c3c98a9d0f4d1e4e2978613153a1e1c7cb8792953b00f40208a9ca00f1d3c3964a9d958a2a7410c89ca9fef1fa401e80430a3e0e9a7f9c545094519663a9865900d53f667ec806a9fbb1cac3ad87688fd31fa47fb85150b063f7430986110b4a16747eb8ff30c11401612081d88cfb1d7c33e4f3d8c26184479e4ff5889a3e5a3f9c3af07be1fca3f4cfe11fba3fd23e9c7e905d61f4a7fac5a50b3a3fd4304465b8cb601aa801cffd021a400638386738ec219ca79ec4551655198e3318f3d04d13ffe43a82eb11013ff61b284189ff73f9c32b47098e121d4c7fcc68d03293fd61e484e91fea3fde02980510b4a16bc15e4ff58c2618440458ff3883a11545ad4ff18d8a1ada7f7c05100a60b027f6c7530e1119b63af866c9fd7147c1d44fe98df63f9e3b086629fcb050c074808a9fc70bb4175877e8f3716942ce879b09ba181a7eec5a50a2a1674273857d06fa18123f3c0eb01151e6e7f285a50b3a181c27484e7160a1f9c175879a8fcf145430a87e70fca3f747f3808a8f3716bc2ce8fe30f360a827f3c58301d60c823cdc2ed007e1e6c0458fd703320c827f2c5af0b4a18542ce8fe109ba2c143048add02820a8450d828f11da3f8e176886e9fc316942ce86069fbf11344b4483d907a20fc0454fdd8fce1f947eb465b8cb604343a286769ec301ac7b0870a9fb33f6432c4fdb8e123f663a986fc8d2b1d4c34a4fd784e609c40454fd584060bb416a46d585aa1b5421a4fd387a20cbc1a7428985120a1c7c646d58daa1b6c38c4fd18c22178c2aa86368e071d6c38146f98e4a1be27e7c0ed01153f3636d86d48e6b1d3c39a47718ee21b343128fcb8b2a0b427e4cf270ec53f1e2b0826104ad3f160a484309f871d9c3904f7788e23dda7e0c5d50a8a188a7dfc51b0b62111a7c8c34509453e1e3918f869df3037c05f4ef786f6022a172c6151dee0b9477c828705123e427decf6100d53bde30a8523041a083c77b4fbb8d1a1b163a986c49f7302e4626470d8e1a1b2638e86c89f6f12b427847118a7e1c427dac53f0c451d0e2a985828a0f1d0c2834fb38aa218d27d8c55304ad3e3e30a85b5050e0a247c784488c9f193c3b246538ca61d8c30c42e38c2a082417f82e29f5f08242924fad9f1a1492388c7231f0e1c4431186530b121d8c30b4fab8ee61c427c3c431085e13fc7c34fa98a9218a27d3c2fd0c2a0a0417047238ee21dd4329864f0ec61c4c7d346518ca21c8a7b1c06b1ec60b2a7d3c431085e13e42c6861688471854171441f84c20c62204c41f010e108a201c4090b52100a7d2c6171ef23e8e2ea85450c49129e23884a69f4307d40f884969f3f11dc2924f9d88f211f40ec473f8ca61cfc28347178ca21c5a7cdc5330c313e6630a82e49f1718547c54f979f2e185c3b186530e221dc478d4f97870615242c4858d0c463e56791842c9f271d9c3894f91871e3e3e1c680329f1b0e2c1c380329e473c8c3894f8b82960b927c4c7330eed3e1e2c986229f0b11ec23e80329f07185417e82e29f03175c3114f7f8ac23df63b287670e913dee77d87469ef33dc43b84f7585023dd2399c75b0e650b7e28c851505bd3dde1a284a68c5718ac7b682329eeb146428a82fd05bd08ae27d85050ac608ac1da4f738e223dc63b987628d5f1d3c3574f6f840a0bdc11c862b1edb1abc3a787789ed7030c060802700fe04827b4c0f7022d3d9e2f0860a9ecb0b240358f638d8e3d863a2865a9ebf0a142db810305753d7619383509eb7014c255824503b10a9e02081f1033e06fa14ec29d0b460a9a7acc0fd01f616da7abc27b05bd3d562f681209ea709e415d4ef38bd63bca7a8c3e707de16da7a7c107087a0f6a257c479095e14927a6c19f037a06ec2e582a09e97067c0de4f4780aa3d1a7a4c2ed1e093d1e196834e8497092c16e81a504213bc677883551e8b0dbc1b883a29e8707ac1624001801a00040f381b29e8310fc2924f3f8712149279ec7610d693cee1b883ca9e7301541ba808a9e6f058c15246938ec21a4a374c75f0dd13cd630885db1e611b3e16c818d0d0b1b3c3b386849e671b3436986530ca21d8c38b842f0862163427c861e9e63156418386369e5f0bd405c818a9e5b0dfc0454f2b80fe1082794c5df08361002793c7730d993c9678c84669e47193c3ba4ef59dea1122784c46f0b8a14c47844f2184f60a9278fc47709293c762f685b69e0f184c7834f1b8a920e0c311859308593c6677d871e9e2f0cec0194f0d8b8614cc17786189e0b3c3432987631e0a1b3c3278f158eea3c4e31386290b1213dc30c4f0585a6163c7824f118eea3c3e3b386ce9e1b1b343b882d30b2a189a785c27705a13c260d884869e0f0e242234f0585aa13ec30c4f0385023c0630a82de8e83141c3ba87670e813bfe193836f0b8e0cfa77ec14905a93bee3b987709df3111c2da82e49def111c77ac3d707b200ca779c4790aae075c25c4ef1865a0d5a276c5e70c7513ae275808909d9) (q (ReplayFast.packedGroup 6 0x426e04a8032a0eb156483a50998a66185a84bc5dd097142562e18906a11b0bfc84650938b921822848c27b05c1423e39186268ee715343b9508d84123d5a845c0b90a9a08da687c17502f2343a844c5bb1315421e044808508514206840894ea10b0e0c05c854d0769420e3448718a1030e0c7e242df85be18da83fc20d1e013fc67f88268a0fb09ec150507b86020b8283cc3130c7541de692817b188541d6183863aa0e719cc326507180fe10a2837c539067d41b60a9906b871211442234fd99fb20f0a834c52f0b82185a833c09d0185419617f9046a0c73de430c5061834606ea82fc15305c94176193834ea0b715542f184b9096607d427a50599b7236cc1d78bfaa0af1db430b505581fe3d52829c3350db201aa3aac71b0ea90cf629c833d1e3d414604d80bc8eaf193c3ab46a18d421952827c09b018541366e68dc10be2363a825c6550d42099a3b3c7671ddd412632e8334a08f0824780504588a20e8a821c5c90541410608d867d0c9540fe1c48440a07b026c77c503b813602fa81cc4bf1d6d40ae136826b0115402613b82d8a00b03840604ff782ee11aa7f9c3ed084d3e465fd817d17b13dbe0fb81c29ed707ec277442d870610b27a7c6550d4209a27a6c40f0be53bd60fb81ba9de3037c06047738402141a3b3ce6b0be23baa3b0c32706a51d7e0998f648eb700d4804422b8a9a08aa3acc04f20711d4e3098ef48e9f01047a6474d8bb23e423a2c54b1edd1cf602a8ef08e7711c4815460f8bbe183a39cc4711fe51cc602990048e570a047fb472980a23daa392c3e71e9d120e2378482894711c425141b5807206d20dbc039036d06ce01c81b2867300ec19c433580760cd219bc03b066d02a601a80a8815700d405540ad806a02b208dc0490235043e01b810e8177011c05d41c9809607220e5c04b0395071e02581c6822300dc088410d806e04321a3c04d068d0d260268348894b11c4252471d8ece1ca238dc7730e6100563a280148dc71d1437146978e8a1a5a333c7450ccd1bfe3a287388d731d1435c46ed8e8a1bfa324c7530c911b863a986e08d3f1d4c34f46818ea61a0233ac7530ce91b6e3a986ec8d531b6c35446898db61a22343c7250d0d141e3a785068e271d3c3a6470f8eb61d6235ec75b0d791b9e3ad872a8db31b6437347018db21cf2379c6d90e1d1bc636c87008dbf1b6437846d78e3a1cea35dc71d0dad1a8638e86ba8d371c7435046998e3a1a6216ac76105a9197e3b0871a8cbb1d8436f43858ebe0e12323c75f0c8d195e3af869a870b1bcc1c2406b8cbe01aa32ac65d00d5193632b806a8c97195403540158c9a0052324c64b00290b56324801485a70be40a482d30b320b5428285950a0218943ba87670e2610d2242c46f0909121e2378486865b01541965027809e409a69dc47b1a754076308901c8aa318442a84ef9809e3be27f0c4791fc13f4e02a8fd29f6718447d94f5580a23d527adc1f31eb53e8623b8fa09ed300fc7b44f5d80aa3d727abc6151ead3d2e0f88f4a849702841254f318c223cc20ecc05303b10d4e02a835286af01541ab435180aa0d421a7c055069d0d5602a83548c73184431c46378c2218da31ac6110c6918ee308863a89db184427641bd808206f2222c6130889110e309844285cf185417344498c261122220c6130881111e3098446835311f40d4433188f60cc2061c04f018512e623c84b88243014409040c1809e030205ec04f017902fe02780be822f00fc08b449788ee125a24dc477093512de23c84b6896b11e425a44b388f212ca0ddc0410375070e02081c2837f01040df41c18082070219fc043067d0b8630a82e0893311dc24c449d88ee1272814c04f20513efe3098fbe9f3b014c7ce4f358c7e3cd277fc0431dfd2e3e10d8217171d191e3238014a07302f404e9037813e14926a2cd451b0205dc6025035989e05dc6b9503386a611ec19785b6a0631474107820d0b6e40be1e983d5006540b66cd8e8908ca3a42801c1310076400a815c545094940a60709026865b0cb41a85027813e02fa11ec23d04760ae2812c53103620882811c0550805183e08e82bc8c1b18342cd860ea03718040a24d3b86e60de419847eb827a18223f2c5e109d2181a3e6cc2b1d4e0ebc74f47a99a76334c0c08bf480db01b43cbc26f0eff0c0c18d44959df61c9a036c03f00820a743c9806d0086125480d877f203a1e5c3d487cd0f821f6429785c10f6b08147e147978f261dfc80e806d2036010c24a85c30f2e14cc3f587b50fca213c1008fc385ee40923f5c79300da406c3bf8797036240743f587ab0f7a0be481147eb8f2640747e182f505f61faa7e1c041036237ba3cbc7970ef91d967e187648f2f01b43cb82f50f051dfe036877f20373f8c3e082ef0f051dfe179806d008612543bf853320361ea43e687c10402170418287d9204b152c3b8501f825e3d923bfc77f05e61e5e03685c3008612543be87830f2e3c2c297865280db01b403d801b00fa007480f5023808237ba810c5c10a5e186280fc5e105020bf47fb82bb1f3a076426b854f0c1a12cc1fa834ea03b176c2a846a78e9e1a9a80dc03f008240666f58c9705223942785c2051e15405e1308232a02b135c7b8c54f0afd1dc630c8f710ee11bde3a786f6a027006400b843f02a9404601f803d0032005c0b9816b0d9b) (ReplayFast.packedGroup 6 0x14fc2e78624896301242588bd89ec33d84209470d85921c3420a48598caa1b247a148278a12144412d44b1809a30dc2588c1510b2172477f8c451f6e0dd44134fb78b9617240258c05009a30dc7db88269dff04f41fa8373084921660258c05182a12c40268c371ed22efc8b78c45027a0fd41b984251dfe171c3008c33054e2164627516f9ed22efc60a84b1009630143e3829118020a9c24785c7104f313c2f888268dc71b8c19a4fb783ea3eda8b6c327067d43ae371870a90b3300414884810f9d12c60258c05009a30dc4fb84b1027a0fd41b9842500a20ad41568607095a40ca1ffc3fb07fe16da258c04b180a013461b89f713ea12c41fd83ff21d51eee339810e896331140258c05009a30dc8b684ad0962313c15781d7185e3f4460a85f10f760bec42c516d809630140268c3713ee27d415a82ad0b6e18161978356896312b42588604a2d73d548754f6982723da28b4c19f0375459e14085eb057541fe143907ea2cb12740fc8f1ea27b16f489e45fd8bba17f42db5163974237a410c8e2ca2c3039407683a6a2bf0c742bd831885cb054c22882e4a2bb0374828515b8ae615ac2924f8f8b6a3e3a3a9c523041a083c3a94587a0c6188a2c2c5870a1216123a6c4710e992fb60c38beca2b304ec0904f738c2e3dcc2164ff78c7e18da1dac3bd07061504295844d0c2e1dac3b1876d0dee3eac32883b51fee10c28abc4530c75455638d87629f1f11241c78f8e9ff319647fc51538bc223e28a8c4c90be523e630a88f8a29f076415c475581a209940548fe70d69128e2f9875509454536268854f0af9452e0fc81c2a293134c30551478c22179c8a2c2790b6d450e10182d0a28312ec1308560a27f17ac2db4f7b8a7e173c2648f7b0c491c7638e8748a27b1324241513b8abe117c2f951398d521d4289bc27f02260a8289ac5a90c1544ce2f08f52a263170c1758618a25f054c896c3d120d5428e30a90a29ef73dec2af512b91261134448512989d201b404551278c0217ec2db5125852206ca891c103020216da890c55704ad447e889864aa1df04f487750978a12145c1d343ad89de425c27a43a5875a143c1d2511d821e446e16291198d9219e288bc35b064604348808334a22b12840e451138cae071c11480bc895312a41a851118a22148c1d4510f809a012468e510d8aaa18ea885c4651dd519ae19a86d90cd544261b3875aa20f039c1e551058a12145c1d451039136103c44751018db219ea87fc55d1ddd43f6044808107953dfe2958f7ea1f70d8432c50f984f2432287bc5eb0aae075c25a42bf87260e7c29242b7857e16ac15b50f589120cfa879c1050b6d43c6078810c853707e40168f59053643b624781be87e70fcc82e469980ca01a41ac90ec8cd3019c032806903661a6433c866921cf043c00580a8801b019c032800d0022439a877c3f5024143b619f847f036a1a5433280aca1d70ab42db50e98cca02a2873c0a921cb42cc08650e389220cfa870c0f30219437e1fe834ea1bb002c05546918396195c34850db8d3219e286cc19d03951d86193876109a60cfa86bc5e50c6d435604780baa1a73f9c05550d1812a036c05f50cf8b66169c15e50cd9e220b42865c1f7037d3dfe7bf8616a193178415c508f889a423a863c19d036e072c23f849f09e13bde0218ef6a18b25d4226896aa187152c1028770a1830da459d4aab964a2aac2508b448e7317547d18f890e711d861b78760a17f06740d950bd942e0a4c54c4fa58b823e9285dc043007a0e9a85cc6291e3211aa85bc0dd018119fe08786730cfd42d62a5862497df06045f7418988a206227f7c281057506260c4896c9f3f0a041858f9f1fdd41ee140907aa167199c33b50af9f7a42ba858c5cf0c4d42be3858414a15b2584207898aa15740c478050a98bc2424a852c28120c942260eb82c0a10b03fc09050838402422a808c6290c4e13dc2c486169fdf179c18586369f3f14641734efd840a3bf247cc2810b6d18ae2a5862a91bb0a0417e8f00917f06c42e284848b2b0bec31342d985f218a431385010b2a0b62439c2fb10e522e61758f0a90e7152c31447d784f2410a2fec5fd09651f5617e831c831310ac0c4845a8e33179c7984689850607620c6c279053d062645f86330c5e42942f386110c7e4224215844b2106115c38a87190e2e1abc37b86890eda185c30d84fb09ee13e42978533210a21f4175818910e60aec15c811f039a06340b2874f0539063615c81d11fde149c80883191f1a08f47cf88a283130bac0c487d70faa23e445c82f50319062615d82b902320fe40e2818911ba11dc119c5cb0b6d06260a482f504660624130818f0631421684487170eda185c299861b04f221f41758872917f429445f418d840a05241c1854d0172421479783b92116063411c80d706ba077c13481270d41429e0a482d6917f112c2f3830521063cc445f831d06360ae484ac19903e609d2841d095210522fe2f383051e6222fc84ac149126522fe38b876d04f2425422588bf0c36358445c82f5126522fe0ad831c917322fc17588b8a14b0a0418582df089618fc17081472106422438b876d0c2e14cc44c42df86160a042f382de914714bc29988a28313062421850a384f640c47ab50a1870615341dc508388620e0c4a74189a106062284fc6171ef2189a84ec5cb1e3d))) (q (q (ReplayFast.packedGroup 6 0x7260d18cff06ba34041ca8d0507322dcc66d83611a1245cc67482192255068e3b08327034634241b692091a05068e3b081a307322dca0d1c359064e1d841cb84a907d232e40d18cdb00ca01a45158a29012202ac332869f1eba127c2568ce1033a0724114929119d24a345e480e10eb13cb60fd8f2c87d34a3c5b991db07d231521f9c0a3014214921f4c359064e1d845148a2b03460fa4681836d1a120e5c25480f919b6015402183910a4a0284019819b040e4a446748219064e068c34c8cda87d303e41938055008605048b683f3069e045c1c8839707d2172c24b85b7095209f49448524a3b7476c684836d1a060c9c3b09209a412341a8edd28f25162dcc3b081a319b60c9c02a804306b228ac51484a923b60e5c29280a10066066c103929119d20864334829119e54a4607681fb0af209d2945c3910ec1476e1ac83270ec212a49478b730346336c0218a2b145200b48ed8391072e14928edc05500ce019494586770cce494c0568bc9043203848ed8ce8a51f0e643b0528d80d20d6411681c9093e0d423b0c3591a020da4681836b1a124a343b08408a51b0da4681925187da341a82ec4290927180c685423384fa00ca0d1c327034634041b590e31a11068e946832700aa010c1ac8a2b14520e5c1ca839122da438c2498d0906da340c1f9905d1eba0fa42db81a3046600cc7ac90f302e108ce5158a2904662f2404e85250aae4012119c08d145228ac684836d1a060fa42db849f16e602cc11980a10a4a12bc2a7855719c243f40d1806700d206ec145829918aa494433286750d3e043c00881c9045a33a407682748467029428c84b5046647f2946c32721c60e64684836b1a014a2e870810d197203bc944c0a100654a1e29b85248fcf04ec3f3522da45a0cd2942c5e50aa13ece31e8fb2a507053c0a58f84a503037c3ac527f8b4216a4304425d86e20d4212ac25d0a32095293ec4d321ed49ee222844707a2117293cc64309ae183293bd06f075149d614082fd057549ce06e903aa4e347948428446a4df0f442298440a4db16a415d526b8b460aea934c3170b01499e2959130a4cb16ec2c3526398863b4c1d78ec6a4c3153c25950f1824a43c292fcf5523ca16da92ec3fd0241496e3208550a4b33f9c91052578be20a44484495f8902257a92ac6d7099943ce08390f2a4a7023c9284b95818e2e52928c0c70155493e29c8496838f06740e3524d80760d8c7de524b86e6022a924c04d1ff1491e36f806aa48b18cc22d52438bfe17e489152418122488a91fc37302860fb4210523da1f648ee33280aaa4733fec9115237804e02fa91ac0e1017d48ce33c86c9059548c60a18428a3f30e048fc522f8bd613c28fcc14323f144fe01681d9050a44fa255c4ab03b2154c279522da1d6104a915c4ad06ea0d42914c37b067d489e1b8834e846709e4119522586f21082911c0d30155488604880aaa43f0304183845ca43b037405f521ba246048290cc2ab056616da80ec63d2039485e1b9834ea42b1a2c0ca521381ee0482908c1f91e71483e2f38638a1f7013487d518985924474361800b23114836097828f1e86446688c8110a417448c8f5520986fa0fb41a75207809a0c8c8295205825a4382901c3f123f548061be813d07e210828ffc037032a1a2c34686730cb2001408650e386f6438a8fec1f122d1196e01b865aa3f704f484251f9807a038c04551f78b76186211fc23f049214928fac0f3222d47ce0798291021d47c60428087095a13ca8f7c375095a0cb28f6c48f054d47ae09e83f10241195632a86c9058947a634d81caa3cf0214044833f005e045a800c10d2002104a8f2c3f902060482795c0831e55478e182845ca3c307740ce81b6a3bf0f2c8eec5370755476e04e823f017947661b7905c9e5b03b479651d7848647560ec80290179474e01d83651f7947464dd846513792c2e58584651611473e04d8f84a39b293c2328a4ca397014402990cea393119456851aba3562a1456482931409279e06489e6a38f0e748d451c58aba29ba8e1c9fd026229c28e0c4c512f946fe06980ac922b0a3c097810e922711dc23c8911122a131448951a9a3522c7c1b18b3aa37b15dc27551bb826a04b450851b98cee04328d1c0db234546de7de85f10d8e0b2a8dac0cf2367024405450cb88ee11f486551b1828210a28d7c0d90196279a8ccc47708f217c48cc491d923a24628d6c293120946ae8d58a09051a28028d5c28f05222a22576caed08ca2bc28d4c36b06ce2c528d3c0cf01ae26ea873c6590c9a199433990e6a34b2cec2328b44a347025405e518b86e6462a8d0ca79166f2cdc2328b40a33f28442328a0ea33b28341ef89f8a00703cc8014f7b8a523dea8cdc981097a261a8ccc919122a247625e891ca32f031c7de5195890229aa8c9c0d51e9d46462d385b108f211ec1a88406a30b2cd453a918514e12cd659a846508c62cfa59acb3508c22cca8c7c47708fa07e40df518d88ee11ec19f46d78dae19528c5c47908f60fb41a951899fce02a28c3cb47167a119453f518588be29ba8c1c4bd23032a6450b829115b145fe23b84791306263425e8988a2fb00f428d804307551a863508264a2f7298c52e829113f945e60f981d8a2ef11dc23c9175810e02142774431870610c28b9c37f0af245c607683caa2df05440a680329f6f) (ReplayFast.packedGroup 6 0x4d329a9c151071e11229a8c1d1255d4d3e2a48622a69b12fc39d534b83de44729a4c545094d107e0ab841e9f870bb410185331f854d1e176912aa68b14cc84f5343a14a41fc0ec534182a63e9a42cc1eb10b14cfe3948c26a67b112c99dc38924dd4ce617a8fd4984f0bd405c8c26a66f115c7ae4efd82923ccc77e533581e64472999c16d02e6025c0aa51d783e6475a955d2ab2612022a998c2f525254cbe868816aa42709e42f3830505724b6408a92131ea5228e4518616a65b167c23b8c13053d4cae2f3830524b53bf617a8efca653114c96252d385064b4a993ce911d3617c4728517d88f611f47df917d22dd4c961e8845308914c8e020803f05494c862ac91578bca455a98fcdc11a5205d46b5531d83e20762463c54b118d3c8e791842c918f15244634faf8aa63eba98dc37908514c662d0840a8e7f11c41c1873ea123054c84853178712114493753158bca114c31c5313988a05ec694531189a21602987c38908a24b7e8358fbf07ae0f6496f8524a17701f4021803d00ee477c85d430d84f60c32823cc291a2205ec6d0430d861a411a986c279022a0a82985c55509654c26021804109394c1e09e840aa60b0e241d443d5823e0f54084530389a243da818c5ed20614c0633a86fca5ff157475b51418232071416041a980520a0c0d481d10342145c95741d383a6450297ec5c90c154bee29c83a6a5f3120419b4f958b8e3e5289ac5a122694bde1b58658a5eb0dac1e048ab914a12f445552f38bba12ca978c5a30b56182a67ec53919f915362a68506a5df014c02a84b89f1f14f47c752ed811207627f4cfe907814bae0cf81d8894b14f426285d109494ba6079810ea5cf1bf43708336a5cb14e424c516586164592971d08906a14b8614181a8a5bf082c1038032a5bb304c87c52db8b92063296cc74f05394b5e1e885b68e7f151c39f52d580620cec7ca52d3850a00ca968c33f074913d6043808509e91c7689e871d0abd4b3e2aa85e309694b3607c8116a59727b428352c9a1a205ba963c09b21a2055407c8172a58b156418784eca58700bc0aa52c1a1e6055279fc5371e7d4afe683817b183d09fe6c6827f19ed3e3e26285608ea71d4c7c78f989e2f172c78b52bd8a52132489e871d0ac14aee284851707454ae61bc833e9a0b150c2b04c1d983a365c0bd8d049e2f14e478f8f17092d49561b59254a56f050408b52b580aa0d34019471b8e361d1a959c13d02414ac60eb9120a11317ac8444995898a2652051c0a3012e0ea2957c2571df2097a956c02b017d4aae7ca808906f64aaa7d0cfa103b14aae0dd8496a2cb3c0c28c84ec9e2f06e478b4f95893a45940dd4f818b9e175c4b143cf9f020f3c7ca52a98e7e1d1a953cdef043e2e9a952c1d705714a8e0eb85eb057145062ab8257228212d2950d04f018602747cc41a9840e07440d4529fa1ee3bcc1ba8fd31e8e111a242c52f0b821212222d02522de110c22283d9253b0e3c019502587ae0e342204fc78402409236ac55721ee075c25d8fc689ff052431486270a0213fc2c986d4a5373c347bc8872a53314242cd8636a52f0bbc10082631e1a409494ac6a90edd418e8318624a52744c47e488b8a28709dc1749142a38313248e050c783ba431a8ffc12d23fd1c3609b870ca253139c89450ab8c2a42aa916c3652459481e1ad92068bfb11e42fe511d825e4472818c615206140ce02a9032a1d70d7c875505d826e41723b0c36d0ec144fe7ce913ea4cb173c932474f83e21d3a674c1fb19d11a7e020869e8d330db434c47e780a21f9a8f9c12f23e512ae0fa84aaa3af037c8eb517d8a1645f2947c12d021944560f19114a24b079c89250ed83f243b2946c139242542fe0ee90bea27b14a489e474d8a8e1d328a6c5352299437e1b890dea1ab031c86a516d83ee06f2451c52b11451cee2ea873a8e6307cc398472b8bc21caa392c32b0e4912c602384b086df0dbc8b6510d86f246327aec5e322191e4e28687929e970dbc7ae4c1380823d2a13fc17b182508ce13f82329f173e341448f8aa00304c48004fb38bb63eca945c38908a21112944c5331125137626e86430b8e1fa2928c0b90a9a0bec31287790d5e1bdc11c85050771493e1c08428a1d704ac19183df066e43ac20a5209a49e0cfa8edc36901b2192a84ec37d084941762f882c89a130124095865899ff06ec84e81bc99fb171c24b4ce98ada09d205dc00f017533861058253206d336e02981d500652dce070903a945703cc098810c8ec307bc3acc1370cb11a7e7a591fd0b960cf234cc1370be21062334c03b0dc219640048334849f037c828419b849e066c67e83651a060d6c67f925108110036006866889273f9c929424f833633f41b38d0906ca124c68141a3a0b613aa0cdc359034633fc1b08d0906be340c0cd8ccb028641720cdc359034633fc1ae8d01072e066c65c8a2b145205dc0bc8bc919f6038481490050796154c127852487d31ae4347419b834633fc1b08d0906ba34041af8d0306b2066c24881f907d112a60a180eb1ded07262ef840a8337068c67f83611a120d74680835f1a060d640cd81c9010a0fa668585750c0613d20e4c1a319fe0d84684835f1a060d6482e419b834633fc1ae8d0106c234240e491730676068c67f835d1a020e645b98cdb008633a410c869903360674670805322dd)) (q (ReplayFast.packedGroup 6 0x253a05bc0b7070a11342d1908d083e0bcc17d82e102a6233a20fc44d211a16848368411119d0e161c280b688230c3c2e785a30b360bf47d3936b11ba071496c81ff083e18aa1c2c30f0b9e12942dc852f20d2427c3b182fb1df64d3c84688c4864b3ac40bf8c46816f0c3c25285a30b3614f43bc87750e6a193c81080b7064a22f418193c105724d34498432585da0c949e0885e864b0bb418784a50b46166c42f889706064d5205bc53d0eea193c252830f204241a4226844b0eee1c3c3bc85cf05f616f420880b7097e24c41768896816f0c3c252853d0ef21ddc38787750c9e4084834844b089a173c17d85bd0822132c25d852f200e1884237897d05da3c8c44c820505f60c3c2e784a5051616e42cd854f1fc212cc0e283410c561d1492880b7016a09a435b86b30d2a0e140098325090d25f62d0859b0fbe24ac49983891e0e11042a78fe102a2053425981d5256a1172208c4a50a5e401c18785cf08de0a2c2dc85a10bea17cc2428483026e10440d581e706660a744be892b126614dc1c48f0702ba0eaa4becf23058a0c9482486c28a7b0c3c2e78fc10c4e21cc17c8931278222f21dbd16f20d50c3e4be90a5076e0c3c252853d20410c3e252830f076e44ee81087630a033c9c77d850092fb0edc18784a520421d8c77d85c910e6235a280c2f90a0114f63b18efb12fa0c3a1dbc3b70b92261c49a43b7876e0c3c25285c90b420b3429e88d710e61dd43279069089a41b44b74f799ef218a2187c5c9061e263a7e5c1610745140631486270a023f2a1f2d14107c9430e22689789ef7166c788c30124b50c3e995830e93031de4439467f81e2049433f492f85f23ea234bc6970d8d0c3e49785c912de0c3c9a08934861f260418785c9094a14bc2dc8f110606235c4c390c29e2317244c0830f0c42191473c898785da226a4c0c30f0b920be417d853d11ad25f67e085c9126221cc9e088c0929b0be47a4492f861e1724252852f12f211347cb895091a711bc1768f110e8f1dac810471b82ba0ea2355c53f0c510c3e18785c912a10c3e2e4898b061e172449a85c912f217242dc83b5277625ba29ed08d12690c3e18783b78b9225e2187c4a50a5e14f42e585c90b72168c2cd898b076a25bc1db88d7061e4ca49528963130e466c3a6871b09690ede1de8541094a172c2e4859b01720bd410286ab09760edc8cd46ab85ea14bc25a87470d56420c44d475d88a2115a29ec5c9131d129625285c90b962602252c5cb094a260c29e89690b9616e4995897f12e60ed44a644a58b96129446982fb0b96173c29e89690eba16e47bd89728a7b172c29e9341125d14f64be85cb0a7a25f40a385a120d525f63ae85cb094a234c2dc82f5112a0bb43298fd48ebb172c9e2453d829225a2252c5cb2786260c187859b0b9216e49e0936b265625f40e2897312fe174429e852b2336455425287330e6a1d2c3ae913aa787172c2dc93c112fa4f0c9e2c53311294f0e846892f0b9e0be42a2908d125e418c17688949e7f154c79f53c18606168c2cd92a4a77f15b429253bd809a012c9a453bb8b4241b231bc3050c6d424684886330b4616840a98f990a4611227d7c5371f5d4ee62a9826f0b014ede3b18efb05f2189a9dac3f10811455629584a522aa185a1e7c383079d4b064bf898b097e26128cdd1c123351b5e46a830d1265133e36b84cea11f0dcc1a950578bbe182a7c3c3050c711c8e1f992c089ef1c8c7c3908f0c521c5c2c484f720ad4ece0138120a76341d48d153af81fe4eb604d8154a757190422d53a9875e348a9d3c1ef1ff14e968688c22a41f0c1490753a3989a05ec69843cf8a920f3a9d0c5d71f694e7e2f086088c47173c311539d897622fa9c9c13101e64e4a7eec4851fba41a2169c2f905a54dd623b9374a65b16cc9964faf8c2a3eba97cc36725f14b5629c92d49e7f184c79f505d83de41727dbc5351f6d4d262ea9348917f14c445f511f8096447a396c531117e06c4396530b8a6e15fa838c12d0cb524362f1930a8df307e414e46b1829224322afc08320e112d62a083bd0abd0ede2aa84b5261607141a08239076e1be4358539b9fba185a9ccc967081e256a9cbc3bd0ac54e5629f855ea623086c3aa4fb78a9e4c427bdc44d213d16f67db87770e1e3dec22f85bc890f06cc24351518a2e0eaa791c54b040a141a788c2030a5a141a2dec5bd22a113fe791938e85a70b4c78884fea72741cc0875391898a1d329c7c5490c494e3628785170afd136607c92b6869713642f4854f069612ca9abd02f1f1a4d5c019508384c6420a9c5c0af07160ea29c4c52104b54e1e29c8f8d00660cec1d150a1817242829c2c38908a249ea9bfc02126fd4d9e2a793668e3b132438e44b9a56a12e29c0c50927014e0e2958616a70344141d5837707954dfe0388116a6fb01fc13a537b82a60b842da906ca6f304f492741d3840e074a9b3c53526cd4dde2e78fb49e170bd4785537588f213ac5ae537398260af235fc1b1117e1afc14b474384de1d0a9b8c52304b54dbe60982b6a6db3c9c393536b84f20ae29b4d1570a2e49ba9b3c4d10afd4d962a986130a6e4c3a9b1c197063d15361c1854c8c73179c22b8638a6c309bc12a535f88a240fa9aec5351e3d4d6e0e882b8a6b316d4969838d08914d5e95a833b06614a76812929d08814d5615c934d838a) (ReplayFast.packedGroup 6 0x427e53e91c514c12c6654984811631426628d850b21230ddc1d4508180164a3a83ed179057141b630483811ed5416e5468b2d09022c4a824c0ff239d41168f58b549bcf0a3c1488de6a07f0df41e5503986fe20327c4c0b72646428a774cfc11f124d2276ecdc71dd2119476e41d5806207541a8503588c6118476b4f1da5a63c72274c4e709d2022a766ced9188e0ebc7664fe19dc23b441d78c4c9fab0f4481f4fc98bbe10a27ddc07100ea10827d9c07100ea3ecc21446238a92188a7d2c07100ea10922f1c5550bc64bba7cfd0351b993dee26b92f29eef01049084f4d8c861fa2791c05100aa102a60bc8010ffe00ca4c2c3df1a6125f602a924a92b3148c28890ba92874c9428b91568cdf165c2a643479fda106205dc06b0cb21b7c33780bb068d0bde176820305ee152c3a648e182ee30aa469cfa31f121cea462c37106a518962eb8624915b163c30c45478bb2151a44bc0af0755194e32982d6886b165c21a480d88f211dc27847719f7606523abd007117d1d363b8874d0b1e43323a6c6250b121dc23a3cfd103b11d1629586188daf07e40de4287850e083417346b7816e0a7a356c3871f5d1a5660b8d9102f633ea348cd0b02f6308a2e9c0b720f9151e2a38f76891b243482d848d0661172e04b80328b9314bc7d245998c264b5a29ec07d06f20df481780af212d132e1828f52894b2fcc0c38cd0894719d4324805b021d0c3e60a8cf902f6363a186c1e504ca1adc34a8659000e06ca11cc19d0d2242fa05bc30d094608e425280b712ee24cc22690690ec63eac84040b7a65602da186c4a3016e0c34995896c861b02dc995853d094602dc18784a50b961724182830d12c2455c22993290aaa2354275898505ea40e2186c59b016e128c18285a30576253c29e830f099612942e485b907ba103c204830d130a4f0499f88d48a7b128c11c80b7265624ca265c0b709464cac4bb44a3894a14bc11c80b7061e16e4264853d09961664251892a8b33132c29e830f094a13242978239089a41a43b587130ba5132e187853d094a132429784cb089a41a43b58713096a1d8c7938fab1f8a141421782ed1105132e26588910a7a0c3c25284c90a5e220c3a28f7d0969132e29e84cb061e1294264852f016e16e417690210ed61da4389870f096a1ab44a49329128d14f62528239125a1b5c83487631f563c9c449820305da10bc4b384510a7910be0a490a70b3210ba39fc2ed11251b5e225853d12ce08e449684a51296150439f453d847224b4265830f094a132405b8389129649bc3a2895d0ed61cd43a693c112e9132e252830f04721b5c265891f0dae129429e9069268e408229ec5b9094a0c3c11c86d709961dac4628713099214bc2a185610a7a098c895453d8a7a220a265c4c90a5e1d1c25a87490c9e41a4810844d09961d2e17688908e8f15044b3892d0e7f0e0c46988928daf0c3c25284c90a5e1b5c39f85410e8a1dac38984b50ac2234413188928e8b0e2418784a50a5e02dc2dc90692042112c176926f1126132425a874b0e1e1ab4447473f861e129426480b70b720e244a5873f0e961d24387864f0d5a41a44a3844b24dd1cfe18784a5099214bc46285430ac2098c44146d7861e1294264852f047202dc2dc892d0947128c2e9c4b5123d128e264874b0e921c3c32786ad20d24cf4494438585da3f547e49020861b174c1a28547094508e611c80b72122054c7cf42398e8a08e405b830d059a16e42d183011eae0b8483f81ff0a22148c107814b070a1b5c46883b511890e16252852f08de16e439f89771132113484c83850ed51cfe2dc873f11260ed4441473f8a860c3c25285b90b4214f4131844b089a4af440a881106661cfc0194745847202dc186830f094a16e42d185a112da203c40688cf0a860c047ab82e120fe1444291820f02962244019853d04c6112c95e83330e7f0e8c1d5833101ce3cea11ccf7b016f02dc44e80b712a61d5c46c8747126e0bb43a2873f12e2114411c473f894a02dc81087630a5e1cfc9e08988847302dc3ab88d9094a08e43a3893705da40843b59007090a06ac970852f0b72120c19987631e4e20bc41585a10b360e24783935f22de051c22e83311faa0ff41798f528eaf129405b852f0e8e24dc17690210ed61d8c793874508de16844a9854d12e21144783814726711d1e05b8745094a16848368971211a1d1c3b59069089a25ea3a3c0b711b216848368971094a14bc237854d12a51d161018201126e423446c46b3926e0bb444e441f883e1d1a356c5d31e99107e237841e896f068410843b7871214dc8224239894a0c3c26480b7131a129418784bf016e262411c80b712e2166c25d854f09660d0425280b712f6113487b906911b21dac37b90a112a508e6252830f097e02dc4c485a120d6051c05b830f094a13242cd84bb076e12cc2a7855711c2256429d84b7038a168405c906d1286081417a82390d5a3c3c7ea88ac876f0c3c25284c9016e26342cd84bb1fc20e242ce8537095e069402a80b70b421acc1a6882b076d1ace2d0845107121174220462b8eae47da2dec3051fa114f6264854304c63dfa251c4bf0945132e495844d1259121e11380d10441107e2988772882304cc0ca8fbb058902de05b8893082202dc496830f094a173c17693b72041104684680b711a20bec20843858a9a)))) (q (q (ReplayFast.packedGroup 6 0x4cfc9a3c5a70b6246060288055080d28b69928b1b07e2278e51691811516282c4f1928f8a36142c947533f807e225c7c253259516282c9468a2d23024c947df815713c54c9622b8b1aa51f058c1d551819516282c0b289e393c629aa84dc04f2135429e1be91b093c72a2c505817502f6292c55b89e2a14303dc7c24f9d81ee47aa583c57509d52ade0279324918b11e423d88c4954b087c10d934695172a94565810b03d6079c55b90cd15152a965838acb025e2a9451680f12782043c85380f100922c54565812f006e11e423d86710cee19f47de835906ba2c4c1a983dd02352a965838b15159604bc01b805123022a9433b8f9d2142278c023864d0d264eec545829123e6043c52580ef002206cc2e5936d136d172e23e847b007a172a850caa50cee0144565812f21422a2c0209049149603cc9cd810ea1432a9433b90a1156e2c1c58a8f9d23020144565812f006e0a448f9810f1496001400890490c9a00f434989b7043206ca850cacb0216433454591f3149642841274f9d81b2035c55b933f14d52a9658390a715492c7e0f982431f392a965838b1523022b2c09780370b4e144c285859f1f7a0134025804716262a944f1928f01120dcc1ba8f9d162e2c7c30582430be22adc2c0855d13154a3e01b8b07162a4604565812f1f7a01349478b12a3030d641b4835d23022c5a583cb07149603cc56593c1164244729e3c09101a202a29e0d39b15952c1e5838a6b0a36142c9e093c382b60eaa9e0cb0702b229aa583cacb160e4e6e1478ae4964311dc23c81db03de07ac58f8ab70af20dfc2774b07a7362c1c9dd93c106262c829e0c10b0b66167c1518a8b156e2b9410b8868a77711dc23e81c10216246a9dbc12f03ce0a44162539b82fe2dcc4f1536d843e2b929aac24720a14d3e149810ea69b11dc23e81bca14f2c5406980d7136e429c5354013a22a12840098348a69303c4092811aa68f2a2c8c18ab6a67f0c5c5905181a3022c4a866c5b30b3e0a8486550a78a36142c85348df91be2b624ccc0c901aa27623bfc5130a1643343bf89990afd1dfe3bf850b153a1d0c99ec1f520711dfe13786430efd4ce625f84bd13154ca6994817502ee273a7bec5611efa1d12585c5a70b3e181c304814109d129a65858a68a65b144c285858301d644a2836c5a708ee11e42cf906d0c0d4ca650f818113a54c9601f847d08f6026c07c8032a64716cc14fc47708fa167c8b6829ea57b4af453650c1a1820db41b58b32a18343045a252d984321d6a96bcb3b09422aa295eca5f094229f2947c47908f60d42937cb1309022a3292dc21b043e2a0a928caed14f942ee28e85b32175492e45f936d228548461c091f783f620328e7ca61042e299a7ffcfff05de0bb447950458896042c0b94ac9934a298410c8a5c8c5718ac2fa4a1d943a27440bd8a3e915707d40ec48a594ba298c1468a6690ab0e0440647d98fb222ac42a85a70b66433418882b890ab22ac42a91cb0b4e14742d9859f208a0aec14f88dd114a47dc48548a58b3e16cc14f847710ea220445287a723560bac29780f702c62a245648ab526623e144d981e7011a1d52822c8ab10aa16cc23b859f05e60c5418182fd053e41142cf85b3053e473c8fbd1ab05de058c5448ab5043226ca8a0c1e703d62a0a866c47908fa09c413781d8915721542d9859f053e450483490cd115621d2866c5b30b4e1f648a0826f04e23e7415c831305e6147446e8855219a167c42a85b3053e473e47982ed1605450628e88dd0b3e21542d9829f08ee0c641798303208a242c866c4771e1a0bbc3b18a891e4e06c48a18940a08b229443a8863110214bc949485588ee11f40e0847708fa45b4866885515fe473c2d9859f0542142c3ec85130afe450407b8ad9158607ac14581ab0b4e11dc7ee8c1305720c5453e80d5082211848228b44a39f147446e847712820bb445251c58b4e167c30585750c1146562bc8320a19b1f642cf84bb1e9a43328c1c47708fa45b28c0c47908f60fd41a9517f8872116a866c477130611e4866514188ee433c8a082a6a2ef3c348988880a19b262425f898ea1774a0c7cc50698b4e16cc23c847d05761cc48674aeda32a29724cacaed14cd237e54c828d15fd22ae7b491aa90ab16cc23b847d0b3e237a3ecc98d239622ac48d89950fb245fc56c8a17025e21548c08a9903ce0b1488e86c301de03cc7f38f8514ae025c04d89c724a627ca42ac47708fa0702427c2772286080c0bc82d68fb311dc23c80410fb2213c8c18854932f0a4488e49959156246c8c791ab1215246e2d9859f0541237e36b829e915722ac23b8982912f146c2858896915726544c685a70b6611e423e8f690576433c866830303b202040428117004e03e405e8997097a22ac48d929711bd265e51c8a57030227ca4cac98d132e265485d49978b3e16cc14f81ab226e472c4cb803f1f0a146c28580af0756112c834876b200e45fc2424997a21a265a7b3c2911521120e9cd8482932f472c2cf8f6722ee265c77b81f925b5455606a8410a2834cb486750cd8b4e16cc15d90cf0606266285dc64526e90a5613b82eb0529429e0b383a2a1472a6c56d8291143126660fa8f9c932f11dc23c8083010213ba4cac479132922ae23b8479115526564ca84c9097a26624cac47708f226544cb50a18b4e16cc12382430571) (q (ReplayFast.packedGroup 6 0x430428d850b0f761c6c38e4889807200d44d447bb82ee02ca38ec04714ae291438e8a4103de00e47b146fd816621bc8608b35136e11dc285847d23764e2c8c6836f00ea02240de8889008e05dc8d586fd124227ea37ec5b30b3e0a8c28589b72716010c7c280ef016621bc94192150f761bf2444c5b30b3e0a8c2d3860b13e627a44ed89cd24ae2752437c0d713cd1bf64e68a0d1412283c1d788e4890726dc8c690d1213102ee4ba84bf12e502ce4db80bb0dfa21bc05984831112058c285851b2122463245bd3ab07952226886804f0086169c28985b308ee142c23e859f231a02241bb938b037a3e1415280ef062e160430591ab045e2b645618a1710db07ac88e47d3812a026c0b8471d949e295c2f88a4489071bf405d89b7072a4434225886f0b4e144c23b850b08fa167c0b38165231a022418b891b0b02182c0df91ab045e2b0c4e38ad915fe2a6410d8483142d08be23c89130e3a4ce42648916816721bc37e80bb016626dc11787d3221a0e544f489cd13e6169c28985b30a16167c18b89df054216044ed860b051e46623e9c22f13e61f4c4f589cd08ee11f418b891b13be27644ed81c1051e275410b886b089a21b23e9c04308f211f423d8fbf22de054c4ef805300aa275c4f284a112361f4a117ca0b045d21be54589b68fe715d41e546fd816626dc23b847b13a648a437e44838b6611dc2cf81ab05220a8c241886e8dfb282c8868a710dfa1fca3adc28b1ed11bf637e8a6f009e010c23e847b0eb6034c4d28095006603dc834475b9112297458f8a5f033a037c37e910d14e22adc53e8a6f06d607a401c804f008611f423d875b134a025401980f7143e04ac88f475b94be012c51f8a7d14de0dac52e81e9007202443ad90d30c991d6e8868a71026e298a37eca7d14de0dac4fe86fd134a034c3ad88b7025e298a45bc88914ba2c7c52f819d009629f40f480390c9a3f9c45b9221147d22de58f8a5f01be026c88f475b94de1bf44d280d313fa29f41b5888914ba07a401c804f0086144c285909f0b022b243d188b72092287c092875a916f1e8c4d289fd147e46cc33288b70cb11bf64fe86fd116f04c445b46fd809e11ec23e8043012a00cc07789fd14de29f44448a5d08ee1bf406c8a61163e297c0ce91a3045245ec08786710cae445447a48f794ba2c7c52f819d01de025406d89fd2226299c338934e8dfb29f44448a5d03d200e4537836b11ee3ef438586590dfa0e848868a7506d611dc23c8a7108be0f148e0841891ef11dc02688f586de29b245bd10d14e11fce5318a7d0b4e167c20685f10c161fca444ca7d14c6282c2d3859f221a29c430585f123061fce289850b213e16044c540bb816629fc4fa80bb16b11c7623c891d122502ee06e80c12076169c05d8f3108b502ee2288fbe816726dc05d87f3136e46341bb84791e9611ec23b92291112022488680b30e3a2cbc1d78b3c8e3b08bc2d385130a16167c30592690a26147423b847908fa0c5c18a891b04b606fc8d589132672245c48c88b7121e0ef42a185290e3923260ef821b045a1d52444cb3b075e2cb23f9c4791e9629b41d78aa4817726dc23c80bb0fe63d2c53647f3936e282c4db8a8b045e1fcc28d85b10a3a16cc23b84790a5e2cb450688c902ce05642238ae91f32221c47a893105da2222443c88705da248a47ac03706d6033402384bd09863f640928131145e2c945258b28919314bc59687f306d6033451647f388f213c67a58b22817726dc2788aa5141602ec117c16302ca1fca05dca8b14162b2c5848a0f006e2cec1b085130166011c28e8477159e07bc09788f51576096c8d7822f0176412c25e88c891eb2b3c5078b3b0086169c2d9847708f2167c8668a8f05460a4447b88f50f864b5c25f81f311f6182c1bc8fe495970c5459e476188ee11e43b0475986be1d62552ca6f14170ddc8c647618af23daa278c9b709e2282c53a8a8b221a29f453880cd008e0e844d28035011e02ac332876114c52a2e23b847b2451282e2788a0b136d29ae59f83df1465187e176861e94170eec1ae80cd141628b62d987f302b614747cc845102ca443423b847d08f646349148089037a28b44fd899f1412280410f8885029221da516c037008e11dc23e81bd145a29244d98af115fe2a2404980ab026207a47fd4a2d8b3e16cc152851d1f3246ac4724a0b8a3a16cc2cf815902ce058c7cc8af514260a8423b847d038228b454944f186820eec1ae80cd008e26dc285844b141613c43f9815902c627ec9c58921231928b614988e591ca0bb44334921808611dc23e847b00ea02241bd8379006606f452b8a4f01de290409881e90cb513c651f84f108960eec3f9c51b0a160ea2278c0430b96287c0ae89fd0776033423e847b14fe13c48b78921089a43c498083c089e311dc23c807500e6014c3f987fd257a180c278492194ce1fd49418a2d1241292e1f884569417112c2d8851b028e111c28e85b3030a282c7cc891f029228b617688849417299c5708315160514be23c8f4a89071704297848293c704ec84245cb80a203fc2e547f394de29c40288055268e287c3f98a6c936f2a2c5058b1b264a0f745168b1713c60ff4589804d06be4cfc0af816502d2292c5728a6b136e04d401a80cf154a46d43328fed0cb2104c2328b1516422b2a99fca8b1416278c07b9325145a) (ReplayFast.packedGroup 6 0x42451489ab139e032c48c8a25147245b45108f3713ad246603080cd019628c43b08a24922317c438648f7957e032c4f5406190de002c199851b0a1601840b483a30e3621bc030816311ee05744dd847d08ee45b4005833302c61d8492885b302ba14747cc8a6708f22c7c4d589e7257a044c49882eb122123de437806102ba1c6c0b185b10a3605a4223847708fa298406589d31356044c0e08a7514ba473c89542a590d20bac43c406190de1c6c0308159054a298406590d113a50a9638d8a6713fa002c19985b308ee11f42cf916d11ee2974152899313a501862d885b30212256c4378061019641a40c08a4280c3002c4d58061139a03c488b891892b721bc01e85b10b6611dc23e847b0b3e256c8b688f7134204244e88f3712be27344ef89d505261f24057803292bf16cc437895b11ee26844e8859f08fa11dc8b68f37001603344dc876112be2d145088a9115e2275e24091ac93730604526495f88fa11dc8b6800b133a23143b089b9140246744af8a169373002c199847713722cb45748a8d24de46b24e8c71b13774ca451f49a188fa11dc8b6800b0666167c38d85b302b227f452e89d314ce0a944c9c293019a2414537876124a123de23e886f08ee45b438d806100c616c42d989ab0212056447b495b8e36256c53089fd01b203c453789e7132629b24adc86f0a3616c42d9816702b2111c08489ab12b626ec4f483df134126ee1ee80cd01962aec55e88c507be2ae24adc0651376268406680cb157626744ad49a193b227944d091ae937716c403285a70682101c4ad80cb139a26e60788992935700f423e847b2135264e03089aa92b72af45018abf01e24004226895a90df1c6c030800b132603444dc89bb133a23148348ab914c228944378165140603c488b499d8b4e16c44ce84069377264c06880d30e3629bc55d8317167926e64c980d313722cf4069871b14de034418b8aba9373264c06880c7018a0df44dc814320d2276402783cb246226ec00b80be9377144c28584e90c8615fa4dcc37d1326034438d80c514c20f2c2bd8a7e936b002c19989a38a36142c1d349a1918a26761b891909327264c4dc89a10e36269400583330a36142c4ce93c3134526760628183030226d44ce89e71376030406c82471359267e1b983509327264c03089a1133e03c44d5d1170015264e38d89a502ca21be00583330f77146c28583aa8e37033c064886f234e26743dd89a116e61c6a3ddc0cf10de1eec8d38761138e03244ce8b1f1356279c4dc84a113a2013c824899293a3002c23b84790082211424089a89327033c43789a310de033c3dd80c9133a469c4c981791369264e123900490df1eec06b80c5132621bc04a89d1149a26640bc8b0893a3002c199851b0a163f2a4c9c47d0f76032423c90d113261cc44f089d70b9605e44e849d793c205f44e74993819243444f789e713ca002c3dd876113e611f423b916d13aa12044eb84a113d227cc2d3847708f2167c30589db0be2264a4f7c7bb20d20df400580c921a2279c4f283230f761d844f9847d08ee45b44ea803d018a014409e808b03e6275c25089ef0dca4be24f7c19d00c647a24f3c47908f609724ccc24701791d861bf87608f771eec86889988a5f076c0f681e90a5d26de23b8479160d24867f38673210202aa48ec0d5032924664f2918b13dd245e8599220921f0d847de48fb848e468a47ac1110ce64852005c9b7221a26dc545800a8a5f11dc23e81bd15050fa606f9354837f101c22b40b3a4b21932005c9b707d206fc00580b30742271a278c0f30cb502ce4db83e9037e002c2d3859f0c1602cc1ca83a1137a26ec4d785f108ca25e20dfc47708fa076c0df81ef03d206f454241bf83b611dc23e8ad903d6079c5618a99264606fa005c4f1016623d44db83e9072a430400580b3019e00d44db847706de4924596400b936e0fa41ca800b09e202cc067803511ea430429792491599002e27880b3019e00d42d3859f0c1623d44db8477001623ec508836f164a43ec332890e801713c405985a70b3e182c47a89b707d20e54860852f001623ee2f889788017002c59244f1816623d44db83e9072a430423b91a511f6467c2788ad100160dbc592400b83de02cc0678035136e013487d8665006a1934339847708fa463404480ab0016043c0de8f6689e302cc4db83e9072a469459b80cf006a23d48608465159e17c40f784f10872245c591804d00d61bcc20a83dd08ad245e29789b689e302cc4db83e9072a033c23c91cd09e2024401a923c91f702cc067803511ea26dc1f4839508ee0dbc0af91cd012202ac33288fb21f62c942328b2291f723ec0f791c8922711dc23c880d238a13ba487c0ab24a602444f48ab7149d23ee0f78ace91bf0144850448386d20f047ed841287d326dc23b847b2452120a132c19507d20992444c35f1ff1120e4db8a0b09051eee06a80cf13591c6e0ba89a28dfb01340258aa6892729ac5934483936e1bf49a6848309251bf6044918c892702cc43788f521822cd44db849313e6276c4ea81ef00723fe4026852f13c9124e37e80b310de23d486087bb0e36124c4448a41051a2922444d0c1016623d443786fd166a1eec249871b008e057446f8889274d124e0238ad9148a2a140f4815d0072193424989ae91eb04d438ec13315a11c6e37e80b310de))) (q (q (ReplayFast.packedGroup 6 0xc5475846d38c2e1a2635f8689062a0ada35fc04f00a2118c35ecc3d02f63482344c055009e36d45fb83af1b6118e622f8db48c57116c02a804f0c563f84776844d0fe918ae22d8055009e3f843fb461780aa013c76645d1855616da2dfc19d12b50a8e05b82a28b7b02dc7b445b9802e3d7c7d644db89b63dc2298c21b278d13e681480c1017e0f2c04e8553250d02ce01a80b289df2e745da85f1175d12be191835b066d126e1b1803b01ae04cc3264487806a031c32544338cb20b363329252852f18e422c4295810602042794227856e1a2415d407d8b9e17544c8407b8b7625ba03cc5bb0b86242203bc0cf244101b601b803516d5010e296820104c60882020c98303621714298827704060ba402088bf0d7e1cb4393872f025e3c9c35482d7090e089c48b90e08083260c29882cd105a45dc01fc2e9040609dc0d885c50a621dac3b48763200e1a9c35e8f271e1208842438295052e0b5c1b381eb025e13c201ec6d31f9a1c5c3b7843309f2187200ec0171e5a181a00dc03b06c6414a00bd00f002d00661188c4e802f01b43e28019007e010400e8079095e3f4403e801b00ee005c3db852b007a1ee42e88cb30c5637ea00dc0410086126c94c8498802f01f400d807b0032007403684af1fa20764118801680fb007403684af1fa21e3400d804300f601f427784f30f5614247ca42319d7608c470f4077803a01b42578fd100f21e343c1803d10a612f4426403d895e01b43c6803c802f006400b8077017a1f1401f804117fe2ef41498c20895f0c14036407980da0c143c68079095e212c036801d0b7a1df44c5803d80ee00f4021807d0f560f2c84b40798f1a12bc425807700fa0f2c03c44af8f1a0074036807b00fa16f42574079808600f43c683a508961f147ee81b10f41007603b807d0f1a01b41e58043007a007484b83a5060a0624276401d8f0e01dc03e878d00da0f2c31f87c5003200f4021801d0f72170c29583a50c2e12ec2dc884d252e1e9200ec06d0f0e14ac3d384c909761f142df807700fa1e341e58079007a0074021807b212e16e441e8783121a0d3c1829157076a20d23d3c7c50b7e1e1c03b807d0f1a0f2c01e8043074a185e22586170ed61c4c25a88108f0f01dc03e878d00da0f2c31f87c5003200f402187ad0ffe200c2e18543074a112c3d38f7f04c61e1a3d3c4bb099216e43fc406d8f8a1e34036807700fa215c40385c310860f2c1de806d0a5600643de8543007a010c1d2844b27061dac38987a70ac51ed62e193828f4f098c3d347b18a564cc23d5c5db1fed1e6e2f3830b0f351e36995806d105518de2f386368f0720e43bec4c9097e21423a6cddb1736087c717406d803201b43d845b98082010c972406d80da1d342dc88730eea193c9c1844b12b223723a6c5b900da14ac3a6877d201e1e343c1477d80321df43a6c06d0a5614fc00c87b50f560bb410182f90e991ed63ef85b98b7217043f788168f1b3f8c3da406d80da1e3240fc54f1ef501b640f806c904b0bb43a6481f816e00643d887ef102e17044e787df9f861f7a036c06d00321f1478687631df620942ca87b080db01b440f45958b9e16524e7c0b71e4101b6321806c903714441d347fb98de328c2328ca680db14dc03647c18ef21c4c9ca45618a7e158200cc7c1201e00643e2878d1e1a1dac3b190071df63f0440d927d21ee4e7440b47c18ff600643e0876b0ec6401c77d8fc1139e206a3fdc0190f821d8c77d8fc1104a00643e087631df6188c4e889d326061fea4e9c82500321f043b18efb0c461fe23e0c78d0a6620942dd90a5201e1f024e8c019104a4ddc31187fe939f0c0c87b81d70bd612ec9b5878d117e1f123e0cf0d0c320bb43e04845809241022c3c5490b0d20e62628844906b20e426488348c5716ec14982910c55273610d8dd68a0b14ac30e442f9f8a141421749bb830233524dccd750526361a4c9cd3717de333200cc0191e6a20aa00cc01910551e8e0998c88803342943d18019002e055403b803d008601f496290130872477c1d247a38f461c623f7c53926111e8e41286411022207c2dd852b0f461dac38987ef0976131487b881a8fdf12d43f747a3807e00f49c1844b02e11e664138742895f01040218539261212642e384f2894717b405b82790b310cb6029804f0a46145c12f4253a4560904256803103b1093692983af1fd107560258047221e338c5ea81d5049a0cb45bb85370a72304c1298cdd1a5e264c67782190f461e644dc84811a420e5c68c432d849a011c8d18bd484a707d41ba84ad09dd0936683804b19c6011c5ea824319de09340ea804b19c6085c66e8539182509360238bd50096338c1218cef0452000c02e875521a22dda0eac04717aa012c671910f146e28d4251808303aa0934129852523de43dc19641d5808e2f5425180810106012c671910f146e0754023906717a907560ea81d9095e027c06144a3808e2f540258ce3221e28dc4dd89cc80af015c0048007000a000c02c8293094643a24dcc9b90aba33ba4e6c0bd005600a404e809f095e4bb41a849bb808e2f540258ce3146e28d467080be9373156c0258ce3008e2f544d0c243132707cc06f827492bf00d4023919692b7449486d91f2923307cc18882b690df07ac8aa40618e36002c2d885b308ee11f42cf886f00c2287c0b1815913f2) (ReplayFast.packedGroup 6 0xd403683f7134e26fc0b18f9d062a2eca2e8cf69016e17424dfc037062a32c41f891e2934f269c18a8caa934f04ec00580f70556058c4df8c2117590fde0368035007627045398b8107ee2e140b48dba87ef03dc01d800b007228a41fb83eb256e02dc4d3816914ee27fc6bc49a7816e00ec00580350072269c4ff8b7c970336ac0b48b8094e7270407b806d007629cc5ff8dad23d636a2539ca7b23d629ca5ffc9c101ee04e401d800b17fe30f459a4bff81ee00ec005803914520fdc1f583f1256e35ec5f7c0b713ff0a642db49c180da00ec005803713fe31a4635813d06f231bc63883f123d6490c213406d806e117c5ff89c1183a31b4036803b006e2fba60ec03b001600d409c8c1d134e2e1c61ec5bd0556497a60ec13900160aac0b48dc314ee30824e0cc1d02c604ec155803b001600d40b28bb1138230862de925e983b00d401b8c1c97ff00d401b80f717fe307660e831516e1307618a8167195d2ffe07b803b006e01b46368bef874231a25f1cbe317de07b40ef8e0497df2f8c6fe81e31c492f8e0f081ef03d638025efce0703be389a5e1cd8d03c235fa391c28f0526377221fc525087e1c8a5ded101095d1aee0f792f685e34ba416786790d760bc24c8c28113212ed665d8d3702f62f7a5c6cb8d030a05e40c18bc2971b264c0bb8175179517461f585d093772dac4dd817517a92dae69e89bb17ed2cee097865a902f079c0f58dda80370d8c00d474d8e9a2e3c40b48ad977e317c0c08c5a85a30bb41018533115a0b4259bc0b708f217ac8a248258406209259ac45f1b790bde29982f6965306840dd4b23826204d409b8c629643009c05e40a18136028412d4b1b806e439a009c6570dd2004a3f9c37f0fe52c5e1b192e707812c562488c129627448c8ac4b0b828610824ddc17713752c26042937c960f1abc84148b190d2098c4584ae982321ea40ba817b17c52b962328d6695c30da420c4ad181be022a566cd8f1cc6119472e4acb8922452a564c05100a60ada55ec05303ea022a55dcf250d5527368b189cd042e087c5cc49cd939a2e3255cd10b1dc11dc60f781330ee20b2a55bc21f154f120444a4aa58106022413a40419216227402089368fb71f449de87da951b330c0bd8be495170224042842090bb0bec42e48af85f622ba535cde51c8e0a446474a4f85f23c1227bc2f9029213da13ec27d0379292e0f58ff88ecb11ac3b2861c948b12f445f48eb992a0a446f4425f8aae082418481d705c64abc04d825e90d721ac17688ea94870dec19fc32b067d265e0798996948303c448a4a31806a03447de478385d61e0a335c66b244528be23b85c70b6d28b601b812d01aa192a514c141244928962ee84d31443171c303493f8ef61db4226901091e324fc47888bf10fd284609b8654941f06e47d04a0d857a1adc505c1f125d5280e1318d0493f70c0480e49f98332065c27449ef9bf637cc2508dce93d7176c30440e581ca09d24f4cf59256d278606881df1ff64f1a4efc28f2239005e00b8b0a91bf005c46f49db802e42ea274c01709d125f600b897c93b3005c78e49d7802e4d5a25cc0170971275600b93868ea7005c3a949d3802e4b4a4e8c0172539273e00b93589333005c96f4991802e40c24c5c01726c9260e00b930e92b7005c95a4959802e3c5a222c01708891f9e00b87e69243005c7c54913802e336a119c0170465215e00b905e85cb005c1724853802e45ba428c0171e59213600b90aa9097005c8174843802e40aa41ec0171fc90a2600b82889073005c7eb4835802e3e32416c0171f0920ae00b8f388067005c019408b802e022a40cc2170471205e5d182191bd520467bc87448aab15642aa81d88e8f1c643a34807802e0df47e748039f22061c0bf8cd88a7b01d429e47ff819e24823acc04d0eb11fe613d8f888feb0dfc489461f8a66187a11cc1dd0471043e092810e8fdf03cc48a47df81be266202bc21f00ad071e0ee81c68997179c26546ad88f61ab21eac28507a91f1605b930c831b02dc0c647c3816e479a3dec0b7226d1ee605b9146854302dc15045cd816e17320eac04903a91ede05b90ec8f5b050430647ab8a2e4e023d3c0b71e6d1e9601d92068cd3005c1c081fb1fc9043e078810e803719a433280ab0006003c00d47a18f0e1e3625690328f1347948b54787816e47b23c2cdcb1d7205fc62647838c9e3c3c13b913109f60b423becd2d189205ec6e3476f82ee2f4a315c5e925dd12569bb84952279185e226880e870b20bc30b862b071249ec0a9814707091cbe0bf8187199d0e1640c8791070a1f8235fc0f1024a445a344c59b0b42101a1c2c2f90709185e34486170f861afc3ba864f1e1a1e2235fc05510e63f043fe8ef30f5d185e34488150c56185c3e486bf08be1cbc0388055009e01d422e842124c51afe30b881500aa013c028876f08ba3f8435f8c3d1b6a34840c383151d4d1dbe31586890f921cbe1e88f070e5e051c17c82eb1e091cbe78381530fc1185e344862b0c2e11743e483d1009e014429c93051e0e054c0ac8c1d05de0bac3c246898fe22054315805500a6013c028872f08ba185c3448fe08e5f11dc25146d387be498a0e4c05500a20f440e4462b88b618ac36988148e5b34741d78d208e4f05fc0be8bd48da7014c02886d3009e01443fa844d188e34ac0bd81871b86)) (q (ReplayFast.packedGroup 6 0x359c0c08d229b53091c7784ca58e32348262dc74705712ba66418cb30aba329255ac177185d1ea662d87a917d205ec66347a982ee05d45ec476f956a2ba43b787a89b0f060c6124d7982fa05fc5e44cd399a6061c5fa4b35966a312a6bbc3a500560e2c93b49a3903605a44d1481b8a16146c1d1427d84fa0a82144c2e10512206c211427d84fa0a7265ac5b30b6232d26bac2330541347631f840899833194149828f1ba12df60248b7c956b2ba46604a83956a2a0c68e4d49a04a2e322aac19f0aa9347667781751a912fe65fc8d1d1ba207a47124d6583f62b425e0c1331ec52ede5db8bc09a5f0dcc1aa4c7f9a0230640c38e7098cb374c710829118fd21c6176887098c70c2c7f74c6185d621fa4dcc9b918c2318c1468c6499d7170c3a24c5182fa05ec6124b7d809a2df25e0cbc118a204a46314cd78a124542454c4c911512fe668e8cea96db00dc01c803516d92e3601592c2956b35bc0ba8d2e950715745c649ad801626b455a8ac3156e2a0a5dacbf9176a335a6adc15d132534d61b98ff2976b061c6d24993976a264a690c5e7044d32d6084882c97b7060c69a4b8d9aca05d4690472f979e1cbc686499393262e345ed8187196934de0ba817d1ab9099606a8264976f04b45db4bd7979e15745eb4d1d83da07940f58be31bc134160238d04801f00ec32c86650156003c8294d05811e00d432c866d0cca098c0544ceb99d62f8e0ed916917c533ae0f381ef1bb1338e10b889499b707ac610c28f184119b6243866d21a9333e34981b69823014c0f9808a937326e414782911aed2f1e608817d178d32ee82185ab212532de65d8d47030e32da65fcc0f1a9606046784cbb830a06046754ca3900630bc6d3817b1a2d323e09781311cc526fe0f789be8f472c8c3d14c89997e05f46ad4c6d805200b40aa4c6983c2195254bc0d7152d2f06097812d024a3322568c04f15a12ed65c68bb502fe05f45e04b8383320f2a5b2c199207d2d7e5b28b5f1705315e62b8bf096bf034c0668b5e97072e0c0638bf096cb033c06b80c916c9004e1b0801298b734fc5fd818119b1315e3978d9c981b05ec6064c53987e05ec6914bb78266049c6294a97819230fa50aca1518e116b654b85ad176d30f629585bb1ef9256e4ad83308ecb11343b24bb99ace2ee46dc49ff8642050c4ff4c21825e44641654c1d841640dc12c4bff89e6178c0454bcd86ba3b225dcc1751a452e165c2846308ca3b9a5c2cedb08c23b525c0c21901592df60238bcc96ef08645534b399a6605ec6274b3582f634ba58ec17b18b12a760bd8b76952f05ec0bf8c5694ef05f45eb4a7382f605fc68a4a1598b605ec5df49c188fa142c2d98cff0545243e026890e91eb04b447a49bf86da46da371c55b079516be92181208b5b05f45dc45a59fce000c054449b8ce6126a088c12f22360442278c5c71e3d02ce54e826f104d01de096920509e219dc00486e280db169403680b316b62ce450a80d708ca118c5a18b4d06e605040af85ad02d246c452a8421138a180c1fa8b5715ae01dc0ea81330d7619922d2cad700da02cc5ad8b3908ca2d0c57d828f0b4a28dc77f90ef0c0603bc9a58b568b4b2bec147812d148205f40bd81750cf22c3c4f88a550d920fa47a18ac0880b05d452a406d80da29ea059c5af080a01b45ad861114f62ce4595846301ae01341ae8b4d01662b5c09989bf16ae07bc2d285ef1eca16b601b8035142a05a44e245a58b5a16942149307081126fe2bb86030c8902ce59c8ac115ae2cac1ae804d01ae16b42d281eb026626fc205813d085217bc4e08a1502be05a452a80b3138927060f580d70ebd26fe06b81eb16560d740268409084217bc0a08a150ebf00dc80f45af880a14540368b5b0c2214341ac8379070216bc2c086450bde106c79e804d14f62ce458e8b5715ae035c01d81ef0ebd16be202837900da2d6c30885ad0b5e3ca4322831304de147c2868a7b161e0e9c0bf91a313e116be03684050b3a14341c083791e3e0d64044851f0b5e3cf40268a7b16722c745ab80d708c600ec1918b4d15ae04cc0f7806b0db20e9c97c8169152e0a840e1440580da29ec59c8465168501b60368b39080a028c5a1845f169a056c0b2816714aa28544e28afb01e6034c04880ab0cca19d448a8ad6880b101428f850d0745101628f850d02ce0e9a051c143244901b657d806d137e056c28686130c2a03fc051815480db18445ad806d062e101432285ef138127fe0cc808a93832b0456b8a55142a0a3c0f587ef025e48ca202c5af00da2d6c2d28405062e270418a85150a1a16044ff80e3157a0ae24ffc9c515822b5c52a8a15161e086c147812f05e101b65ad89bf1672063c0368317080a16b42d28f23138216bc2d282b901ee045c0cc86b703e2022a4e0c6110b4a1454286859d13821604322841b0c15278628f850d074d27062d685a507020dd420049bf96b60c544d3c5af0b4a0aea202c5ad0b4a04ec0a184048cd71844309845887ef0d8c191866a80db269c03683f714f20acc2e8928c934f0fdc53d406d87ee269c0b4806d07ee0c4c6e5406d80da0fdc4d3815f055e36f45c38d7f1b0634f46c68369009604dc4f0821b1b31269e59a8dc287ef0fdc18a81651dd6117c77643f781ee04e47aa816322b2059418a83f716b217421fbc3bb0a1a3faa036c0370076) (ReplayFast.packedGroup 6 0x13c24a6cb4308c229ea2fbcb850bee31bc6c68d831b9217c466d44f18c72365405887f302ba0e64895839f1476051c81d9333171a09fc59a89bf0f7a13c47ff8645129a0f1c2f8834f0bed2eb607f82fd26652e1623085f6937f4ccc63687bd181a070410b8bfd19ba05ec6bd4905970e11845d648ef828a1152457c0ed252209d497881f321911f063e086aa828b0514457487d85f221f417788ee919b170c48548199d46368422f84611b3911161b08ec0875b02dc8a24207970a36dc6e2845f1b7d05160a2845d251505160a2820708ba36549af864522e644d20a2c14d040e05140b9845d204a3654222935f0c8a16d487e913506fe1fcc7e9807f022e1adc0cf81b921c6335c1d64145840e0e64058815d073e11746ca935f0c8a16842da9043028a441c87e87f3067a070a24ec461178636346108c6e828b4d7c6ca86450b52168424e814506fe182a2fbcca71a4a3af435f8ec6828b215c9af85b51b2a1914821814d063244d42fb814522ea0abc24f8a3b119a20646328f6310d1206648284611af635fc4dc8818920b39949068cac919b397c653920d1c7917de090808b157a17da465c17d02fe2f422fbc1fd057a17dc32245c19b7a05f46924575826e26fa2b3c8d7081e233225bc5c10b862412103c857040d0f8e1bb83710661081e45782070c863b62103c207071249ea103c3c70712184c0a8845d204a365451d844526be15d42b38207034e06942d083cd0b5212dc90491dd02ba0a8c7ff915f05e60af408c83e321623ea446543e38eee1c0c7c08f6322060f8c4474f6385da3cfe17788e69d47368475184631b3d3b663068ea58aea4652457c45d0c71217617c88af05de21726d0ceab1d4a11946d04d9786ba19525a3cb51168e118453f46398c723b62686cd0d1b2d28ee51d8e929e7b368c75684611d613ce694691329dbb09e496d85e126e525964b2840f131d3b4e7698edc9b2b36547764207840e3cfa745c7751d0b3c3c32782d09b2f3a2c6cb84651d093b6676c8dc29d070f241e3808a834306840fb8cfe9a1b343423084631d053b6676c84651dc9110e22e84429da740d46e0845f1b7118e676986391b793b4e23084631da536566e584611dd534366ca845f1b2528ee6cc84611d1927d653f8b511476118c0bd8b3d16e627d2612c463184a05ec6864f37993239541488dec8adf2fdc0c38cd48acf159c2b748cb9116232c17b8924929b226c4a68934863f0c147e88ca5056e07cc18f44f981c213e2688c3930adf15bc2924c298a66080c3294bd397a605f40bd8c2897a734440bf8bd29e5b076c1134b9981aa033c5cc4e6983da07ac7344f2982824c6a792c38106fa1612639c37918e53c86005836706b62cb278fc45122f93c764b5825f119d3c5e2e18902927f03c41b088448eaf11a4328893e807f1dac01f87569e130bec7024f07889a25b2782d027047d0e1e1c383a8849309247784387870e4b4277fceed1dc2118c6e547118a561c42773cdc31a5605ec6234cc786fa156c8b84cb7996e331c0c1818517b1331e5f48187198d32de6178d17030235825e2ccb717893b6e191835b06912dae3748348951b156c87e49bb93762a345b54a5594f629540bb89f0939f4d4c4e74e079c0e29ea766c26311013b269d18dca9d770f447834eb99d6a34b40c38c489c4b274c15d4a83950636d200dc0d30035204629f8810849b0d741264e21a57e36623d1c12d0f452e060688b809377051c4dd4df7889a13da501c52d140535b629584b4890f011c243425383f6094a631c1dd21b1302e2f38c628aab07c42aa45b9959216e245bc0e1116d0c3601c830c930700dc9c9424d81a609322f4c613130512e62f484b89243148c4904b0d961a294c0bc8a7897bb399c6578d6d132e37da5e2cc0b178a060c5ee4e07961e05e452a4bb59b0233940bd8c04864b0c946e14a77976a29cc53b4be38ab62f8a702c8d1089a233a272c5c709ca181a30bc61710293806301924e9bfb166c98c4bf9950228f40bd89f697c7038481f45fb97c62fe2212c3810bf6109248bc0d3122d37ee77090ff1c8526669b889989be70dac2664cf78266049c67b4de19d4e4bfc7184ddd8a12144412b4ddba3fa418415c4db59b92360c2ae8db4992738b474b855d1d0d322e0fb8dd698ef324c645828d18ed37662ff86448a5314a429688949baf09f40e14d319b9635c40ba8d309ba705743d44d1d8e9a46ca051cd1d0146483a59acb351b91373e06880d31c7533be0f381e11b9d288695c90e3144130366c18c0d19dd316e09681331919028e62d80a302ba316c051815f028228a42108c7386fa0e92348c6911b3531966398c648147028c2044b3996723732051c0a30ab63cac81f4dd18192033c5b440a3860a3cd46e891a30146316c9018d1d194537460518c5b08ae10e40b94c5398a636e2051cc5b02b2056c05183a49b0f0cac1ed4cbda51a264a62dc55b1e5640fc2048f35151632f468e85db2346361c62d87a89b0f2a2c7dd840923f2059c30385a11e0e115a65eccbd08ad3306092812f19f132f62288f07074a4c141eb837920dd31f60b392ba98e7330463e828d18e528769948a1c97c3049c0998cf8979f2f3c65e8be1030e35625e7cdd11b0e2f3a6e8c185030234326ddc305194936ae176893098b7176c8f5802d02020c1462d4d67987e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c940054a85801600ec3268ff91fce29bc51f92411349297e52e81dd14bd2926533813515e128260058af11412400c524470b9b4217bc005803b1f7a3fe43858ffd14e12796554914103ca2a1238ecd8b0e3a29c2023c04d008e2792599c00b06c60d945994da1a376470a6cfca5d14ce269455b8a7c9b3b2e146c8d1c521fa1fd26c5c137026a298a554d1411561288e025804914452a3e55481dd151d02ee05d8978941f3c942134841881202b2418cf53031a0adc2f5931c8bef128441845358bee14d405b85f7031a3d4c15b85eb141d20fe4bc883f097e21026bdc07500e620326aec5ed075a0fe47a94593875e164a6a8c565277d34e61388e829a6f04a40998cd897eb184c7a04bdf97ea2f7a24ec49d02fe05e45f44d3588b63aec22e4d1381d209d2688c0eb1e75337615b916703b132e67598eab0be2394a5edccdd19722f6c6654ae595ca35aa2b6c5650ada0fca539cc2d14e63692687ce951d22117c7444cb982fa05e465c4cdd9b2233ec0ba8d5099b704ec6564cd78c660c62592c35b06ca2c92186c291061929e653c8eae979b0dac1b48bcc99a717b415e4cd1a1ae115a661cf4506a132b6090802d0202453a64ec0370076327a648d375214608ba644cdd117ca2e22461cecd1185321e2a5823698eb177c93f840698d714448064c69895a22aa553ce971bd239ec4e68aa698ab17b41134bd3826e04bc6484b23825e2c8a38ac7151d192c8e0948c548f4715741e2429597a612b414a47738f462c8c3b94c65877a247a5e4ce731c8e17c473b47739b1604bc0998c6a8e8300dc01d8c9c8e67107420d808a8e4701240238bc88bb31c8c63a828d190d105e1b4841687cb16d41e683450bb21c0c39983e48e2b3a1c2328d988be707bc32a459788ce17cc1dd84bb2771164e1ae8fd889ff20e418d433d8b8e138c19e435380620d4a216c201070610b42c985970e824e3a216c383085a13fc38a85910ee53106948860c844b14b4131820104491bfe2dd85f28b9f173c85a45478dfe13321f2c3e50a8d0e3e2aa82a2865b0e3c1c6832d0065186681093c50c3130ee2628c3c8bbb17742e39148986b050469a48eb91d63932336c0470cd9294e28785170af928d605b82a10b5716ac303439f8b4216a43034245848a0e7c6d148e994a605d451a46b18d6223a25d8c08f045a2ec2615cac91c491d1e2f3830506360ae40f987469193023c4644bfd806e41cc3f74bf583c207ac7014be59ba2031c5fd4b3b83d6032c59d4bd386ea47c455e4bd1806e00d45b7494792a2103c4a348a3896e228a15fc087057d2f0e49a840f12512eee47f840f12112d361478c68864b0c9469c8d9f03063342570cb4d15c2060c5ea4ae595ca34fa5d8c1eb0ea92ae655c8dca975b07e46eb4b858b3e169c3054b6781a207ac5a544e189c2137c0454b4d830a2b825a5c21b0cc614c2436c0f310d92d0604a91a303a200ca58ec04d008e30d2122c39f04892b866158d5d0302344a54ecead1a4a060c6b44a799d52117c75a4a4f8bc218242d182bc94770dec55e49bf84f20a82465c1a504760842252c8cb0949253691a802b244d23867168c1f045a3822436c28f10d9231e463817911c1231e6ae817f17c90e7e1cf8d371985170628885190b01127669f8bfb030a369a1cfc17902ea344a192cd0f191102c658e8bba815b02c405689db064a116457c894d16950c9605680b108b22d2c53c8461168102c68be80ad873e3e9c1cf885708ba02c424e8e931b863b9409a832502ba4a345d88d2b019e06543458fe724a602b4623821b1c8205f41f48eb0864b42940b991a31dce2eb4192449d873e1174058849d211a215c702814f12f6030c895928912ce252c78488c71f5208041c180b925961de224ec39f214a02c422e839f10ae1704946814f0296045c895807f017a12747104905970e2a745b345d39856344c0bd8da28b830e7c0a5885708ba02c40b985d3120a3a346cc8c95137e3a1c0738a3b175a457c09090a50b8128ee81d8e20937f04d406b836911ea06548ff868d1fda2b841618e4c8ba7174c1cf4905873e215c058912b093b0bbc481439f88ba0e7c6cc849d1aaa24140b6494da2560bb44964905a51a05d468348ef9a0e35540ba8d98873f02c41cf48af8a9a252a24ec0b1028e127239fc64321251c365e98cd3208d17de9b7818c8b832c2418c44f18bc249d224ec92d11260bb44968a4f12f50e7e39f892c85e3170c13b865285bb24b4175890285b735a46de81751a490afe03f83ca847f087c17840b1847e02c4946816c828b0514620423f816205bc868823e848b34f40c18cd4847f02c447789ba828b30ec2328bf4816305144778d950c7202c4122928d02e62eb41c9839f22be191418c88af169a08fc19242458c722dcc77340b1816205cc94680b111de18e451d8d95028a091479e89052256086c15f857b22e645c4322835906e217bc2e084611b1a33546d88dc907be07bc38642bf9c7a11846c1424591de02c40a28a3b02e624146ca8313057e0bfc16d92a104890afe07c93ad048b44ac10d8c0c816323bc31c8a3b1b2a057405882dd0fe6457c32285ef063222bc97882bf048a432215fc94d057e08ec24e8e5f194e386414781e102210b764778639073202c40ae8a3b1b2a05141898bad0fe617dc1b88355220e153c4a68d1105ba) (q (ReplayFast.packedGroup 6 0x23b214fc0170b6611dc23c9211237a13ac8fb91870ab61dfc1ba9183008e1adc16e829e8bf716cc86682a10d610a7e533871b053d126e00b85130a16126a1e2d1cd147d07061e281650381172600b847708f2225499c88a9114d15fe5048a9f03d62a820e0c3c5002e002c19981c1214e268a0e0c3c502d226944ed8017001600ec23b847d08f6172438589e715521c74190857f0ab617ec0e081bd18260a2c08981db0dfa00cc326808d1fce02ac4de89c70aea26ba2fdc00b00760ccc23b89ad13ca26cc45288951e9e013482d45c9802e11dc23c84eb1d4a142c0b4847d08ee1b5c00b847909d612ec0af844b0a2616cc2c1871d0d6e27942fd804b0632190417987d911a61724498879d2496211a2fdcb33134a002c01d864d150a3f9c4ca8af124b62932253c00b066611dc6c543c5878a129c0b38143002e172c4da45bf8b6611dc23e82a10381129e2fd850b0a26129c2c08321073a16fc0b545fb802e15fc19045cb86fa10a2253c3c5002e11ae1c0908710190f1625389db078a059c0c7844b0b6611dc23c847d054207048d589030b9626b44d989b5077611ac390871f0c9e3bec2fd86410fb23f0443889308bf711dc45145cb8a16005c00583330a3626dc1d343c5894e005c2bf83c50b7f10e49d543c58a16144c1e28017094e15fc53085808aff335c32243c59b42129c00b85b3136e2ccc4d58b250542463c8d589e5078a240c2bf91cd01e61f1c32d44a78a26142c253801708ee11e427584512656116a2cfc01708f211dc27585130a163a942c1457fa33e27f2253c57f094d0a7e5998a49053d129e00b80e726e9126e2be8c90878b16cc151917b1305039e00b847708f2466c073429f853e297c0ca868f0dda0f14547429f801600ec0358ff90de20f1453740e7802e11dc23c92c0802f472c14f849b002e039c075837d0c860f2a24dc017053e050c07380eb06fa169c2cf801d0c0e4cb41e5445595ea2afc5698aad1526284c52882170b7d0a7e00b80e701d6169c2cf86090fe62e120f4c07715f1039e28e801702ce26d203bc00b08ee2d544e18ab71529005e8e58077002e039c22a851d00ee07a40a080e70b6605a414f86b703ee201c4da429f83d23da414f445581da15ec81f429fa0d2039a0f4c0e700160ccc0f487bb02da172c83441e981ce01dc00b829f01da0df42d9831303d2107460890c883d3005c07380770c060a7c1ce90cd16ee46ac31f845101da11e423d908f151611640238a950fa207a45aa429f80160ccc40d800b0666146c28583a701ce005c31f8313015e11440b0882d07aa1154586401781ce16cc14f80e70b4e167c303876100160ccc4d180e72196169c2cf86070ec2005c00583331036002c199851b0a160e9c022849a802f039c2d3859f0c0e1d8428e80e70b4e167c303876120da142c03b800b0666146c8b083a7002e44a409e81fd815e058465a40ef801611dc5818b5d13922adc54d40e78b661f3c07382a10d6e002c199847708fa225c08981bd00e620b2073c47708fa07043e7800b06661eec073815d1f7e01dc190860311d244ac46280e70f9e002c199881b0f7601dc44b88df064205747df837d116d039e23b847d038201dc19086030bf617bc07389fd14c6308453340e786421f3c005833300ee180c2fd863f0fb20c6417991ab11d2206c3dd80e70bde00ec23c847d08f61c6c3e5889702da172c0fe81c500a600cc78f80ef218a3e8c2ea854511a61de41b387350fb6129c5e09117140907f62fd81fd14461f243e8c71b0bde002c01d847908f63c7c3998459211e2b547908bc08f9f01dc00583330b66142c23e87cf0642180c3e886b719fe190c87e47d180ee0c8430187cf073a0df423b847d03822ddc3e8815f1ed2114445b47d18642190c3e78077064211f423b81c123560eec225840d063218fc17987d912062aec48347cf80160ccc2d987cf13460a823e7c47708fa070438591ab00ee0c8430185fb0a16144c2c0844b0bde0c6431f82f30fb21724483800b066646a44d5803b213e2f043fa45c988ee11e43e785c90fa1126e0b0849a91d3002c199847715ea2afc5a78a931632338a462d1cf14b9229610b821b13511fd65678ab10aba2b623e5c12d0266281224dc00b14fe2cf454d8a1914b22b6c0f3849b23e501de0058333170a01dc3e588a50fea231440d48a58b6602140fc86b725991f2e5c287cb114a23166ce8b2500ed22966c891848f972e142d982a1231e1ac68d5890280ef367403b851d80160ccc40d4077970a167c2d386090a3a16cc03b8f990f961fd41bf81f90d6e11447b4899d118a22dc50f8a71147e229453683df0d6122de50e88b711d1011e0238b1f0df928260f081df15611f2e03b870b80160ccc4d1407794c201dc5c285b30542463c8d5851d1f32167c2d386090bde0c4c5048a69132a367c51f82cf11cd01de5998b850b660a848c791ab135627944c180770f961c2a4c1ca7113fa260c51f4077935601da504c51d0b663e6416e8a0893071f1c4c14d9f82f2473203bc9e51666002c8cf80772399362e52e9251239e22525bbc00b08ee367a544cb4f08c22d124d9c00b08ee26cc5448b7715fd29861ce816a934b1c6c53080d113492c9600583330a36142c0b083a6949b46cc8df8a4c95e347444d249ab8e3629bc06c8a60821304244d58a1c9553) (ReplayFast.packedGroup 6 0x179c182863726d609e4946838e8d6b0be427fc2eb0a021e0c3b18f14885f113421744558c86106c20e84fe872f02dc32185df0e7e181c20e84e887230e5c1c8845484b331ac12c4405946e101453d46b1a51a05aa350d23725651a5e18e83e90641172e2e58d308bf743e450592da8bef168c15c42a59ec60a922e8cc410641172e8288ec88b9307ac7f882c88b7f1ffc383400b80162fd22dcc00b1ab916de0058d508adb002c2b645b3801648622d8c00b17dd0eb600583ac8b5f002c90d45a78016174221fc00b087d169600585ae8b3f002c60e459980162c4a2c4c00b13d1160600587888aff002c2dc452f80163eba27cc00b09f1128e00584a28a4b002c4ec451d801616621f9c00b07e5146e0058ce08a27002c940450b8016482a253c00b21e51276005925e8937002c8ad43ff80160ffa249c00b11f1120600587b888fb002c8a9447b8016449a14dc00b053511e60058f5888ef002c7af446b80163d4222ac00b0a490f5600585b6846f098c11b43c58b76263a1cec58927050d46005905524350d1634b93b685e305fc67a42a385f20bec46040b1816231ba14fc00b01be3c12134d0771b7908be47182f5128907f60f686a083d30d3448941e383c6231c69e818517ed078e4638da283830bcc24e41bf86d61e8a0d7c2eb05e1049e0278b408213051c57040ef8b6a273a073c0a717c902ee413899880ef0dd43d040618c7e36ea02bcfd11949005e2998824801b079c4cb400b802e015c03a80710852015c084800d00c2002c19986170f7605647df405780c2015c0a180170b9602ec03b80610a26142c934857c817703bc0308b6500ad01de00b846b00af039c03b8057001a45f4030801700160ccc28d84770a1611e423d90c50f7605646618127017607a40e0412780162d1450b8a57165a04c48fa40e7801a01840058333251d01de02b800d22fa018400583330b6611dc23e87bb0dae1e9c8d58903089a240202bc057002e0034030814300160ccc0fe842880af0184006800b0666206c3dd816302b201dc02b409581a22d2a03bc00d002e1d8481c933d03f2115202bc00d169e002c19987bb10362cfc030851b0a1611e423d8a1300ee04c46618b2700ae15ec07388f7012a4872030c01700160ccc23b847908fa06bc039805300aa35ec03092bd14fa21240de8aec80c306bc00b8d7b00e201cc03a800b066611dc285847908fa049c41f806108c233fc21480171af60154029800b08ee11e45488aab09022122030c1af002e042403083dd1f49049e00b81af1af601440278a3902f627ca030c0171af60154790805100c2014c022800d001600ec5198aad164e2d3c09381e3064612845b5864a835f003400b800b066606bc40d837d236200340058333112e45f40d7881b06fa005c2d3851b0b6211dc285847908fa11ec0df8409210e02ec21484bb19fe04f44e08cb5235608bc661915f081649144fa41bf802e002c8438429037e04f450b8a390d7e2d548c58b2c83fb0df440d41bf802e21520d7c1bf002e11e40068477035e02ec0e0917d218a07a625f8fde8383003400b90c322fa25ba0dfc00d002e11e423b81af017646145a38a75167e1c6c09a89e7164e039e006800b01ce1e942bd81ed157d06be0df800d001600ec23b850b08f22d3c53e8b450e362a241b2813512e6204c8be912b035e3d843d283dd0e7a2cb20d7c47708fa076c0d781bd153106fe006801700160ccc23b847908f613ac40d83c7136e1d8499e8351168e1c742bf897512962cbc19187a5068a1c6c9168a7082134d1c00b8d7b00aa014c028800d08f22d3c5568b27092617da077c00d0a3901de00b847908ee13ac00680e7169d015e0068b50808f01bc03a83ca801b472c02385a700ee005c289800d00ae2d62006c70b0019015e2bd805680ef00340b28077001a011c00b85a70b6211dc4da90a701de07a460989e708024a3486740ef80ee26d400b89b70b3d01de0b4800d80ee00340df8109062e03ba03bc04708ee06fc08485bf135a01dc4d94109837e005c08489b7136906fe0b3800d837e011c00681c1219a07a2077d0cd01dd07063b089b4837f0e74023800d08ee11f48b68161235616cc1518017120602bc8d0882d07aa102202bd0790c890036005803b08ee06fc0e089a50b7e129c4d689b3114a225400683670a5e1724240855b13522804134812d0d6a16948c9400d914a2a6450b89c7217a079402b812d001a2c6a0e0c5bf037e144c2858161038246ac2d982a1002e002c19991c7045e2b0c57f8a990bf6085c3c041c1873a16020dfc109002e26dc4da847708fa1b5c2d982a3002e04244db91ab008e005c48181fd26f24682084cb59008f0704084804702ca059c18b90cd0ec203ba023c1c12306042402385b30d6e005c85389e70b4e16c42288f69037d011e0e081090ec2279c7908047002e246c866829f0af60c4c8d5822f14fa2c442fd8b7302fe27ca14fc1c1219a04243b0839d01dd04260e080170a2616cc285810902ca433415091ab062e0c4414f857d045e2d7214fc5b3002e169c23b847909d61dfc15c410980160ccc0e089db13460a7c0848b2502d50426866891b09360c4c00b8161078a4ed42d885b3021117ee57f8a7d15b22a6450b8a570e361f2c0f38bfc878b43348d5800b066611dc2fd83c5132a29a41678d9f24a2))) (q (q (ReplayFast.packedGroup 6 0xc5c0ff82071a1a1e7426288228f3b36ac3cf47898bde191431980730bde19142f180511a411d9e029804f26c11b36010801f0d991afe13d86410d7d1d8622d912f08b90ec61d892a88da709ec35fc78108b50f3e2f685b5230109ee13d83cf0d7e1b4c8b287dc8da7014402786d3060a174a369c2f5258a1eba35fc315159118f631f8428879f09ec2f1807100aa013c0ff83cf24c618f41de8ec31c0220743b387608c7b3ecc41143cf84f60f3c02a8051081a100c40543cf83fe013c02a80510d7e0f741e783bd01461b4c76143cf83fe208c02a804f0c7a3ecc931840f105109ee3f8879d04f60f3c417427b901601c4029805100ea09ec3c48428879f0f3c22583848f3b0e14228880e8f13177c79185b519a507260e484288f0311441c2477f8a724c123b3c053009e128460183af1c291d8602a804f1d9e312c1d78ede8eb720a4207880a8a8315049cb44d982de13640b94233816e08cc1ea46258a9618920fec36d03f91cfe65e816c8e7b1e1c1ea472f9b5a30c40bd8d188b4f0acc2d3928c8e37033c0648ba12346307a383c13301aa292a37ecc5718a21cba36ac5ed230214922abcd15030230b225ccda7156a35821c7c45301450d361c78edc83a717b436a81d71de6155c0e9820b069a12e44e9811f21111a0e2488a430b611a065de810c8cff057c62440e7982a01445ec86fd0e0e039c33f8bbe81cf01445ec80e702c6057438d8bfa81cf2da401a86fd00aa30dc012868301ce1cf41b0835b189e30cc8719229180211fc340473d8e0e014c0288c0503c22f6409484b10ca91a0e38386fd00a22f64094815717d203d408d86830d923d0c39e47078e7e1c1c5df473f85164dfa39ec18301560c44617471b82ea2fa2383c28f18451bf602a8c3700a22f641ef8c4500ea01c41ee84208d03014c60281dd00a22f640948681177e4dfc14591e10d261b4636182c48d030a4433fc67f269119e60f0884489ab16f40b540ab8dfa361433c8cf10da2352c65f818301ba38cc721902709aa059418380ab0cca1a043834307a00a0c1c93d845a81571b446a586fd1b0a13540b18b9b012202aa383c6d11a961bf46c28679197e037467881831c66389c0948e4301ea046c1ee921e89ab320c37e8d850cf21b446788d4b1c4e03d4717828f032e447437e8d850cf21b4465f8cf11a96060c7198e2701ba013c0ed8bdf102e07bc04582511c8a475426a8bac8da31bf46c286d10dfa361438386fd1b0a49cc607815719061bf46c2867919e2049438546f9851e48cc52044ad82824a3407b8f691eaa0fac1d6435386ea31a425683528da319e467880f501e21c6c6a546798da2320c7138e2f0e7a352c3f786790d921be239ec15917361b446419273181e38bc92986650d8a389c37cc12f051e0c6c37c82c48da3389c56280f702760c6c8ac8f5502c6169c1578b9b1c7e380c5ef804b0606066436880c1181d1b4609b80c70e5a38ec39e86d11c851cf609b80350eb61952396c0c7006a402c929434786fe2af2161c68d05860d1a38ec1ef121d1c6e0ab8c828e174394929470782b22e6a055cdcf01551bf60c783208df30abc5ef46d186ca0d7c71a8e39064e437a367c60d0ece25e235fc72d17a91ade22f8eea8d0b119472f4653831e314c23293128c53047463a45cf8aae3d2a2a6c3810df2022a2a2c2eb05da216a265cc231b3610d60bb8d56885b27e4303438f8fd616ba18fc86b05de0bac43d42218a663e6c94a8220860302dc4c888dc85cb0c7419082f3202d09ee028902283ff224c13d81ff120509ee18f892d044625ec11bc3011eae146426584ec83ff0c7c496823702a6088c4bd896705de0e3c468820125123c343b5871304f625dc0ff863f160222ba13dc223086907fe4bc831f125a088c4bd8301071e234494482631f1e07fc99b8974846f0c7c496822320f625ea111c89305ca25dc1c788d105f6152c18f892d0c521de438986af0d4e4a2410082632536420c50182370ac6240c05a92f504f61bec7f39253044606ac35b42e58a8a112c18f892d071e234417d854b25122054172889312ce10b44a54545863e24b43108545120609ec2e78779102a0c7c496885712ce0e3c46892891126080422d894b254202e44f6854c8b9f0e3c46882fb102a173c1f289788a8b0e3c468929b11250e3e18f90a512590c7e18f838f12f50c7e2a2831f1206132e3088305099616e42aad28d137d15162f3831f12060c14276936b09cf15540c64435a65625ea1f2c643016e1fa485487e50f8a139c41c89fe871f0e3c46882f711250e3e18f890304f20c0c44982f9002e15149518974863f4a2489887631df60c7c4bd82f908690c7e94482eb05163c5c1c782771126080c3298147063d0e3e13b828b2512259c0a48f1705d6194c1018892863f252c94483052656250c4bb895d063e18fc998913112f223443b58735272225d4228929e863f179c182895d1f0e18dc38c838f1fa21464468890312ea252c18f81471f0624b417a906b11720f94368431f92961c6446880b912061a1416f892d040a0bd413b86cf02320c7a342c94b0e32234431b8519031e1a1446e892c8d0b081417a8f2f0d0a4022283c5df0a3910d67d4894a83ff0c0440a85e50ff2252c481854111263c343b587631f564a249a088dd1f4e259c0ff8147070610d4283438f8996) (ReplayFast.packedGroup 6 0x2de45b4817b1711097e0fc80748083097c23f804084bf242c44e82e3131a0c2425e898904be4a5c46c4309913a0bbc0d885c508fe0c22171c2e311390c2624286e70ed21862171c2ef12a60e0c171841f11b10b8e29786ad04120b8c2a983090716052c9a88032802b00548dc4025804a30e42318bf28d9b0adc35fd0550571108e107814f08451a26964876e8bf74ccc253816c8b2b12fc262893c8a6b166c935450183e20ada011c0231b1913ae2f683ac870f022487e838685a34dac15b85ed2519005e17c801683730dec1ba83a51de602bc27581b9084d08de1768203044108361688971060a4cac4b6820d1e6a18fc3448fd10bf508361688971265625b40ff820d125625bc03d889105da3e6c3b58713129214ac2a082371ad90b4610682d1125508de35f8263119d083685288cf1122080411b896f00f614044b6854304c60d4448082ef252e30f41108c3b12d212ec0d5896b11ba3e9c7ba85eb0a22083c106814b09661264193803286a3429405b861511ba3e9c17e83010f8a08341a888308a03224411b896f00f6429430a850105de240405b8fa705fa0c043e283510a6914067cd87631df64294467932b0b2a25c211bc891046e0f944808f0d0ec63bec4fd850112e108de4b6868912da1b3411b89708da7179c9b546cd9122423446782630402140417d87790d5e422c4a4468992021a244b885010eea193c78688908d1324040ff852b1e6a233c44882631e1a193c3a486888d7f12ec26290f712d51a262a089488a030b44439892b1f823c72168c2f90e9614043b18f130eea3c3c16888908d0b2e646c180d1170d19e61b4836d1d8919a61fe845c88ab115427887d502761cac17e8199214a0c6c5528c1088ab1f5427882fd05020b844f184550a921832315c13d0a49169609e85a48467102431c401f803e08ca0e9c01f03a5153600f854c885b007c2164301803e0c021f2c01f07c9115600f8454872f007c1cb4621803e34e230bc01f108117a600f873289c3007c27040ad803e02b22f1c01f1d0503be00f80ee8177007c05d4593803e35d2144c01f0511154600f89fe8a93007c4fc4525803e201a279c01f0cd1007600f801c89d3007c27444a9803e1492252c01f13ad109e00f89d48807007c3a943cf803e4aaa1e5c01f13a50f0e00f89d0870b007c4c842ff803e262a16cc01f0bd109ee00f895884d3007c2544259803e2482118c01f23f1088e00f88568393007c429408b803e214203ac01f1ded01c600f884c80df007c4254055803e210a029c01f1079014600f8838809f007c41a4033803e00ca023c01f01150096230845f17e1008e3428e5a80433ab42328ea6803f007c01186211f7601bc0108075004a0f2c321804f08ba011a027c01f1015009601280230c42007c22e4025803e07fc3ad807100424274027805104d23bac6928c43062a061c756401f80aa014400f840300e201d40e480250446008a012c02100de01d41e58023004a1c8438f8f931df63f04029854f0c55014e41b87fd089a3c6a012c02100aa014400f8403081a0eec30b8466803f008c310845b003e1034029818f004600841dd912d028e054c3f0802508da1c8438f8f0f1df60b62012c7f705f2152400b8794803f01540288689003e009411880230c42116a118c61307a21b52073c46d1e3221ca029c02100de01d41e580530046188422d8153028e013c02880e70c861f844018f490f21039e011862108b60f44309807100aa007c012805100ea10a434486d480a7008c310912d08b5011e02a805100a63baa011c82f004619040234053930a3b42011c05300450186182928480a70084037807526560f2a023c0470041011609486788047008403780750796202402780e701721efc1818766804309ec022806100a600840c4838480430154010801f004600940278fe1182d014e030827b009e01441c280531d9245fc3d4405384f601841188385009e039c029805102b605940b38cb71ace0c445ef88ad0156330412c804f01ce033402987f70f5e0efc1168d051725096605c83bd0f6508c61c2804f00a208c40ad8303196d08c602780511d92328c3d482ff0d9901ce583877880c3011413d82591002013c07385e30ffa014c028807300ea1c6403083050f5e13cc40284c50461096613d825900aa013c0738305079d09661798ac8808b09ec12c8427008a0f0c2f385508787202417d87670f5d011621382590ab609ec02a804f00a2039c68b8ea91d420d7402284a519350116022828b04b209ec75480551d420d7402780e7019a014468b84270ab6043c33b86ed0785011612c827b1d520154750804f01ce03340298e0f00a2345c2ad8045004601cc35f8c9b006e04942c981dd037637ba35fc25904f63aa402a8ea106ba013c07380511a2e109c2ad84a5819a0f0c37d8fe70302494c6b0815d174d109e12c827b00aa013c02880e7079e061c9d48d1e879f3aa41d78ea084b30f3c13d83051012013c07380530172109c3df83110aa60962213c04f00aa4164073805118a605ec1d78d1e879f18843c086170fe218843c0880f1f2e14cc3c842c188be129213dc27b0da618fc414427b84f61afc2f786450c5a18cc038805300a201d4213845708520f3c160442780e217bc03a864508a6109c228863326f601bc0398bff0bc6014c027878904aa)) (q (ReplayFast.packedGroup 6 0x29940318547144d024e00a8a6500c61334513401595d6018c513804908ea11cc0938a4701ea00544d8803501a6024432386612441005600a8163140d00560938a4700c6289c024812308ea03d401b8473002a024c4ee808d2439049e0708ae300ee2bbc0ab8a07006e050c1bc8aeb00c6289c024812308e211bc0ac8429136217bc58080d31c0215fc563407780c6289c0938a6500ee03c407a84bd140d01de0938a6506722bac1b48063144e012423a847300ee0ee452383d313ba0f040da87050c8e023c16a43c188be0f021e9c12714ca0ee49398a468783056c57943b980c6289c0c18adf062a2c0219cc037006a14bc50342d582b226c20dac1230825049e575836908ca049c503803707a601dc09186f30825049e5758063144e05d4523815d1362049c03bc0e115c6018c03b8a26824f018c513817d15be05d4523817b13ba0fa4559846501ae0da402481230b2213f4281858b006a0f4c52586f10dbe1bcc1e081bf024e105c1dc85f50e1e1bd2093c47308e20f7c1a4407787ba0f7c03b40e188e611bc07081b5024e2bba0dbc2d514c906d6070847308de0cdc26f8aeb06fa1664532814301d6011c0ed81b5140e0d9c1ad833915fa2b9c34e8f770d262b1c0db8a868b33137c16a8aea8aff2bf40f7925489bf11cc23780e106c60cda266c175148d06d6070847308de06d457e8367066d12167e48420836b0384239846f066e050423a846f00d20d8c1ad8aeb15ce022c55982d514ca0ce4075869d1eee1a4c54381b5043214ba16ac063144e05d40bd8a4716e62772070c03b00c6289c37286dd0d360b5453284cd06b201a41b2836306ce2bbc5758afd09be281c24280e10a8f05ec4ee44df80c6289c024847508e603c4323817b011a48d44ee448588ea11c40a08abd0909133616a8a650db200ec1e9c063144e0124091817502f605f452389dd15be0fa455980d500d607ac563433988e20d941b1836706b62bbc5758afd15ce050c07583471eee2a8c6318a8685ab1b6433d8063144e0b548788a0685ab1b7401d8063144e012423a847302c6055c4d88a47012203d4323423d8e12104a03bd1d915cd018e0318aa305aa2bbc23a8471158e07840e5869d0cba01dc11e8ae280ef2b1c0318aa303c211d423881cb0d3a1a4c19c8a07036e2a1c4df82d515de1a8c380807715962bf20dbc47508de0a440db433985aa2bbc563847508e2018c55181e103961a8c380807715fa266c19c8ae307423da203ac1fb00e90e861bd818d0d0607e424885e1245d0ce623a847100c62a8c0e5869d0cba0b54577823d88e611bc093c365066d01de238846f0be207bc1b684cc80c72b1c16a8aef024611c4237806315fa17c40f7836d099a1c0436582c880c72b1c15a82ad133611d423780630a8e0ad4156899b0b4208f41d081271566018c0fa8ac705aa2bbc091804d06be0ce457580d900ee2b8c19590e3031a2a1c7b48039140e0a4442c433985aa2bbc1af804d02460dfc3f38a6501aa01dc571832b21c60e6454392d9136108f60938ab300c607d456382d515de048c239847107ba0fec573804d06be0d2437786e90d923d0c1458f69140e00dc51691db14ca2bac1bf87e6824f0ce408f811d01162bac26f83fb07a62b9c11e80cd01a6277409389b089bf0ce40318ac7056a0ab44cd847508de13ac26f83d48673018c56382b5055a266c23a846f0672151e1ea83ad09bf1e1c7b48a87140e0a441a281b686730ad4156899b0b420ce411e83a195ce0dd43c64339856a266c19c8aeb01ae1664532433983ea0dfc3f38a65019e03244d889dd0486468a11ec2d515de0d7c0268063158e048c23a846f00ee2b8c58a818d150e3da401c8a070c9a0a44667407785aa2bbc1af804d024611cc237803b00d61b6419b406383ea2b1c15a82af055a0b54577899b00c61ab40f381eb0b422a1c559819f162a3d6c57183a100ee2b9c3a781bd0272122c19c808309be09d411e857e87430fe457b433988e611bc0458d65008e2bac4ee80e9075e29942328b1685ab16b416a833915462b1c4df81e723fa2a1a19cc2d503c22b1a16ac6d50a8e11d423883391546072c32b869d009616b4503803708e647ec52380f305aa02444d891fb14ca281c01b813d024605b41d08ae30b8a2bac06b83630c9517161be84208a8f1b5423a847106722a8c0e5869d0ce616b450389e30c32291a19cc2ad056a2b1c3738a650672266c2a385a10b31151e091899b08e211bc2048b0b0bde11ec1ac82c915fa151c3634339958e0ab42d68a0708e611c41ee83f515ce1714571835b06921bac32e83388b8b0fac09e899b06f2171457e847b249d1bee0f980528b8b00dc09e85c50df61bbc06286c9008e4edc0f88a868df70fd4573804d024617141b092468dcf04f41578adf0daa05e48428a468dab0fc457b46ad933607840f781e715462bf454382ad056a1cf230cc12321c11716239847107ba0fd4573836106910ce6239846f067116b64cd84ac8247048c5328133158d048e0918aef026e2b1a091c123144e04a4563452f82c626c225ec157148d048e09180f7140e04bc563448583962a8a091c123133645647aa83eb075a2b1c7b4812f140d107e64c8c5d030631621cdc5ad18cd0a7e802839b053d0e7631f84548717027c2244383808644e450143098ed61de41ce8fb485c7) (ReplayFast.packedGroup 6 0x244911866503021b6c3708c2306920cdc99c90b704de3c9201dc01302ae355c0358e7d00760f740078d0b0092058c5d18e9901c60b547288045244204a46f586650cb2014c0f580aa80d72c14009806b06f2059474a8157027e3ca42428e9902c60f9c0df802f06524adc22380b70b62181c279874d225506fe0b1837902ca4ae451085c709ca48242c482691aee007a035c06b1d3103e60ab8d5681bb004c0078d0b028e06040c18c231cf2059406e9027060e343a035c00f1a16004c58281571aae01ac07c83770257060414c40f980260594687406b8026055c6ab80f91746003c6858e9107ba06040c18c231cf2004c0df80dd02ca409c01a800f1a1604ac024841306221bcc1838dcf01ea01aa0dfcb05024f0d641b484f91d1104060ac8d5681f3058c00940e386ca0d6c74883ed1d0103365b980cc81ab476473e401d801e1a42009c00f1a16366c06680131d22003c6858d9b0092057c74a846102ba2e8c01a817d0d2239e45b983e91d1202ac1b487071ca1004e0ff81411b36035474a84631d120df4242842901c62e8c0b784d916e602dc00e801281c7003c6858d9b02ba033206acd9b001e342c0af80cd82ea355a042c0d51b35003e0078e9880370de495c8a2f085100560fc9018801f003c1f891eb005a04043a3845c801f003c00d813b23ca2c1404280151746031c06980d118463a24717902904920a7c188844719a2116a00ac085002a038c7404015803604ec868925d184600bc066801481c7038c73e801b1ca2003c0b18d57192e3a4409b91f481c7006c728800f010a059c0b18d57192e03cc74880e31c5e28ac33d86f302760e647448d0f019a1a646118e9b06f63592071cc9700b2019459d8c230fa64872042ce91003603e45d18163001e355c64b80f31ca204dc0428e81009a0d7c32d81eb03ce03d47178deb1cfa322c23f8680810b003c6ab80f30036038c72881370276434404284b10cb6076c0f7882b1d3503e67288e91026e003c6ab801b027603e474083fd24ba4a340178c9721be048c74440f9801e355c04880351ca23a4407c87592475021e043928c81f3003c6ab80911ca2006c09d81eb03de03d47178e9b0126022c744400f9ca2006c09d89e32406055c1ee83fd1d222f4c64b8e81006e01341af8159174649cc0ad8c23018e03e407581270ebe284400793272032097c73e412783b607bc023837f1d3503e67488e891a1e06fc241409387ee39f200dcd9b003603e474884611d2a024c0938439052e084e1828458824f024c9468d9b1aae05dc9978c2281f3480c07c8f9d265d03e690184ca8037049c74080931b360354728813304263a44042821d23b22534868928d1cfa3a245d180f900ba006a10ec1271d02084c74880851b36024c06a84b1251a03e2109c1271d02024c09e9217005e0482093cd9b160a0134093813d2406355c1098c97006e39440bb817923d647946118e79005a009c08082b307aa1f7c055870710de0d8480c87b71d35084e049928c824f024c9468e9106be366c02680d501f3325c07c8e9081eb39440f380f481f3366c01b81351ff239446cd8135032a0b0c47a40939b360f741f883fd1d02024c0938ba301f2084a07ac0f51bd5084e64b8e9106be04d42df841281f33a441af804d1b362c1481684611d2a084c14f8c23072a494c73e86650dc203e2109cd9b1d2240b47288c97026a02ac00981eb14622dcc33b90e11aad049e1f88e9107fa3a046cd80d5024e11848688e951846058421a41279d220d7c6cd813507ba08f206ac0cf01924e945d1409387f22c14043c4eb1ed102161b48127002b437c7444013984612c46cd8e5101562c1400a80a702fe39e40bb86911d32355c07f91eb1d220ebc7058bb10e9a0acc0098e8124ba0ff40428093010e0d3a049c031065e0eb40dd401397620874109822d006a07ac09980d506be024c243904b0cda3d942078013096a0ecc1d843af9b3605fc1578e78848309043988a0b005a063495b433982560f7c73e8e9b06c200d402483391c5e0ee425790eb0dba1b643748edb093e12842638e0b075e01aa1dcc0491d3639f41ef812b081a0d841dc86e90e0a4c9c20a43b9867238bc1b080351db6127c25084bf0986382c85783afa3ae031c611433986c200d406881ed0c9a192c857865d0dd212bc25f8eda866b013c97d40f59ca207840f78e0b162a3a6a022c1290092079c01c81ab02ae058c6ab8ba301ea0b54022864d1c163f9c37d8d1c85ab2c1406980c71d120a6627c8c22837f0ebc0dbd273184506d624586d6824f0d7c1b28e81064e39f2091c91721c103e6191835b066903867f38736812701341af870680ef03dc877405383ee014a031c37d1615005603189dd01c22b8c00a8377133613e2031c063144e01dc0498a0701e203e44d8804908e611d40478649059903e600a80e107322b8a049c015036e12f40708ae3002a0ddc0318a271336060427c89dc80ef005401b8035140e26c40b181b6802b2c040318a27002a299457b809300ee2bcc21c817d248a2b7a03bc127012600545328063144e05f456f83e9156601dc57780e115c62bdc39281b513622bac091846305aa281c07c92b7123a02dc03b8aef02822bac00a8a6501ae266c345868f1fce1bb45c081bf150e2bf414c85b108d6109216ac015208906d68688127802a)))) (q (q (q (ReplayFast.packedGroup 6 0x23403a86430bc209c41398093009e3d342d182bd010a1eb4120897d24c10216007826f0c8611542f08273010a024c046804f1e9a168c15e82710132029426c845118da2e340ec921724c1029604685e1009e3d342d182bd0c860e7c049826f04e211540b0845d26be35246369217103e076204cc08d04de003c0b591a30c861ea2027c093001e09cc13786430bc201d404684dd08aa1e4c27485790c02050402785fb08ba4d7c52183b6809f17843c980a5057a0a0c04c804f0b6d026610880990ada05aa027c283050a013a052c4d70f260aa4455847b006200b40d283db087616da049c00f04e609bc1388643011a02b4306939f149e49e4274901b23aa057c048c45d1375023603a82af0c8609cc0428f6909ba3dbc22a826f001e02342e8845d15720b746cc88eb1bd23824726871b03ba1042046c64304e602147b484dd1ede47ec22e8090810b13742f086430f2602dc1cb834c80eb190c02bc00f0639006613780f2801f0c5c0468611032e179c90780d300ae16bc8f284eb062e0234995863701d2003c0b181650f55003e0748197011a0c5c31b8517241e015c8f286110622179c069847724ba127428c801902b609240b380a507960cc403a850b0b02021499582df1fa2003c19d8f6f019a024c06ac90905de318200cc08d062e1c649958d13062e0234995863706221c6428480d30c22065c2f380570b5e4c5404281ff241e11dc2c082491fa2076c0fb81fb092e0e1c0ac8bdd1c0a3c1c8cd801880af023418883171232015a069c3170622023438c932b212a01a2046c0f901a624640748197008e0c4407182b7062e003c07e815902b6023412181d123fa3ffc16e8eb901aa0376226831e81ab05340e4832d07ae34ec1f18a7901ba0be443c408d862e034c188891901d2065c02380f9011a03f40ac835901c60adc007915d23fa03547ff40fd856e03a465b82430181023607c81970622034c48c82b7134e14d418b8157022e03f4046913e81f30c4406982b7062e26fc7a9818d02ae17ac0468a0a81c741fc8528cdc81a704ec074831101a61ef40c689bf22b207dc168804701c609d4079c34b1415038e09d80e901a606340fb8047062226fc168869f0622034c4df82d104de0634609813b01d207dc02387bd02ca022c27181b881a7038c18b800f01a60c447ff80cd10ba0be4135826f10fa03cc01680f71dea0244081811f20d61162079c13b01d209847aa8ddb25c2045c04891eb24ba3bcc4988fc10ef21cd438980f309761314306890905de21fa079c73b0ac20714293852900d20f3a066cf691ac2395c64d80cd01e60a3c88e91fd03c2383a07ac5e9273d038e0ab89bf01a60c5c152800e81bb4a9c17c8f3e81ab2db4258885d1936395c0358def254e30bc09781e710b602d432a40d3827603a4188907f1f4e429414089e320aa0ae40f98c11212a0d2c0ec40cd9936395c6f7800d1ac1024e2778093191a378c6a78c8f052608fa049c0931ae617c46b54093859e24c42ca89ef001a32ca048cd71196239ac0068df8811b090c65b40858bb627ac279860680d7176453540698b3617da029c2a3045d01166838d55030639d201dc30509d900761218ef080270074042800f803a003c68580131846031c0c081011745004e93990d1003a004c5828ba302e2034c0688e89053e38ba00ec03b001e1a4401d8c23001e342c0098c9701e2049408681810cee355c3339253003900ee00a8e91160a049c01d8015008a3a040298e89205a0054748800f1a16004c64b921d21a202345d1809301ea00dc684923a80a70054748800f1a162c1486884f917460ddc1bf8338808b00ec00a800f1a1601146cd80cd2059011658290d124e62e8c6ab804506e213e2022ce89001e342c0098c97024a048a01dc03b001e342c0098c9701e2049408686710cfa4d2201dc0151d22003c6858013192e03c4092804907ba0f7c740810d0cee00ec8e980d48077003c6858013192e03c4092810d0cf61bcc00a8e9107be3a041ee8b0500d210642f78e51264e07ac0f083751c5e382c7a38353052a08ec2db401d82b22e8a00ac00f1a16004c64b80f1024a005400e803b22ba0564611870b174500ee00e8015001e00ea00ec00f1a16355c00e81751b3500766ab8015001e342c0c090b71845005600a8e89001e342c0098c9701e20494024804500a6355c0c08183184639e41888251015639445ef80d90cb604340888359003a19da029c04502b22e8c0078d0b0026325c07881250e1606da022c0151d12003c348800f1a16004c64b8d9b01ae08a407881250092043433b867302fa1ae43458e79032a091c12880ab1c16077c83883bf04cd00ee8278690803b0a2c0078d0b0026325c09280370092394480c8053015603640f58fbd249a0dac73e8acb1d3500561be80151aae003c6858b050255005600e8159174600ec1be80eb0286011c0ed800f1a16004c64b8125006e49cc6118e99018e494c1f686651d0219d487d810f002a3a6a01dc063003b2dcc00e4013802603e4009803b1d1203ac0078d0b028e06040c18e99184639e40b29027060d00ee02283bb0076004c0b2816314520e92022c01302ca0eec68781fe8077004c0ab8e991aae00ec06e81fe807701ac73e803b06e63a0419183811d360df4744841b06b2004c0ab8d5707ba003c68581631746) (ReplayFast.packedGroup 6 0x116c7764237a2560c7c23487570e420be443e864f0f6a219211ac3851e0508961768c28836331f484b4093860a184404985b9036101560cf84d309c6122c7d0804700aa066418c422190fe13fc48441c9839241aa109c94302b64da2096c6971da62ae421c8221175e370476b84b1188a194c0bf8eaf159a04b476583fd042504b66e0812d01ae0d7411282af1c35089601b81e10865088676981611b822b940bb90d1188908066228465187d06b60f0841082334ecc05f40e18452309c394904f216e0c92039c89b0232235c131855b00e6038448482ef01f903861a8818d128a0f140d5823680e703844b1807305ee4a6c48483511249038617d82f7035a242417780e0835b0c0449a40e18402150c131852d1e1a170c94b876b20c6088435386af0e2617540d68225190e280c07085628233046446b41b189ce00ea08cc5e7060a184408c81b11ea60eb49b5818d137e282c09c91e51eb906c61778908823308042a18263060a14b4121849f0232242415381b1035a33ac3b586a70d5e1c4c1128a030ac612ec6f992cf0e6e07147f392530469038692980e11be50a9e18282430232242402186a70ed63c3208ccf5d12f218442dc89630bce3d4c08c8f5d0c2216e459b82a703560632153c3cd04c614b41c1804309761a94354890d0e061d441a08541128e0f82121c243054e098c4bc852d0ab62424675876b0e2615040188924854f25e4121890904c614b4933876b0e2615044a842438bce0c149b58a0b031907ce0df88bc83b3179c7888031a14a00c204ccbcd0486026476a403186160a04308839d11ba3e9c7ba803b20fe148c107814b006600c45848aa518161e6c24e91e524ba07cc24681d880633e9c185803102b60c62151c20f070a12942e64031873a23741078fa702960c2c83f80330a463dd401d82810bce1844605879b063204ec0cc807523ca49741988a3b09664d0c87e803081030dbc0418081067e17f40ec4299889a083214bc5110a1e143487b85b725610a56251848108b90a4e22d81e2823f190c80a402f862a004a013c02f004e047c615413f827e058c0b28c730841039e22680e6834b069450742098412419a143c61308b62b5a08dca290235076e0a0852483072f3c5e2855d03b60a1c5f3818317ad0a1e0c381851989076e5e28bcf0aba155c0ed424386d60db422241c19a1a10e438a41a9823e0f4422481a90381030e39480c307a20e2a0f1c319050e078c86882451df2090c013816b02720b4408b428783c63bc418c428587e21692063c08f018e198c0544125824a31da115c44d27061dac38986f70a560ef47b9822b0cdd0a0e1418285172e085c5c54285843e086c6ea42839bca38a410c8b9e84d305940ab844684a73bb435b8ee082571564095413d827a094a0dbc287036e0b9a133c3bd0f81097e0d890070d4e22fc02184bb21ee22f212dc5071d7605441e542558dfa2064160870c845b08b46648beb030e36220d1c37b0345094e2f085ae80e70bec0398624849309e42f583032549091e0fb8dda848316d41418105078508fe019806f12b500f630d861d0b1a163c27d803d05ad03ae1bf80eb008d08f62f6851c84774b2439f4031806200bc117c4270b9908b65e3817b05e108763de827a834307dc1c980e5093615cc1cc81a084170fac2754041912a010445041f19266241c174889883bb128c2aa41db9abe35642ae8d468167095405983470f3106f60cf81f114164d9c0de41d18a2a4e220e0c32d089106fe17680128373055c08d41b7841e00ca0d2c4e90b09066e0e084b8828b156c15f412b8416167c28d825a824f0a0c9ad41259bce377c1498e4a8237057c056410d9a5a371c3be817d07d23ad2030c537074d007e086814100a209c4137804f003e0c4c2b884090696018428f84ad18a901861bc81410a4a0e8a00fc14104e21494086804f081201441c0800f14a6018420481ff1dfe05041f783e708b634ec309927b02a2007c966410d828205a4028838106f209c4292800f0a6e425c2be86410a6e057c1d389e10712116c25689ba804300846d1410396c62dd40bd8b7e820303640688baa81fb19140094025804a051207cc12f2095039e10182ed02923ccc21782d70e2e163c3b6861e81a73ccc3b18fab085d006e321801a81974a34842816a80371e5c00d8455117a0f9406582eb0025032e22a88bd09ba03cc42d88bb116a0bb489d401b8c86115426e85e107ca1e4c02780f30bde0c840c78549085a161430680d3073e0eec206801b1ffe039c16e401b86421614114801b02ce056c1ca9385216e116c55382a711c1006e792855103b60c84585938d0b0a066411480cb01823c942a88321271a161400d815902c603e415382bd2402238207ccd351aaa37a464a800d1c99006e0cb819900361f0c8ef401b82e22e3400d91dc81970f74223844102ae45740ac9201247e1c8c07c80fd01962e5207ecc0901a22d8207ccbd101f232146798e4f1c92049449f40f997a22c8c1648f650d821b0c0cd867d1fce4d2408d90dd16dd03d61eb8330809f013c079c305203903a607889de81a7168c2d540cd85e6015a05dc3a1137d02961bd90f481330d7c33c4093860a1b4a02bc057063502360258b4c810b184c05d407582761272027c64304e209cc03a804f01ea17a42d1860d09d218a4129860e809f)) (q (ReplayFast.packedGroup 6 0x13400380590626004c006805b02c2057402e929100720e642ce935c80bb003c54b914d1416043450a8c53176a118c14781ac80b7003c3d44039a5220682006c313001e3dbc645801f02d204540ff86211da5001e007831319b20c0c8d18dd30002013402c83130026003c6388c8b01e2277c0f781e11b9a36042688a0a800301641898013001e001c6be828d00b60a74638803900ca019c0008b8906b2079c17e800d223a03c466c80e505b9016e00780070626016401c806500ce00045c4818d02ba23ec7b487a8800335f40f38013051a00043684039831a01640078313000e35f40f38013051a00e4182830305fa3ffc02d821f171223ec2588bfb00ba195405a8545117901760978d371ed231c202dc2fd00260c0c6be81e7051a0bcc42d8865040a01746c0805b217e08e425d86930baa3e8c3618777058a0b1c38781370dfd01762a581c505ca1abc4c0405b9b9a35f40f38013051a360402d90bf04721a4c25086c31b660b141638d3700ee4132003c059013e079c1898013051a04cc182800f06060bf40c682c51ffe1b0c339805f00ca035c06780c9000e01743d482e317b205740878a1480bb0fa48028bb8800f04cc0f3828d058a1b0432b82f304c20abc003821500ba06740e381cb190e3db47e0405f80b204cc0f3831300260a3416286c30d261b0432b86c7060600e4179800f0822000402f82af015212c47de8359018603946a2819d23c2072c23f849f09823e7c0fd8f6b009e431a072c2fd01fe025c0b081550712039490191fb07d61102072c3050626003c0568ed3023a014488340c396d22ecc5c98177033a47845bd81cb2406130439c835f175d02a615580df07d223ec59084d502d62ecc4e581390939017e02c831301520fa447d805e8153003c3d482e302ba044450a40018d263f9c146821f000202a204fc313013e0c4c009818d00b20abc67780a71ed231e2053c28f0221027e66f817b02ea30041f48d4080bf2de40ba8b7a800f04cc01c828d058a1b0c34981b3217e001c32a80c9019e017660288fb1725016e6be8d8118e226e41a290be801b31c469f800d1af90166189805d173a003c6c7805b1cd623ec60a81771a9e480c1898e63001e363c02c805b00ba2e741f4809701fe30540b080c91cce11840ca868b0cbe0bf40aa842b089d01761898add001e363c18280a703fe016c735805d159a398c2308e67053e30540bb917f1a9d0176901816b05562b7409c80f71cd616f424e405b99f2363c187817507d2353a02ccadd026a316c5f085a71cc501360fb80e4804308045fd4009826604dc6de40059a0e39d40be8d9880070754001801d000a42dc1578318800b000c0028251243a007418c4005800609440ea82b5000a009c1ee8009258a075c156809f003a434402f805d0056026c0db81a9004248ac07982f9107605246a689111add008602d805d009a38dc5d48e591ac6008414582c50d863f9c2988e7e8043013471b822903aa47f47b48df100b23282002c00303ae07340ea82b504a2001402e804d251a0084015809b06ae328472c911d02020a2c6ed402183aa002400181d7009a02fc90e808300fe0d548428d6302f236c2004c00303ae09440268e9f00120d541ab80832559002600181d7009a094474f8f4b161e075404f840d003a43441ee83fb09d60024015922b04ba47f407c40099d3a027c206800900b6487491a80212459027e00181d5013e0abc15680c31ed204241fa8d2f25461ca2084c04d194239640268003000a017488e829123fa37c2061c1d5013e3da40018e5f013e001402e8ca7223a0a448fe8df480b3016402d805f04320c3204fc0b70006075402682af055a0ad4061809f0e52075c3028d2f16860eb2061c0b716563b1c23b820b2565027e1fa8b4307fd000e00190b7009635fc001804d1c22075482790050e52419c6a180c31c2a0fd470c84651f0620cc0a487e2813b156c3224003809a012c70890d10606000c90e802b013a027c0078ddd04ae44842e7825d074d000e0258d7f06063834084804b21a22e44114800300ba40f46ff875504363822084c1791a8504066b18e59194200346f840f980b2016c7188e551d5a2e946f68eb71bc208642f885c881e7012c02689311dd21fb206cc88111e625047e388bc812b328c901819a802b050c21080f30286003c0cc837d08120dcc1bc838106b2025400a813f00ae17fc0808171045204f48688b7d08ba1d040c18bcf178a107c08480d91cd203e46a6413d827a04640e841718812005402b85f906fa0dcc1bc8381011205c40d892f282e3336c1134101802a10240c7840d001e04fc04a838106fa0de40a181990552040422881708203022422b833d051209f40e189cd154e010411b82dc81e705640ad8c72812b005420480638c7e015a00ac3150572102400a8b0b07020e7c8358456802b102400a80f30bb60c540a1863508422d941bc81b0802b04fc0cc8409054e0ae417e8315001e050c00a809502ce2a2c0318231034a0e7c221826303e1025618a8015001e02ac20485ef057204fc0318b0b06b20e041bc8c9d020239747368d4f173a07b42ae8094820302ac08081eb057a0a3c09782cb0d861b1c3398fbd000a245215ec0ab18be2ba404a8b708573056c0ac8c7316150aa632181a4854f050c18a854d1469098e22c8dfa8487) (ReplayFast.packedGroup 6 0xfe1a890a5120e226494d88d48073001c169802785da2262003c007041a0f442518907268224cc9af84530d6a2632003c20d03fe00fc4838027131a1ad40038932804f00fc48385c300720c148568409129e4d04499827701c223542ac88991e1a089401381470a720b6201fc96106a2484c499898d05f2175c31387751d0a2262012c025064100e61828062806f49fc1348cba804f20844bf803f1131008e32280950f0900869718406803f179431d855903c6413c00ccd99183e05fc73a400b84de09cc06080190016007c0af8001001e264a00cc01f00024a347b48139031a0b4400c8050803f002c22880210002003c1498025137e002c228804f03fe15dc2b4857b004209bc1388001001e05841278b5f004e1dcc01c803720fe09640a780e3003e3bd4030803308b62db46c3833b064e1c5401187fb0b9a0264147808d09262eec15a8e18807303fc08389a7056e14d489f40378a6e05541f9845b00d9009e0058451009e00940ff85690af614dc00084090bda009c00f815507e601b490189a6803f00042f6802704de013c83f88dd070a0a8c8bc80688017013c01281ff0af6008429b826f04e600040078617271602f40058fd50c72007c0b685ed004e055483f88dd045e0e12005c02108b614dc012857b27160084027800f0c2e15a41378001225a088c00588cb0422069c034823c804b000402b40218002190402b401d843a09f2008c1ff22060bb45e1400d9c4209fc14780b0800f088c0a98189080500066d48007055e01641898013001e12c4006802100220bf415585a70542001c00081f70c56016418980131dea007401691eb1fc223941478cb08023016400783130022001c1578013096200340108dcb000e016400782af062636040f08013006e34fc012828f266900de00382b305560bf402c800f00020abc1898d8103c237042588305006e10e40b080491912057c6e6904d18e20db43af4037802602b405383f9010e31c2012c02518e100460078313002601640038001055e12c40068021060a03240bb8039006e042c1478011014e15d40f08d451c3a387c17e82ab0566012421e85b3091e322a024cc6d08b21edc1fc83d480230c4c0648d6b00b2000400382af0626386c0f08eeb00260a3c0858037026607dc182800f137e447432a8411058a00441ac812d0d8219a407686571d96011c0e5811d068623fa01cc00d00b2003c1898013000e0abc2588021009200e465580251dd5012e1fc80868093003c1898059000e0abc00681ef03c2351463d8e1d1c3e4a3409c83fd011605740af8e131c2e2e4c769824c807300340bb80c9062612c401c8c5f196201640998001060a0c4c4df8049032a11848bf8cae80931a3434786c523a6417464f8acb196500e6006817700b204cc00783130026001c15784b1004204e401c8d7102ba057c5d98d950e5a1b3c0458ee08073001c012c13923ca021a010c6150c262a045578133019205dc0f08a5b16b603fc0aa9203012e2d244e580a7006a286c946815f07fa2d4c598846111110036181800f062600045fd89f70092016400382af180a078409984b103ee004c00685a70c5600745df8c3f186e00dc1478d96801b003c5fd89f70092078409984b103ee31140538bbf027200945b48035004203b49488275008e0034627855b06b230dc250804c804331145fd84b1187e00841b48ff8804b003c4fb803902d200940ff4049991200e454b401d87ea43bc2aa802d1de900364fb928d07f6021a003c3031de20164189800d003a33940f0804b001e33640038b79019e00d469b8bd9009210ca026c5f1099d0126006830300020c4c0268d23252234cc024836d1a5101260268d2303ee076c02489bf1651013651e836b06c634cc68d80bb1595012651e81f701da4a4413a8d330ad60e441b38d1a803b000460983130606282c51291fd05160bf400789bf0562003466c800716f2033c01a80591a6e01240f782c50d8e1c7468f801d09623b242ba8c351a5101266098d3300b613444d0400d8606000402c8313001e003402481ef009a282c60982b105fa05d402d83e9134213446b9405ba3fa02dc0cf8b391d921ea45fc81b51eb6092c21f404d80b201240f08313001e2ed418980590092078418181ef1c3e2abc00081f701be09d467485650a2501261898059000201247b7828b1916003418181f702f6016c026827480b7003c06280df01da10443d4805d18a5012600680490606001c007831300b234dc00081f7002601345848aa504ea2b4406280ed01d205ec17187a918a6285401a805b032a0176231867e80b734dc346868f0d76493459c84911865013600680490606001c007831300b234dc00980e9009a322402d841102f60b8c50a8035003e1954622802106da4a4459c405b84e60c0c00081f706260c14007828b23fa4184669845d0b95013613980c0801b0c0c003800f0626016469b8ef1001e0c4c5c480351502000402c8c89001a01340f781e11b9a36040cf91fd18260ac405d89bf05360cd2026c00f06262e2401a8c89001a36e45fd808f009200040268dcd00b60d741b18db31b5e0c9c871405b806a48e2026c00f062636e45c48bfb191200d402c86bb05990036024800103ee01641898013001e03b494882751b9a07bc0748c71003e3704826836d1ec9001e18191a30002))) (q (q (ReplayFast.packedGroup 6 0x28c1dd86131da601d47988051128e040a011c033013e0eec1c4845120d6011c0ac910507520e9400781ff077a4764939815713c6028c31b862d0c6618fc4138023121a3cb44a3805b0aba01647158ced01d2320202dce8f1cc2349c0748ca8808f00948358151029a11441dd8033013e028c01886130c5a18cc02383ad210a018c05d8127084e03d40ff83bd0382081c44384c901a9011e019863320d6114404f80a3077607fc12a8041a07a0c62019d35f077616a49458451006607fc1198159220a18ec18a86348067027c051845125160f5c2d485b50b4200c4305803302b24ec40ae863902520a8416e403387120ea405283a4804f3e9c0a59341004e13c417e800b03b2010404e8007008e055c0cb803308b239d464c8e31241a3952023c1d9004e0bf446e934108b6082402e404185fa015a013c0ff004e010409d89e30067055c0ac800f05fa4d04211819911ba056c83f803300de148c17e907f050241941a8800b22220f8c02384290d9a073c8fe88ab050601ac8958cb91211010601380ff05fa0a04852907f11ba02ec2f682a3025d009e1a8872b23fa115417e828100161854832907f11ba3dd41078f6900d6009c0078159050621a2005c61505e64294020828120fe3e9c46e8f75041e002c22a84f10e56009e2f080ff017604bc08e806f004e17f2005c2f30082076402d800b0ec20172005c8dd041e148c7d382f320fe0a0402090a501fe02ec2f6800b047e04ba005c2f320fe23741078fa701fe00cc19388dd00b604b4179907f041e3e9c07f8033008242940ec832b019a166c038800b08020312066cfa700824294179812b01770314038c0070631016e7d390a5209d01060968fa702b6065c9a08351214a457414082f320fe003c02d80412256047a020c2f3019a0a047d381970d9a0764020809d025a41fc46e820f029600cc0ad819902b2003c82a908500de01c402380bb268501c6291808903ea03948ef8327210e100202dc15702b204444e6874f0d7e1402020c12d032e4d041a88fa702b20a0400790a505e60764278872b0bc2016c84291fd00e20bec2e389cd008104b69a0812c825f41f418c40c5a10a031418c412d83b2116a095c2fd046904960f280c681df1d94106403f807e056c0774123841a043c0ff85bb076a039c441410f92f200c449a820d029211344c3810e821b01e430d4103a63e34a46b590b703023112080c131024503ee2fc810107a9017602e85d281bf0f7c4b140d7896e1d12004c00919ee3632067c45d019e0176393856e8007000c0f1805d050a0fc4335405d83c6264c77880df0c7e117413585e88007040c00180fb207a331c30185ef045a017408b80cf083a043406b91332599035e11681ef022e1bf43868bb707361be46668c2501ae1dc2086c28b051e4b341cd4103a07a331c2fc85ff02be040c8fd920307ea26fc11a80190f9a091c79b88e48207057c81e8cc70c0617bc116805d0dfa045c5db839b03de0dac14782cb02c21b1c081895f0df22f2a067c45d0ba500d689983030219000e07d809d0202180c09291fb240603fc1fa83eb1faa11f40aa93330006025c2568f69050e29ec4e28b2b16ae0a2c09980cf006a0d842f9412582de34d40b690d114aa12b207dc0a32676028c092863307e200c407d8689258e1c32092c1250c6200ea092c0a30bca00c43088f5d0c76078c6a48c6d133e049499985fb01fe37f2092c5e50c2212b40a0840b0a7a18f207dc0fb01461794018861107e218cc06e80b70bf605040928c730c7904968688d5a81bb037416e40fb814604941f8863301f602dc08b90d109b1049605185e5006241d409280b709b2468c094c305003104962f286111faa17ec25684791c424eb447740fb814617940188611071e0fc4319846b0bf603ec5ed93ad022f1a546bc8116801304cc0948009025e29ec66a85a718dd047e7588c47030e34aa08dce751a0e061c60f411797da332a08ac633002504460ac81bb1399043e0698504821b09e4506405f8856113412140318ab600c2011c55b00bd002e2ad8022800f002c003410b852e001a024c049000d04260de8006816702cc00340fd8ab603f200dc01b000d04062ad8dd881f33ec400340f78ab6344207ac55b09e903ce2ad8b8281e3165c00340ed89c2001a072c5c1000d038e2f1800681c3156c5b240c98ab640fa062c55b1611030e2a48006817b136c00340bb8696001a05ad30b000d02a67db8006814f1d0c003409fa656001a04cc2ff000d02569818006811b156c79d408b8c86001a043c553000d02062a7800680ef14dc00340678792001a032c3c7000d01862c1800680b74d0402d8061000e0e747028fa7028e056c0ab8065024a0a043a7872a80b74d0418c845500c2001c1ce842320fe185414082e11e023bd45848aa5028e052c28c85231c0a045c032812500b61cac278917918220484040823e80cb22ec38888b280c3190c02b405f8912068a02eca7714e5016e0a581610066096429c833b16123bd41d3808b093101667118ce7030e301a028c0150c11013e0ab811a809b184409540498016047a01fc24101dd00e61c680f48007000c58e402783d20482003c039131a00c44998007004e11340ff4027800e0524013803d0ec63eac7938431085e2552013c027007e00c4499403f931a00e601f80391265) (ReplayFast.packedGroup 6 0x1f043bc87750ef612ec389864f0ca2158c236801d081a4bf201cc52b00723fd40ff4039804e247c6fb81fe803b0a9467588b08017002c17c88bc802314ac99882f50096420c026400f808a004402c8095004e024407983771d7e003c055814500a23bbc0f68199011a3b440708eeb1cd604dc00e8bb301a21e9200ec14500a22a34048816702c602bc7768093003a0372008c09508a24d04022809101c2024c01c8fd500223baa01cc451008a020c079838902b20ddc1d585390b9a0664046803902a2184c010843d095101160ff8073077a0254013809708a2020c0ac80930efe0e9404788870666125403282ed0089025e04a807300b202440078dfb032e07fc04b924f04a5025e0b3815b02ca493c5d98d7119620404775408f91160bb449240738122025c041802508a202440cb8199001e49cc0ac80ab012630fc3bf83a51756023c464821b1c2e225451d8ee303da1324988822900e5025e02c8ee0812b02440124005800a233202fc00500bd024e00280fc8123001404e4089800a0362042c0050d65020e002938480a70014029407f800a0f1203ac0050c2d01c600288c280df00144b2406d800a3ffa034c00524f5019e002888080cb00144934063800a238a02ec0051289016e002845880b3001422d404f800a22ea026c00511f9012e0028874809300144314045800a2232021c005131d0106002890a8077001444e4035800a24da019c00511b100c630985a10b520f442d7402f810e001c1819363006602d4033806501660d1c27c852101f100b601680070116021c05a80c3004900b60ff802d005e220c18487130a56009c11483bd1ada150429f88790f1e1e2c17c90b9157606440c981fc805f001401887bd005a14ac0ff802705324e140a8887911060be413384bb005d00c6016801f10d100b600281ff0a7e005c2958027003e247c7fa802d06121c4c6b684bb11ce1ef4106938502a200be13d8022805b14fc00b8027003e239c00281ff08960a649c28151005a01c422e81b9204a164a016c1ff09460a6200fc5c3005a0bbc013802f0d6a3c343b18efb1f8224c401a803110224e84179853f1e1a1dac3898533003d00d60138f0d0ec63bec7e089310ed61c4c80382ef0a660c0c01a853f03a6016201ac28b21ee025425d88bf11e2188c491401f803e074c93e89388063009c35a8fc1126201dc024402f800a00b42e181ff005e039c13b8225028e4e14106402f800a009c49b402d804e21e400286b5113900ae00288770d6a2232014c005001202b2011c18d06064b72010c00508b9007e1778f0d0ed6401c12f8a45126100665018043097606ac67e40158946077476e85e1003626fc08987c5001204842ee8034800b001404f400d80ee0182002c01500260c140ff80190c5e001431f801f001a00540109157022e008c228873e804707040a29084804300c408781230b7608341da891e80330014006801500310016014800501b640ea002c029003e00c4827903b16e6020c03f8023275e2e349d68107020a00142f28020800b003400a84570009008e006801500464c847388d93019605f46804029801a00540f1802908a643443588bda805300340f180150c22434422b8bdb009605aa00fc0a3001a00540148305003d00a6017863f0abe028c006801507e218cc5ed903b022d003600a802d022a0054031802d0332065c018802f0c5e18b4014802b0146115c011803b0dc603dc02883770712114401c927103fe00345e1804119f639bc5e480de808307fc00782f50ace02140508c2a807730647388c7f030a42146a9402b805600b4229818f002a07fc29580ee8057018c0168453006207fc0918c648053018c016802908a6487400790b7009a149c0c78015006207fc0918c6501dd00a690e802900560664016802f0c5a065c08c8457039216d415d402f802a004a016c015005e00547ae8063001e065c30880450bce4b1401d80410b5e45646568069005a022454684ab1925010696282130081011600a811b24e6011200ac0152426024c00a404180c6043c0188123117a16ec02d401580620a92006ce731a06061c60d4009814601c422c801500ea01040008009001a2b5c57d8ac114f628dc20281eb02f627c4868904f16e62714114806d04360992006c01500de010403880a300ea0024000805d013a005413f8c0d03d626ec2f785f90bfe180c2538b35001a013c04b802702a9013e7108c0d13760754342890502e6086c02791090e5d003613f8c0d03d638844dd816102be1a14482800d0162086c8c4405d80ba02743018be31505017604d802702aa041c08280fb0139010603a8015048a010402e407580de005405191fb00ea169404e40759c0e2954181872880e300540518613081201c403a80250b4a024203ac0711e56102400a80a30d4201d4301845d17c609140008a8280eb3cac3508075002a01c4698407581461172038cf2b02a202fc8fd8f2b0812005405180250c06117406780c9166a00046068db50aba1af2037c015004901ae79c87d680b708340ff822b123d016629593a124ca258a01ec149089a034c01e4051951a03aa023cfc112620be449790b112ad00ce03b80a680474c5c0ff802307b200cc21b843d0b5216d42d08613008e18cc11d863300ea0aea023c09f077a008c1ec8033086e10f42d485b50b42)) (q (ReplayFast.packedGroup 5 0x547a48868802b009c00888e68027004c85887750c9e009c35a8f0d10f1004e00080270022000c0458909003e014c00988bd0d6a018a009c01510e6004c3ba40158002000c04580428027000400880030116242432787831e1a088402e401189460032007c0010006022c03f8f9b00750036106800f001a07fc27b802710f214cc7fa891e801f0a640ff400d841a009c01a81ff007a009c04240058002009c001808b03fe003449d807b05320be400280010006022c124807d268a227a006c001004e000c04581ff1bee24d2001c025000200bc00080030332065c00380ab001a004c05a800f01da05640ab8bad171d003e00080070156000c0098217001a065c03b80b50106018402c80eb03f237e2006c027000607cc29d8517004e000c00680b9001e005c48f400f804e06fc032400d833203040018c4d00b200345b4815902ce01a2006c001000e02ac10d80128007000401381990006003404380810182003c008805900420f4442f801501722da400c8013052a01b200cc001000e02ac0cc80c1004e063c023800b0ef61a1c0c5801316ce305200ac02b052a219a008c001000e02ac6268bb3018e04940ef8df902123872007c001001a066404380c103fe145c0ac816700d2017c02c88611f722212006c0010332065c003800d00ee038c05a80bd03f203b444a803b004e000c02387750c9e40840c682a4801b000400640059276227c17b88da8007006c000c00503fe11340008003004e02140198efd006900160018027041a003c002801d0095003e00a800e800b0004001800500da1d143b586af0032008c008804e8033000c03680050e8a1dac38986a70002003c03888bd00320222011c00300da00143a287631e4e00047858032803b000400180490f62019a004c06d007600d442780408003000c000801f0081000600e80010012003c00e800121f202dc007826d04d617a482b8001004606343e28054803b0c0c00790f9137e003c18c81970332002405b816302ca007451d9057039a17a200ec00f016e0e9407080f306fe415a004c06b001d000e00e853f00060024007838908a200b435a8017005221a2016c53f00060024007802d27421dd4327838908a24d0443c8f0d11ce00a60148037062a01aa016d3411252005c447400380720834001800f0b8e128c22892d504b5000e00182f30d561dd432784a3004e0a9406b40038006007601c820c8007000c016800e800714ac0ff853f001e009c00586ab0ef21c4c00e831904c2158c1dd805708a2000c40c401d83fe003c2ef853f003a0ef448f8017110500760c7801d00170bec005401d83fe14ac29f800f0d56) (ReplayFast.packedGroup 4 0x800d0006022c20480050022001c4df8075251a057c3ae82da800f000401381ff000e0a641528009006a00ec020800f040614cc0d78763028e3c9c04c80132285002600080030116003401382a500f23e040048f9b0a661d8c2c38efb0c4e0be448f4009804e21a435a8878800f0004001808b004e001c152810c800f0004001808b00f20044013800d000e07fc3b587690ec61db4803870f1df6194423383bb00123e043138fc105e6002c17c8931015243dc08584bb01e223c2004c01103fe1db432884690ec63c9c0138008802300040068003011607fc0378f81004e2f0c17c86271d16440a002c001004e0034001808b03fe005400b806f178600446fb93990009005e0008017001a005402d8003062a022c20480071d1a397c71e8d25153a07ac0748157194d005e000800d002a016c0018197011610240038555210a3da40088d691d1a397c71e886d194d00560068021002900460008027001a000c04581ff00222eea00ac003062a065c01f935f006249b2008c001001a000c04581ff00de1ad45e1400d8022009c006801500820be44734015801a009c00f800b002700cc17a8034801b009c0068013003e00cc01a92930a6600ea009c00d00220102006c011001a0f4483581470026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27363 : (runProg 6 (evenMask 217) (s27363,get4 s27363 0) p27363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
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
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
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
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h47 h62 h64 h78 h86 h91 h92 h94 h96 h102 h103 h106 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s27363 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4540 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1027 53),Z6114,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2236,(R Z6958 u64 64),Z2236,Z2236⟩,⟨Z3092,Z7576,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z169 68),(R Z5114 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6348 u64 64),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2576,Z7113,Z2576,Z2576⟩,⟨Z3425,(R (R Z7753 u64 64) u94 94),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5374 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1583 96),(R (R Z6565 u64 64) u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2729 53),(R Z7251 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3696⟩,⟨⟨(R u15 Z716 15),(R (R Z5776 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1864 68),Z6785,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2908,(R Z7422 u64 64),Z2908,Z2908⟩,(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4575 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,Z6178,Z1098,Z1098⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6999 u94 94),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3211,(R (R Z7633 u92 92) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z218 65),(R Z5171 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6406 u92 92),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2623,(R Z7155 u47 47),Z2623,Z2623⟩,⟨Z3505,(R Z7781 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z541 u79 79),(R Z5534 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z6626 u64 64),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u117 Z2750 117),(R Z7280 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3759⟩,⟨⟨(R u65 Z843 65),Z5962,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1968 102),(R (R Z6845 u47 47) u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2933 121),Z7457,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4656 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1160,Z6238,Z1160,Z1160⟩,⟨Z2342,Z7027,Z2342,Z2342⟩,⟨(R u96 Z3299 96),(R Z7682 u47 47),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z5232,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u91 Z1393 91),(R Z6484 u47 47),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2669,Z7184,Z2669,Z2669⟩,⟨Z3581,Z7818,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z587 68),Z5576,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1765,(R Z6678 u47 47),Z1765,Z1765⟩,⟨(R u53 Z2809 53),(R Z7319 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3803⟩,⟨⟨(R Z915 u86 86),Z6016,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2052 u38 38),Z6901,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7482 u64 64),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩,Z4258⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5065 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,Z6302,Z1182,Z1182⟩,⟨Z2467,Z7068,Z2467,Z2467⟩,⟨Z3372,(R Z7725 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z367 68),Z5309,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1496 u94 94),(R Z6534 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2705,(R Z7217 u94 94),Z2705,Z2705⟩,⟨Z3635,(R (R Z7841 u47 47) u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5757 u42 42) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1828 4),(R Z6721 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2881 u64 64),(R Z7369 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3868⟩,⟨⟨(R u4 Z978 4),Z6066,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2211 u47 47),Z6926,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7520 u92 92),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z4384 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4552 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1064 117),(R Z6130 u94 94),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2240,(R Z6972 u94 94),Z2240,Z2240⟩,⟨(R Z3101 u92 92),(R (R Z7594 u47 47) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z5143 u86 86) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R Z6362 u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2598,(R Z7123 u92 92),Z2598,Z2598⟩,⟨Z3467,(R (R Z7758 u64 64) u94 94),Z3467,Z3467⟩⟩,⟨⟨Z436,(R (R Z5379 u42 42) u106 106),Z436,Z436⟩,⟨(R u91 Z1590 91),Z6578,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u117 Z2737 117),(R Z7255 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3727⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z5782 u42 42) u106 106),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6792 u64 64),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z2914 57),(R Z7435 u92 92),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4148 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4580 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z6194 u94 94),Z1129,Z1129⟩,⟨(R (R Z2294 u106 106) u112 112),Z7005,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7643 u94 94),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z249 u14 14),(R Z5184 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1378 91),Z6426,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2645,Z7165,Z2645,Z2645⟩,⟨Z3534,(R Z7786 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5542 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1692 65),(R Z6642 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2754 53),(R Z7286 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3776⟩,⟨⟨Z859,Z5974,Z859,Z859⟩,⟨(R u102 Z1974 102),(R Z6866 u47 47),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u121 Z2937 121),Z7463,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4190⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4676,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1165,(R Z6254 u94 94),Z1165,Z1165⟩,⟨Z2347,(R Z7033 u64 64),Z2347,Z2347⟩,⟨Z3319,(R (R Z7690 u92 92) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z339 4),(R Z5262 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z6494 u92 92) u94 94),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2677,(R Z7191 u92 92),Z2677,Z2677⟩,⟨Z3586,Z7825,Z3586,Z3586⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1789,(R Z6688 u64 64),Z1789,Z1789⟩,⟨(R u53 Z2820 53),(R Z7340 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3827⟩,⟨⟨Z940,(R Z6026 u64 64),Z940,Z940⟩,⟨(R u102 Z2072 102),(R Z6907 u94 94),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2976 121),(R Z7486 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4276 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5078 u42 42) u86 86) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1208 u32 32),Z6314,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7074,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3378,(R (R Z7730 u47 47) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z377 68),Z5331,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1505,(R Z6542 u94 94),Z1505,Z1505⟩,⟨Z2710,(R Z7228 u94 94),Z2710,Z2710⟩,⟨Z3642,(R Z7845 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5762 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1836 4),(R Z6730 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2894,(R Z7389 u47 47),Z2894,Z2894⟩,Z3876⟩,⟨⟨(R u4 Z986 4),Z6082,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2217,(R Z6931 u64 64),Z2217,Z2217⟩,⟨(R u121 Z3039 121),(R (R Z7528 u47 47) u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4562 u42 42) u106 106) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u86 86),Z6150,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2259,(R Z6983 u92 92),Z2259,Z2259⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7615 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z5149 u42 42) u86 86) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1302,Z6382,Z1302,Z1302⟩,⟨Z2602,(R Z7132 u94 94),Z2602,Z2602⟩,⟨Z3488,(R (R Z7762 u64 64) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5403,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 Z1640 96),Z6594,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u117 Z2741 117),Z7261,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3733⟩,⟨⟨(R u15 Z765 15),Z5829,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1951 102),(R Z6815 u47 47),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2920 57),(R Z7444 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R (R Z4152 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4604,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,Z6210,Z1146,Z1146⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z7013 u47 47),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3246,(R Z7657 u47 47),Z3246,Z3246⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R (R Z5198 u42 42) u106 106),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u91 Z1385 91),(R Z6450 u92 92),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2659,(R (R Z7171 u47 47) u64 64),Z2659,Z2659⟩,⟨Z3542,(R Z7791 u47 47),Z3542,Z3542⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5546 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1706,(R Z6652 u64 64),Z1706,Z1706⟩,⟨(R u53 Z2760 53),(R (R Z7291 u47 47) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3784⟩,⟨⟨Z882,(R Z5989 u94 94),Z882,Z882⟩,⟨Z1990,(R Z6878 u47 47),Z1990,Z1990⟩,⟨(R u121 Z2942 121),(R Z7471 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4214 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4694,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1172,Z6278,Z1172,Z1172⟩,⟨(R u102 (R u78 Z2383 78) 102),Z7038,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3337,(R (R (R Z7696 u64 64) u92 92) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5270 u42 42) u106 106) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1469 u61 61),(R Z6514 u92 92),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2693,Z7197,Z2693,Z2693⟩,⟨Z3593,(R (R Z7831 u47 47) u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5714 u42 42) u103 103) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1814 u103 103),(R Z6698 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2834 117),(R Z7353 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3832⟩,⟨⟨(R u91 Z954 91),Z6038,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u121 Z2121 121),Z6912,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),(R Z7501 u92 92),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4295⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5083 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1226 96),Z6330,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7081 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R Z7735 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z389 1),Z5337,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6550 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2716,(R Z7237 u64 64),Z2716,Z2716⟩,Z3651⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5767 u42 42) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u68 Z1851 68),(R Z6747 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2900,(R (R Z7396 u47 47) u64 64),Z2900,Z2900⟩,Z3880⟩,⟨⟨(R u68 Z999 68),(R Z6092 u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2222,Z6940,Z2222,Z2222⟩,⟨Z3072,(R Z7549 u47 47),Z3072,Z3072⟩,(R (R (R Z4516 u42 42) u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4568 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z6166 u64 64),Z1088,Z1088⟩,⟨(R Z2268 u42 42),(R Z6995 u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7624 u47 47),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z5153 u42 42) u86 86) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1322,Z6394,Z1322,Z1322⟩,⟨Z2609,(R Z7142 u47 47),Z2609,Z2609⟩,⟨Z3495,(R (R (R Z7767 u47 47) u64 64) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z493,Z5409,Z493,Z493⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6614,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u117 Z2745 117),(R Z7269 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5867,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u102 Z1963 102),(R Z6826 u47 47),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2928 57),(R (R Z7450 u47 47) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4167 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4634,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1155,Z6226,Z1155,Z1155⟩,⟨Z2325,Z7022,Z2325,Z2325⟩,⟨Z3260,(R Z7672 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u15 Z301 15),Z5204,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R u91 Z1389 91) u92 92),Z6466,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2665,(R Z7178 u94 94),Z2665,Z2665⟩,⟨Z3548,(R (R Z7795 u47 47) u64 64),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z574 68),Z5553,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6664 u47 47),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7302,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3797⟩,⟨⟨Z899,Z6002,Z899,Z899⟩,⟨(R Z2003 u47 47),Z6892,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2946,(R Z7478 u64 64),Z2946,Z2946⟩,Z4242⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4727,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1178,(R Z6290 u64 64),Z1178,Z1178⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7050 u47 47),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3353,(R (R Z7715 u47 47) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z5276 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1473 u61 61),(R Z6526 u92 92),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2698,(R Z7201 u64 64),Z2698,Z2698⟩,⟨Z3613,(R Z7837 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z680 78),(R Z5749 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1818,(R (R Z6706 u47 47) u64 64),Z1818,Z1818⟩,⟨(R u117 Z2847 117),Z7364,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3860⟩,⟨⟨Z966,Z6054,Z966,Z966⟩,⟨(R u121 Z2128 121),(R Z6916 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z7510,(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4310⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5105 u42 42) u86 86) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6338 u47 47),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7094 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R (R Z7740 u64 64) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z418 65),(R Z5369 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u15 Z1569 15),(R (R Z6558 u47 47) u94 94),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2724 53),(R (R Z7247 u64 64) u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3686⟩,⟨⟨(R u15 Z708 15),(R (R (R Z5771 u42 42) u106 106) u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u68 Z1859 68),(R Z6763 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2904,Z7407,Z2904,Z2904⟩,Z3884⟩,⟨⟨(R u68 Z1012 68),Z6102,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2228,Z6944,Z2228,Z2228⟩,⟨Z3084,(R (R Z7565 u47 47) u64 64),Z3084,Z3084⟩,(R Z4530 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4542 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),Z6122,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2237,(R Z6968 u47 47),Z2237,Z2237⟩,⟨Z3095,(R Z7577 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R (R Z5138 u42 42) u86 86) u103 103) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6354,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2581,(R Z7117 u64 64),Z2581,Z2581⟩,⟨Z3428,(R Z7754 u94 94),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5375 u42 42) u106 106) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z6566 u64 64) u94 94),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u53 Z2731 53),(R Z7252 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3719⟩,⟨⟨(R u15 Z717 15),(R (R Z5778 u42 42) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u53 Z1885 53),Z6787,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2909,(R Z7431 u47 47),Z2909,Z2909⟩,(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4576 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,Z6182,Z1099,Z1099⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z7000 u64 64) u94 94),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7634 u92 92),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z5179 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1338 u92 92),(R Z6409 u94 94),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2634,(R Z7160 u47 47),Z2634,Z2634⟩,⟨Z3506,Z7782,Z3506,Z3506⟩⟩,⟨⟨Z546,(R Z5536 u103 103),Z546,Z546⟩,⟨(R u1 Z1663 1),Z6630,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2751 117),(R Z7282 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3762⟩,⟨⟨(R u65 Z845 65),Z5966,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1971 102),(R (R Z6847 u64 64) u94 94),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u121 Z2934 121),(R Z7458 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4175 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4670 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1161,Z6246,Z1161,Z1161⟩,⟨Z2344,(R Z7028 u47 47),Z2344,Z2344⟩,⟨(R u96 Z3308 96),(R (R Z7686 u47 47) u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z5234,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1409,Z6486,Z1409,Z1409⟩,⟨Z2670,(R Z7185 u47 47),Z2670,Z2670⟩,⟨Z3582,(R Z7820 u47 47),Z3582,Z3582⟩⟩,⟨⟨(R u68 Z590 68),Z5583,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1773,(R Z6680 u47 47),Z1773,Z1773⟩,⟨(R u53 Z2810 53),(R Z7329 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3806⟩,⟨⟨(R Z916 u86 86),(R Z6018 u47 47),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z2053 u38 38),Z6902,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7483 u47 47),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩,(R Z4272 u103 103)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5072 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1186,(R Z6306 u92 92),Z1186,Z1186⟩,⟨Z2469,(R Z7071 u92 92),Z2469,Z2469⟩,⟨Z3373,(R (R Z7726 u64 64) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z371 68),Z5311,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1497 u94 94),(R Z6537 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2706,(R Z7224 u47 47),Z2706,Z2706⟩,⟨Z3637,(R Z7842 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5758 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1831 4),Z6722,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2883 u64 64),(R Z7380 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3873⟩,⟨⟨(R u4 Z980 4),Z6070,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2212 u47 47),Z6928,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3036 121),(R (R Z7521 u64 64) u92 92),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4395 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4556 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1065 117),Z6138,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2241,Z6973,Z2241,Z2241⟩,⟨(R Z3102 u92 92),(R (R Z7596 u64 64) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z5145 u86 86) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1288,Z6370,Z1288,Z1288⟩,⟨Z2599,(R Z7124 u92 92),Z2599,Z2599⟩,⟨Z3470,(R Z7759 u94 94),Z3470,Z3470⟩⟩,⟨⟨Z440,(R (R Z5381 u42 42) u106 106),Z440,Z440⟩,⟨(R u91 Z1592 91),Z6582,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 Z2738 117),(R (R Z7256 u64 64) u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3729⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5783 u42 42) u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6797,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u57 Z2916 57),(R Z7439 u92 92),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R (R Z4149 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4586 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,(R Z6196 u94 94),Z1132,Z1132⟩,⟨Z2295,(R Z7006 u47 47),Z2295,Z2295⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7647 u94 94),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z5186 u86 86),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u91 Z1379 91),Z6430,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2646,(R Z7166 u64 64),Z2646,Z2646⟩,⟨Z3536,Z7787,Z3536,Z3536⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5543 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1694 65),(R Z6644 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7287 u47 47),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3778⟩,⟨⟨Z864,Z5978,Z864,Z864⟩,⟨(R u102 Z1975 102),(R Z6873 u64 64),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u121 Z2938 121),Z7464,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4678,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1166,Z6262,Z1166,Z1166⟩,⟨Z2348,(R Z7034 u47 47),Z2348,Z2348⟩,⟨Z3321,(R (R Z7693 u92 92) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z340 4),(R Z5265 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1420 u32 32),(R Z6502 u92 92),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2681,(R Z7192 u94 94),Z2681,Z2681⟩,⟨Z3587,(R Z7826 u64 64),Z3587,Z3587⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R (R Z5710 u42 42) u103 103) u106 106) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1799,(R Z6690 u47 47),Z1799,Z1799⟩,⟨(R u53 Z2821 53),(R Z7342 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3828⟩,⟨⟨(R Z941 u27 27),(R Z6028 u64 64),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6908,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2981 121),(R (R Z7487 u47 47) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5080 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1213 96),Z6318,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7077,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3380,(R (R (R Z7731 u47 47) u64 64) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z378 68),Z5332,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u62 Z1507 62),(R Z6545 u94 94),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2713,Z7229,Z2713,Z2713⟩,⟨Z3644,(R (R Z7847 u47 47) u64 64),Z3644,Z3644⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5763 u42 42) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1837 4),Z6733,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2895,(R Z7391 u64 64),Z2895,Z2895⟩,Z3877⟩,⟨⟨(R u4 Z987 4),Z6086,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2219,(R Z6935 u92 92),Z2219,Z2219⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7530 u64 64) u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4563 u42 42) u106 106) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,Z6154,Z1079,Z1079⟩,⟨(R Z2264 u42 42),(R (R Z6989 u47 47) u92 92),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7617 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R (R Z5150 u42 42) u86 86) u106 106) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1305,Z6386,Z1305,Z1305⟩,⟨Z2606,(R Z7133 u94 94),Z2606,Z2606⟩,⟨Z3489,(R (R Z7763 u47 47) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z472 78),Z5404,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1641 96),Z6602,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u117 Z2742 117),(R Z7262 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3735⟩,⟨⟨(R u15 Z767 15),Z5854,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1954 102),(R Z6817 u64 64),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2921 57),(R Z7447 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4158 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4623 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,Z6218,Z1151,Z1151⟩,⟨(R Z2320 u61 61),(R Z7015 u64 64),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3247,(R Z7659 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z281,Z5200,Z281,Z281⟩,⟨(R u91 Z1386 91),(R Z6453 u94 94),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2660,(R Z7172 u64 64),Z2660,Z2660⟩,⟨Z3545,Z7792,Z3545,Z3545⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5547 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1712,Z6654,Z1712,Z1712⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7292 u64 64),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3787⟩,⟨⟨Z885,(R Z5990 u94 94),Z885,Z885⟩,⟨Z1996,(R (R Z6882 u47 47) u64 64),Z1996,Z1996⟩,⟨(R u121 Z2943 121),(R Z7473 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4698,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1174,(R Z6282 u47 47),Z1174,Z1174⟩,⟨Z2439,(R Z7042 u92 92),Z2439,Z2439⟩,⟨Z3341,(R Z7701 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z5271 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1470 u61 61),(R Z6518 u92 92),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2694,Z7198,Z2694,Z2694⟩,⟨Z3595,(R Z7834 u47 47),Z3595,Z3595⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1815,(R Z6700 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2836 117),(R Z7356 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3854⟩,⟨⟨Z956,Z6042,Z956,Z956⟩,⟨(R u121 Z2123 121),Z6913,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),(R Z7502 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4296⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5084 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1228 96),Z6332,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7083,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3413,(R Z7736 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z392 1),Z5339,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z6553 u94 94),Z1553,Z1553⟩,⟨Z2717,(R (R Z7238 u92 92) u94 94),Z2717,Z2717⟩,Z3661⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z5768 u42 42) u106 106) u112 112),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u68 Z1853 68),(R Z6754 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2901,(R Z7397 u64 64),Z2901,Z2901⟩,Z3881⟩,⟨⟨(R u68 Z1002 68),Z6094,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2223,Z6941,Z2223,Z2223⟩,⟨(R Z3073 u64 64),(R Z7551 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4520 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4570 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,(R Z6168 u64 64),Z1090,Z1090⟩,⟨Z2276,(R Z6996 u94 94),Z2276,Z2276⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7626 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5154 u42 42) u86 86) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1334,(R Z6398 u64 64),Z1334,Z1334⟩,⟨Z2610,(R Z7144 u64 64),Z2610,Z2610⟩,⟨Z3498,(R (R Z7768 u64 64) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R Z517 u27 27),Z5411,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z6618 u47 47),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u117 Z2747 117),(R Z7271 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3743⟩,⟨⟨Z811,(R Z5914 u94 94),Z811,Z811⟩,⟨(R u102 Z1964 102),(R Z6828 u64 64),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u121 Z2930 121),(R (R Z7452 u64 64) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4647,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1156,(R Z6230 u64 64),Z1156,Z1156⟩,⟨Z2326,Z7023,Z2326,Z2326⟩,⟨Z3263,(R Z7677 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z304,Z5207,Z304,Z304⟩,⟨(R (R u91 Z1390 91) u92 92),Z6470,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2666,Z7179,Z2666,Z2666⟩,⟨Z3550,(R Z7796 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z577 68),Z5563,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u102 Z1744 102),Z6666,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2806,Z7303,Z2806,Z2806⟩,Z3799⟩,⟨⟨(R Z911 u86 86),Z6006,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2030,(R Z6898 u47 47),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7479,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩,Z4243⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5057 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1179,(R Z6292 u64 64),Z1179,Z1179⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z7052 u64 64),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3355,(R (R Z7720 u47 47) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z361 68),Z5289,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1485,(R (R Z6530 u64 64) u92 92),Z1485,Z1485⟩,⟨Z2699,(R Z7205 u94 94),Z2699,Z2699⟩,⟨Z3620,Z7838,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5753 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u4 Z1822 4),(R (R Z6708 u47 47) u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2859,Z7365,Z2859,Z2859⟩,Z3861⟩,⟨⟨Z970,(R Z6058 u92 92),Z970,Z970⟩,⟨(R Z2131 u106 106),Z6917,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3026 121),(R Z7511 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z4311⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5107 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),(R Z6340 u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7106 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,(R (R Z7745 u47 47) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z421 65),(R Z5370 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u15 Z1573 15),(R (R Z6560 u47 47) u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2725 53),(R Z7248 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3690⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5773 u42 42) u106 106) u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1860 68),(R Z6778 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2905,(R Z7408 u47 47),Z2905,Z2905⟩,Z3885⟩,⟨⟨(R u68 Z1015 68),Z6106,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2230,(R Z6945 u64 64),Z2230,Z2230⟩,⟨Z3086,(R Z7566 u64 64),Z3086,Z3086⟩,(R Z4534 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4544 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1038 53),(R Z6126 u92 92),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2238,(R Z6970 u64 64),Z2238,Z2238⟩,⟨Z3099,(R Z7586 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z5140 u86 86) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6358 u92 92),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2582,(R (R Z7118 u92 92) u94 94),Z2582,Z2582⟩,⟨Z3462,(R Z7755 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5376 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z6568 u64 64) u94 94),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u53 Z2735 53),(R Z7253 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩,⟨⟨(R u15 Z719 15),(R (R Z5779 u42 42) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1893 u38 38),Z6788,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2910,(R Z7433 u64 64),Z2910,Z2910⟩,(R Z4136 u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4578 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,Z6186,Z1100,Z1100⟩,⟨(R Z2292 u106 106),Z7003,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7641 u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z225,(R Z5182 u86 86),Z225,Z225⟩,⟨(R Z1339 u94 94),Z6418,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2635,(R Z7162 u64 64),Z2635,Z2635⟩,⟨Z3530,Z7783,Z3530,Z3530⟩⟩,⟨⟨(R u4 Z548 4),(R Z5539 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u1 Z1666 1),Z6634,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2752 117),(R Z7284 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3763⟩,⟨⟨(R u65 Z849 65),Z5970,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1972 102),(R Z6853 u47 47),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u121 Z2935 121),Z7459,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4178 u86 86)⟩⟩,⟨⟨⟨Z88,Z4674,Z88,Z88⟩,⟨Z1162,(R Z6250 u92 92),Z1162,Z1162⟩,⟨Z2345,(R Z7030 u64 64),Z2345,Z2345⟩,⟨(R (R Z3311 u112 112) u126 126),(R Z7687 u64 64),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨Z334,(R (R (R Z5258 u42 42) u103 103) u106 106),Z334,Z334⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6492 u64 64),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2671,Z7186,Z2671,Z2671⟩,⟨Z3583,Z7821,Z3583,Z3583⟩⟩,⟨⟨(R Z595 u92 92),Z5585,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1782,Z6682,Z1782,Z1782⟩,⟨(R u53 Z2817 53),(R Z7331 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3823⟩,⟨⟨Z917,(R Z6020 u47 47),Z917,Z917⟩,⟨(R Z2056 u38 38),Z6905,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z2955 57),Z7484,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5074 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1203 u32 32),(R Z6309 u94 94),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2472,(R Z7072 u94 94),Z2472,Z2472⟩,⟨Z3375,(R (R Z7727 u47 47) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z372 68),(R Z5329 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1498 u94 94),(R Z6538 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2707,(R Z7226 u64 64),Z2707,Z2707⟩,⟨Z3639,(R Z7843 u47 47),Z3639,Z3639⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5760 u42 42) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1833 4),Z6725,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2892,(R Z7385 u47 47),Z2892,Z2892⟩,Z3874⟩,⟨⟨(R u4 Z982 4),Z6074,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2215 u47 47),(R Z6929 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3037 121),(R Z7522 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4558 u42 42) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),Z6142,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2242,(R Z6979 u47 47),Z2242,Z2242⟩,⟨(R Z3103 u92 92),(R Z7602 u47 47),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z175,(R (R Z5147 u86 86) u103 103),Z175,Z175⟩,⟨Z1299,Z6374,Z1299,Z1299⟩,⟨Z2600,(R (R Z7127 u64 64) u92 92),Z2600,Z2600⟩,⟨Z3471,(R (R Z7760 u47 47) u94 94),Z3471,Z3471⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5382,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1594,(R Z6590 u47 47),Z1594,Z1594⟩,⟨(R u117 Z2739 117),Z7259,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3730⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5785 u42 42) u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u117 Z1914 117),(R Z6803 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2917 57),(R (R Z7441 u47 47) u92 92),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R Z4150 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4587 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,Z6202,Z1135,Z1135⟩,⟨(R (R Z2316 u47 47) u61 61),Z7007,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3243,(R (R Z7649 u47 47) u94 94),Z3243,Z3243⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z5189 u86 86),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u91 Z1381 91),Z6434,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2649,(R Z7167 u47 47),Z2649,Z2649⟩,⟨Z3538,(R Z7788 u47 47),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5544 u42 42) u106 106) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),Z6646,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2757 53),(R Z7289 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3780⟩,⟨⟨Z875,Z5982,Z875,Z875⟩,⟨(R u102 Z1976 102),(R Z6875 u47 47),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u121 Z2940 121),(R Z7465 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4682,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1167,Z6270,Z1167,Z1167⟩,⟨(R u62 Z2351 62),(R (R Z7035 u47 47) u64 64),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,(R (R (R Z7694 u47 47) u92 92) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5268 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1447,(R Z6506 u92 92),Z1447,Z1447⟩,⟨Z2690,Z7193,Z2690,Z2690⟩,⟨Z3589,(R Z7827 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1805,(R Z6692 u47 47),Z1805,Z1805⟩,⟨(R u53 Z2822 53),(R (R Z7350 u47 47) u92 92),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3829⟩,⟨⟨(R u91 Z948 91),Z6030,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2083,Z6910,Z2083,Z2083⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z7488 u64 64),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5081 u86 86) u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u96 Z1216 96),Z6322,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7078,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3382,(R (R Z7732 u64 64) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z379 68),Z5334,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u62 Z1509 62),(R Z6546 u94 94),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2714,Z7233,Z2714,Z2714⟩,⟨Z3645,(R (R Z7850 u47 47) u64 64),Z3645,Z3645⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5764 u42 42) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u4 Z1838 4),Z6734,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2898,(R Z7394 u64 64),Z2898,Z2898⟩,Z3878⟩,⟨⟨(R u4 Z989 4),(R Z6089 u47 47),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2220,(R Z6936 u94 94),Z2220,Z2220⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7536 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4419⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4564 u42 42) u106 106) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1081,(R Z6160 u47 47),Z1081,Z1081⟩,⟨(R Z2266 u42 42),(R (R Z6991 u64 64) u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7620 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z5151 u42 42) u86 86) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1310,(R Z6390 u47 47),Z1310,Z1310⟩,⟨Z2607,(R (R Z7134 u47 47) u94 94),Z2607,Z2607⟩,⟨Z3491,(R (R Z7765 u64 64) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z478 78),Z5405,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1642 96),Z6606,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u117 Z2743 117),Z7263,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3738⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5856,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u102 Z1961 102),(R Z6819 u94 94),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u57 Z2922 57),(R Z7448 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4164 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4626,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1152,(R Z6222 u47 47),Z1152,Z1152⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z7019 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3258,(R Z7666 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u15 Z289 15),Z5202,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u91 Z1387 91),(R Z6454 u94 94),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2661,Z7173,Z2661,Z2661⟩,⟨Z3546,(R Z7793 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5548 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6658,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u117 Z2780 117),(R Z7297 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3789⟩,⟨⟨Z887,Z5994,Z887,Z887⟩,⟨(R Z2001 u47 47),(R Z6883 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2944 121),(R Z7476 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4230⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4706,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1176,(R Z6284 u47 47),Z1176,Z1176⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7043 u94 94),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3351,(R (R Z7702 u47 47) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z5273 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1471 u61 61),(R (R Z6522 u47 47) u92 92),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2695,(R Z7199 u47 47),Z2695,Z2695⟩,⟨Z3596,Z7835,Z3596,Z3596⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5734 u103 103) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1816 u103 103),(R Z6702 u47 47),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2843 117),(R (R Z7359 u47 47) u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3858⟩,⟨⟨(R u91 Z958 91),Z6046,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2125 121),(R Z6914 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),Z7503,(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4297⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5087 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1231 u86 86),Z6334,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7086,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3415,(R (R Z7738 u47 47) u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R Z5367 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u15 Z1567 15),(R Z6554 u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2718,(R Z7239 u92 92),Z2718,Z2718⟩,Z3683⟩,⟨⟨(R u15 Z706 15),(R (R (R Z5769 u42 42) u106 106) u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1854 68),Z6755,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2902,(R Z7400 u92 92),Z2902,Z2902⟩,Z3882⟩,⟨⟨(R u68 Z1006 68),(R Z6098 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2224,Z6942,Z2224,Z2224⟩,⟨(R Z3074 u64 64),(R Z7558 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4524 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4572 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1092,Z6170,Z1092,Z1092⟩,⟨Z2278,(R Z6997 u94 94),Z2278,Z2278⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7631 u47 47) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z5156 u42 42) u86 86) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z6400 u64 64),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2611,(R Z7149 u47 47),Z2611,Z2611⟩,⟨Z3500,(R Z7773 u47 47),Z3500,Z3500⟩⟩,⟨⟨(R u91 Z529 91),Z5412,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R Z6620 u47 47),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u117 Z2748 117),(R Z7275 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),Z5954,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1965 102),(R (R Z6838 u64 64) u92 92),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2931 121),Z7455,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4171 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4650 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1157,(R Z6232 u64 64),Z1157,Z1157⟩,⟨Z2334,(R Z7024 u47 47),Z2334,Z2334⟩,⟨Z3295,(R Z7679 u47 47),Z3295,Z3295⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z5225 u42 42) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R u91 Z1391 91) u92 92),Z6474,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2667,Z7182,Z2667,Z2667⟩,⟨Z3566,(R Z7809 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z581 68),Z5573,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u102 Z1750 102),(R Z6670 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2807 53),(R Z7304 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3800⟩,⟨⟨(R Z913 u86 86),Z6010,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2038,Z6899,Z2038,Z2038⟩,⟨(R u57 Z2948 57),(R Z7480 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4250⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5059 u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1180,Z6294,Z1180,Z1180⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z7065 u47 47),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3357,(R (R Z7722 u64 64) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z365 68),Z5299,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1487,(R (R Z6532 u64 64) u92 92),Z1487,Z1487⟩,⟨Z2703,(R Z7212 u47 47),Z2703,Z2703⟩,⟨Z3632,(R Z7839 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5754 u42 42) u106 106) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1825 4),(R Z6710 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2878,(R Z7367 u47 47),Z2878,Z2878⟩,Z3862⟩,⟨⟨(R u4 Z973 4),(R Z6061 u94 94),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2189,Z6920,Z2189,Z2189⟩,⟨(R u121 Z3027 121),(R Z7513 u92 92),(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5111 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1270 121),Z6342,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7107 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R (R Z7747 u64 64) u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R Z5372 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z6561 u94 94),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u53 Z2726 53),(R Z7249 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3691⟩,⟨⟨(R u15 Z711 15),(R (R Z5774 u42 42) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u68 Z1862 68),Z6779,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2906,(R Z7410 u64 64),Z2906,Z2906⟩,(R Z4122 u86 86)⟩,⟨⟨(R Z1018 u92 92),Z6110,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2233,(R Z6956 u47 47),Z2233,Z2233⟩,⟨Z3089,(R Z7567 u92 92),Z3089,Z3089⟩,(R Z4536 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4550 u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 Z1062 117),(R Z6129 u94 94),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2239,(R Z6971 u92 92),Z2239,Z2239⟩,⟨(R Z3100 u92 92),(R (R Z7587 u64 64) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z5142 u86 86) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),(R Z6361 u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2585,(R Z7119 u92 92),Z2585,Z2585⟩,⟨Z3465,(R (R Z7756 u47 47) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5378 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1588 96),Z6570,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7254 u47 47) u94 94),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3726⟩,⟨⟨(R u15 Z722 15),(R (R Z5780 u42 42) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6790 u47 47),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2911,(R (R Z7434 u92 92) u94 94),Z2911,Z2911⟩,(R (R Z4146 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4579 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z6193 u94 94),Z1101,Z1101⟩,⟨(R Z2293 u112 112),Z7004,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7642 u64 64) u92 92),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z228,(R Z5183 u86 86),Z228,Z228⟩,⟨(R (R Z1340 u92 92) u94 94),Z6422,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2639,(R Z7164 u47 47),Z2639,Z2639⟩,⟨Z3531,(R Z7784 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z551 4),(R Z5541 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1689 65),Z6638,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2753,Z7285,Z2753,Z2753⟩,Z3775⟩,⟨⟨(R u65 Z854 65),Z5972,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1973 102),(R Z6855 u64 64),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u121 Z2936 121),(R Z7460 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4675,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1163,(R Z6253 u94 94),Z1163,Z1163⟩,⟨Z2346,(R Z7031 u47 47),Z2346,Z2346⟩,⟨Z3317,(R (R Z7688 u92 92) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z5261 u103 103) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1416 u27 27) u32 32),(R (R Z6493 u92 92) u94 94),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2675,(R Z7187 u64 64),Z2675,Z2675⟩,⟨Z3585,(R Z7824 u47 47),Z3585,Z3585⟩⟩,⟨⟨Z599,(R (R (R Z5708 u42 42) u103 103) u106 106),Z599,Z599⟩,⟨Z1788,(R Z6686 u64 64),Z1788,Z1788⟩,⟨(R u53 Z2818 53),Z7334,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3826⟩,⟨⟨(R Z938 u27 27),Z6022,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u102 Z2068 102),(R Z6906 u92 92),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2974 121),(R Z7485 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4275 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5077 u86 86) u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1207 u32 32),(R Z6310 u94 94),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z7073,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3376,(R (R Z7729 u64 64) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5330 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1499,(R Z6541 u94 94),Z1499,Z1499⟩,⟨Z2709,(R Z7227 u92 92),Z2709,Z2709⟩,⟨Z3641,Z7844,Z3641,Z3641⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5761 u42 42) u106 106) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1834 4),(R Z6728 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2893,(R Z7387 u64 64),Z2893,Z2893⟩,Z3875⟩,⟨⟨(R u4 Z984 4),Z6078,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2216,Z6930,Z2216,Z2216⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7527 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4560 u42 42) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),Z6146,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2248,(R Z6981 u64 64),Z2248,Z2248⟩,⟨(R Z3104 u92 92),(R Z7604 u64 64),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z5148 u42 42) u86 86) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1300,Z6378,Z1300,Z1300⟩,⟨Z2601,(R Z7128 u94 94),Z2601,Z2601⟩,⟨Z3472,(R Z7761 u94 94),Z3472,Z3472⟩⟩,⟨⟨(R Z464 u42 42),(R Z5398 u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1597 91),(R Z6592 u47 47),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2740 117),Z7260,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3732⟩,⟨⟨Z758,(R (R Z5787 u42 42) u106 106),Z758,Z758⟩,⟨(R u117 Z1917 117),(R Z6805 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2918 57),(R (R Z7443 u64 64) u92 92),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z4151 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4588 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,Z6206,Z1137,Z1137⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z7008 u64 64),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3245,(R (R Z7651 u64 64) u94 94),Z3245,Z3245⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z5194,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u91 Z1384 91),(R Z6448 u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2658,(R Z7169 u64 64),Z2658,Z2658⟩,⟨Z3540,(R Z7790 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5545 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1700 65),(R Z6650 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7290 u47 47),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3783⟩,⟨⟨Z877,(R Z5986 u92 92),Z877,Z877⟩,⟨Z1984,(R Z6877 u64 64),Z1984,Z1984⟩,⟨(R u121 Z2941 121),(R Z7467 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4690,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1169,Z6274,Z1169,Z1169⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R Z7036 u64 64),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨Z3331,(R (R Z7695 u92 92) u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5269 u42 42) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1450,(R Z6510 u92 92),Z1450,Z1450⟩,⟨Z2691,Z7196,Z2691,Z2691⟩,⟨Z3591,(R Z7830 u47 47),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1813 u103 103),Z6694,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2833 117),(R (R Z7352 u64 64) u92 92),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3830⟩,⟨⟨(R u91 Z952 91),Z6034,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u57 Z2095 57),Z6911,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3000 57),(R Z7500 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5082 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1217 96),Z6326,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7079 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R Z7734 u94 94),Z3385,Z3385⟩⟩,⟨⟨Z387,Z5336,Z387,Z387⟩,⟨(R u62 Z1518 62),(R Z6549 u94 94),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2715,(R Z7235 u47 47),Z2715,Z2715⟩,⟨Z3649,(R (R Z7852 u47 47) u64 64),Z3649,Z3649⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5765 u42 42) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u68 Z1848 68),(R Z6738 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2899,(R Z7395 u47 47),Z2899,Z2899⟩,Z3879⟩,⟨⟨(R u4 Z990 4),(R Z6090 u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2221,Z6937,Z2221,Z2221⟩,⟨Z3052,(R Z7538 u64 64),Z3052,Z3052⟩,(R (R (R Z4514 u42 42) u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4566 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,Z6162,Z1087,Z1087⟩,⟨Z2267,(R Z6992 u94 94),Z2267,Z2267⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7622 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z5152 u42 42) u86 86) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1313,(R Z6392 u47 47),Z1313,Z1313⟩,⟨Z2608,(R (R Z7136 u64 64) u94 94),Z2608,Z2608⟩,⟨Z3493,(R (R Z7766 u47 47) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z490 u106 106),Z5408,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1652 96),Z6610,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u117 Z2744 117),(R Z7264 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5861,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u102 Z1962 102),Z6820,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2926 57),(R Z7449 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4632,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1153,(R Z6224 u47 47),Z1153,Z1153⟩,⟨Z2322,(R Z7021 u64 64),Z2322,Z2322⟩,⟨Z3259,(R Z7670 u47 47),Z3259,Z3259⟩⟩,⟨⟨(R u15 Z295 15),Z5203,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R (R u91 Z1388 91) u92 92),Z6462,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2663,Z7176,Z2663,Z2663⟩,⟨Z3547,(R Z7794 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z5550 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1736 u42 42),(R Z6662 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7298,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3794⟩,⟨⟨Z888,Z5998,Z888,Z888⟩,⟨(R Z2002 u47 47),Z6884,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2945 121),Z7477,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4234⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4718,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1177,Z6286,Z1177,Z1177⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7044,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3352,(R (R Z7704 u64 64) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5274 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1472 u61 61),(R (R Z6524 u47 47) u92 92),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2697,Z7200,Z2697,Z2697⟩,⟨Z3603,(R Z7836 u64 64),Z3603,Z3603⟩⟩,⟨⟨(R u78 Z679 78),(R Z5744 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1817 u103 103),(R Z6704 u47 47),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2845 117),(R (R Z7361 u64 64) u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3859⟩,⟨⟨(R u91 Z961 91),Z6050,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u121 Z2126 121),Z6915,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),(R Z7509 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4299⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5104 u86 86) u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),Z6336,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7091,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R Z7739 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z415 65),(R Z5368 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1568,(R (R Z6557 u47 47) u94 94),Z1568,Z1568⟩,⟨(R u53 Z2721 53),(R (R Z7245 u47 47) u92 92),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3684⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5770 u42 42) u106 106) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1857 68),(R Z6761 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2903,(R Z7401 u94 94),Z2903,Z2903⟩,Z3883⟩,⟨⟨(R u68 Z1008 68),(R Z6100 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2225,(R Z6943 u47 47),Z2225,Z2225⟩,⟨Z3083,(R Z7563 u64 64),Z3083,Z3083⟩,(R (R Z4528 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4574 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,Z6174,Z1093,Z1093⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6998 u47 47) u94 94),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7632 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u65 Z214 65),(R Z5169 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6402,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2613,(R Z7151 u64 64),Z2613,Z2613⟩,⟨Z3501,(R Z7779 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R Z1657 u92 92) 96),Z6622,(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩,⟨(R u117 Z2749 117),(R Z7277 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3758⟩,⟨⟨(R u65 Z840 65),Z5958,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1966 102),(R Z6839 u94 94),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2932 121),Z7456,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4172 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4652 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1158,Z6234,Z1158,Z1158⟩,⟨Z2336,(R Z7026 u64 64),Z2336,Z2336⟩,⟨(R u96 Z3297 96),(R Z7681 u64 64),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5231,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R u91 Z1392 91) u92 92),Z6478,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2668,Z7183,Z2668,Z2668⟩,⟨Z3568,(R (R Z7816 u47 47) u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u68 Z583 68),Z5574,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1762 u106 106),Z6674,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2808 53),(R Z7306 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3801⟩,⟨⟨Z914,Z6012,Z914,Z914⟩,⟨Z2047,(R Z6900 u64 64),Z2047,Z2047⟩,⟨(R u57 Z2950 57),Z7481,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5063 u42 42) u86 86) u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1181,Z6298,Z1181,Z1181⟩,⟨Z2465,(R Z7067 u64 64),Z2465,Z2465⟩,⟨Z3359,(R (R Z7724 u47 47) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z366 68),Z5306,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1495 u94 94),(R Z6533 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2704,(R Z7214 u64 64),Z2704,Z2704⟩,⟨Z3633,(R Z7840 u47 47),Z3633,Z3633⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5755 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1827 4),Z6716,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2880 u64 64),Z7368,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3866⟩,⟨⟨(R u4 Z976 4),(R Z6062 u94 94),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2198,Z6923,Z2198,Z2198⟩,⟨(R u121 Z3028 121),(R Z7518 u92 92),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R (R Z4382 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5112 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1271 121),(R Z6346 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2560,(R Z7108 u94 94),Z2560,Z2560⟩,⟨Z3424,(R (R Z7751 u47 47) u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5373 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1581 96),(R Z6562 u94 94),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u53 Z2728 53),(R Z7250 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3692⟩,⟨⟨(R u15 Z713 15),(R (R Z5775 u42 42) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u68 Z1863 68),Z6784,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2907,(R Z7420 u47 47),Z2907,Z2907⟩,(R Z4126 u86 86)⟩,⟨⟨Z1023,Z6112,Z1023,Z1023⟩,⟨Z2235,Z6957,Z2235,Z2235⟩,⟨Z3090,(R Z7575 u47 47),Z3090,Z3090⟩,(R Z4538 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27363 ok27363)
