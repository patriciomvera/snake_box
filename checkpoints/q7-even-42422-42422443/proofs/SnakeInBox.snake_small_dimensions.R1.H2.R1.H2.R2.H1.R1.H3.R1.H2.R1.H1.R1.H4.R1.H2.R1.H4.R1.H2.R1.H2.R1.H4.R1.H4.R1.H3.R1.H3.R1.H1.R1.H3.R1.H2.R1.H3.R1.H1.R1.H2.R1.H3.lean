import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s39603 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391821) (lf 990910675612794906) (lf 155655)) (node (lf 1368227) (lf 1144040758250029158) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 8486484160886587736122) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 1022407286104293408) (lf 1958059) (lf 1958059))) (node (node (lf 5033385995) (lf 3359091) (lf 140752253665318) (lf 5033385995)) (node (lf 8707709976289488486540) (lf 1035941170838618140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 1135019264605880396) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 17181409379) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1026915281966759980) (lf 1044953873423073368) (lf 12013707411)) (node (lf 12416508055) (lf 918828890037256236) (lf 12416508055) (lf 12416508055)) (node (lf 1126020867820241098) (lf 8412724223781565628506) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089087) (lf 972880883000999948) (lf 2089087) (lf 2089087))) (node (node (lf 981886983751221386) (lf 981897977390645326) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042021443) (lf 927840487338524724) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 1022424876948422668) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440925) (lf 8560117993903508357140) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3473749) (lf 990893083829141536) (lf 1597587)) (node (lf 11879653543) (lf 918828887084204060) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 1035930176393625658) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 1022413883442593828) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 972874282441359408) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 119854284357660) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 9298140911126400680014) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 140752723673156) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840614172431630340) (lf 918833288956182580) (lf 14764720190) (lf 83418980840614172431630340)) (node (lf 11511308765289616048152) (lf 94566053740588) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690034767) (lf 1144034160576168026) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304291885280) (lf 140752253452300) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10335993998) (lf 119855693643860) (lf 10335993998) (lf 10335993998)) (node (lf 1630279) (lf 9298140896832749518900) (lf 1630279) (lf 1630279)) (node (lf 108202919607636519910162470) (lf 124807187382286) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3211559) (lf 1153029266679037972) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1153029267484344352) (lf 1237127)) (node (lf 11611234443) (lf 1008905279020367900) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 981896874993287244) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 103365904982064) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171595) (lf 98964972404764) (lf 1153049059767681072) (lf 1171595)) (node (lf 12148170915) (lf 1144040757645852700) (lf 12148170915) (lf 12148170915)) (node (lf 7986733145) (lf 1144027563506401358) (lf 7986733145) (lf 7986733145)) (node (lf 66527500640313) (lf 140751984681048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893719) (lf 918836587625283642) (lf 936857580453101638) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 1026915281094344748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457315872) (lf 9372081019704308629600) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178761) (lf 1153030365788028942) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 139646433132551) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 1144013269855240244) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 1022424877485293588) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 7969786155846221561878) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3211625) (lf 1153018272636338212) (lf 1253509)) (node (lf 11068532859376786243596) (lf 1135009369000722460) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071970524325265550) (lf 1008918474234003532) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958547) (lf 972878681226281016) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 7516422149) (lf 140749837156408) (lf 10805715087)) (node (lf 101716973740197) (lf 7527109346167288709164) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 1144037459110920276) (lf 66526963769417) (lf 66526963769417)) (node (lf 208915598884980) (lf 990873291277369356) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14564139161) (lf 1144016568860000314) (lf 1044956074325377112) (lf 14564139161)) (node (lf 3825606689) (lf 8486340042399976734772) (lf 3825606689) (lf 3825606689)) (node (lf 1153045214430625952) (lf 9372081023002843512934) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3178773) (lf 990879888884105236) (lf 3178773) (lf 3178773))) (node (node (lf 99517413531813) (lf 1144037459715145824) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143177) (lf 8412643141396086767674) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 124804636852246) (lf 893003) (lf 893003)) (node (lf 3375425) (lf 1153009475872096282) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3359055) (lf 140752253567002) (lf 548899)) (node (lf 1384489) (lf 139646903238768) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 9371927876426256826426) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 124807187529760) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 3506547) (lf 990893084902883376) (lf 13624254603)) (node (lf 11879669903) (lf 1144027563506122780) (lf 11879669903) (lf 11879669903)) (node (lf 1008921229322191048) (lf 1008919572671791182) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859763) (lf 124808529051710) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 94566926385196) (lf 17181671612) (lf 14161207443)) (node (lf 16577257623) (lf 8265069181109560524844) (lf 16577257623) (lf 16577257623)) (node (lf 1126020317460381850) (lf 9371954915616207143002) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529086) (lf 120955674804236) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888187405) (lf 1026933973798649934) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 1008905279020630068) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474179749) (lf 124809334849548) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178785) (lf 972880883537870868) (lf 3178785) (lf 3178785)))) (node (node (node (lf 172037) (lf 3408215) (lf 936852087324147744) (lf 172037)) (node (lf 12416524453) (lf 1008900880973791260) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 102262635364410) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 1022425978070679588) (lf 16980484301) (lf 16980484301))) (node (node (lf 112711552868493) (lf 3473789) (lf 990899681972748336) (lf 112711552868493)) (node (lf 11216124826914660876304) (lf 123152819290140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 9371954909019137376334) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443547829) (lf 124807858077766) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 981883683739484212) (lf 17180639294) (lf 810731505810817156)) (node (lf 1531963) (lf 8486484153190006341676) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 8486529217773582450784) (lf 69825498701903) (lf 69825498701903)) (node (lf 3187075) (lf 675618015739559950) (lf 3187075) (lf 3187075))) (node (node (lf 10625756950164750401552) (lf 125353251864660) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 113812943986883) (lf 1008905280094470196) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805324288167) (lf 1022435872199081998) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375405) (lf 990910675210141716) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335877) (lf 3490145) (lf 1153035864554209312) (lf 335877)) (node (lf 12550758563) (lf 98964099989532) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 112157702914124) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958095) (lf 1022424879364341808) (lf 1958095) (lf 1958095))) (node (node (lf 1187857) (lf 112155286536197) (lf 120958627594296) (lf 1187857)) (node (lf 1466515) (lf 138546787581980) (lf 1466515) (lf 1466515)) (node (lf 12618104422856315781190) (lf 1008926169741606996) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 13872496542763149099064) (lf 127558584336488) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825475609) (lf 102263641767994) (lf 1044956073117417542) (lf 3825475609)) (node (lf 139100906021037) (lf 1035922480349102124) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474265) (lf 9371981942711529554020) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293449) (lf 1153040261392826382) (lf 3293449) (lf 3293449))) (node (node (lf 55528357404707) (lf 1035947769988956250) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973352521) (lf 918836584202731578) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738601) (lf 124809334915092) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178809) (lf 972880883672088598) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384593) (lf 3391851) (lf 1153022670682914852) (lf 1384593)) (node (lf 103915460059277) (lf 981896874993221660) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434569) (lf 8486529206778466173004) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 124809335210040) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 9060679708) (lf 972885284268736580) (lf 11879456909)) (node (lf 101716973625493) (lf 8264979109117012951084) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034163352) (lf 1135032458745249876) (lf 15034163352) (lf 15034163352)) (node (lf 141304224719069) (lf 846761401736445964) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 50029725442067) (lf 981896877879017548) (lf 127558113624158) (lf 50029725442067)) (node (lf 175926021586976) (lf 918833285667848244) (lf 175926021586976) (lf 175926021586976)) (node (lf 843875) (lf 1144052852273938552) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 738671706910261268) (lf 3326229) (lf 3326229))) (node (node (lf 6641602578041397330052) (lf 125351842578439) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 9298086856935755857978) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 1022408385213284378) (lf 909355) (lf 909355)) (node (lf 3506497) (lf 7969786158045244817434) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 990883188224344096) (lf 1335429)) (node (lf 7046766631) (lf 139646433427461) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 1008908579166224442) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389533805) (lf 1022435873407041568) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 882808892869345328) (lf 7453250302387237781643)) (node (lf 11476983951) (lf 126450682986524) (lf 11476983951) (lf 11476983951)) (node (lf 1008921229322158224) (lf 113257751412814) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389599349) (lf 17181728830) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 94566053412871) (lf 140750642249790) (lf 1220629)) (node (lf 1107986675349635222) (lf 927836089292013612) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 139103322218701) (lf 9298185953719744233562) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153061709118619886) (lf 882782499087351820) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10805797015) (lf 113258758275150) (lf 10805797015) (lf 10805797015)) (node (lf 125907571876035) (lf 98964100251700) (lf 125907571876035) (lf 125907571876035)) (node (lf 8707908163813707907236) (lf 1022398488803180558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359011) (lf 140750106034196) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1220741) (lf 3359067) (lf 1044938478381236256) (lf 1220741)) (node (lf 15637881001) (lf 94566053412892) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 1144016568390189114) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 140752723410980) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 3383707) (lf 990906279042613296) (lf 918828891447050372)) (node (lf 1466419) (lf 1035953265466703900) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 9298185947122674466894) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 991351) (lf 124809335406672) (lf 991351) (lf 991351))) (node (node (lf 1252013892092182534) (lf 98964972961844) (lf 8560262135479863541828) (lf 1252013892092182534)) (node (lf 11585104751532957909018) (lf 9371927868729675431980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523604047) (lf 1035951067114553440) (lf 8523604047) (lf 8523604047)) (node (lf 3260675) (lf 846773496498749454) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 7516880903) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 8486529193584326639668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 140752723230734) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506477) (lf 140752253517844) (lf 3506477) (lf 3506477)))) (node (node (node (lf 335897) (lf 3424613) (lf 120957017243680) (lf 335897)) (node (lf 26941055131661) (lf 927843783054671900) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858267791) (lf 8265123241897275113548) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695729) (lf 138003474677808) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5435957263) (lf 8926167068) (lf 1153029269094957112) (lf 5435957263)) (node (lf 31339638579237) (lf 7527082324569524437036) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 119854821228628) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 127558583386206) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 1035930177937129530) (lf 972891875030270032) (lf 10805780631)) (node (lf 138551150198956) (lf 1135001672419835948) (lf 138551150198956) (lf 138551150198956)) (node (lf 141302345474209) (lf 1135032458745413732) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260685) (lf 1153049057485979662) (lf 3260685) (lf 3260685))) (node (node (lf 88253503491431971867082756) (lf 1135026961791287386) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 8486421110491804434490) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659625) (lf 1022405086409916438) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359035) (lf 891795195900248086) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646761) (lf 3285391) (lf 990899681167441956) (lf 1646761)) (node (lf 130304812916909) (lf 112157702848540) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192781) (lf 9371972922318135263308) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 140752723574840) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 138547525812252) (lf 972886383780364358) (lf 14027202705)) (node (lf 134702859460773) (lf 837764096744439852) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 1135033558256894036) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 990879888347234316) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 50031738707979) (lf 112159112495180) (lf 50031738707979) (lf 50031738707979)) (node (lf 13356277955) (lf 8486421107193269551156) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 1022401787203895308) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 846773496901402644) (lf 3277079) (lf 3277079))) (node (node (lf 8412526040113757855876) (lf 1144039658604183652) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13758980291) (lf 1026922976333430842) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 1022424877887946778) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 103364428283930) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 990888685782564896) (lf 1204363)) (node (lf 3825606697) (lf 1144052852743716988) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 1026922977138868282) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 1044959918857977888) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217707533) (lf 3506553) (lf 120958896963632) (lf 42334217707533)) (node (lf 1071953479747289230) (lf 139646433132572) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6107603027) (lf 8412697195586731589710) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 1022435875822960708) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801155093) (lf 1144008872278605868) (lf 140751447654462) (lf 46732801155093)) (node (lf 3825639449) (lf 1008900880974118956) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520908) (lf 9298194960918998990938) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304359002337) (lf 972854491634925580) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 87971266216078) (lf 1144027563506122757) (lf 87971266216078) (lf 87971266216078)) (node (lf 8412634141899923931268) (lf 8412697181293080428596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427989127207) (lf 1022407284896333838) (lf 65427989127207) (lf 65427989127207)) (node (lf 3227941) (lf 7969876226739257507860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3490139) (lf 87967238963232) (lf 188423)) (node (lf 3959775243) (lf 918833285130780700) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784583) (lf 927853680941187148) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 1022435873809694758) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593089371192508422) (lf 3506559) (lf 120958090985520) (lf 9961593089371192508422)) (node (lf 3959840787) (lf 1144039658134208540) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486509076) (lf 9298194954321929224270) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783975) (lf 140752723771472) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 1144013270325116980) (lf 140752253911108) (lf 1253401)) (node (lf 103916399583387) (lf 9298167914032467279916) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690018337) (lf 1135030259722092640) (lf 53332690018337) (lf 53332690018337)) (node (lf 3449251) (lf 78071634313230) (lf 3449251) (lf 3449251))) (node (node (lf 3422904355) (lf 9060679764) (lf 3422904355) (lf 3422904355)) (node (lf 1646665) (lf 1035926877858742324) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1022408384810631188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 990879889018322966) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3359079) (lf 140748226543648) (lf 1253511)) (node (lf 11068262641749675245580) (lf 1026922976333217820) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 936862535504150670) (lf 981896877006602316) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488510795824) (lf 124807187726392) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288604689) (lf 119855827861532) (lf 1153040264211398712) (lf 3288604689)) (node (lf 11363716797751741530148) (lf 8264952087519248678956) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120967257) (lf 1035951066443415636) (lf 8120967257) (lf 8120967257)) (node (lf 2056379) (lf 639588119208902668) (lf 2056379) (lf 2056379))) (node (node (lf 12416393365) (lf 102263641997370) (lf 140752254009424) (lf 12416393365)) (node (lf 174830805049402) (lf 7600896326860307644468) (lf 174830805049402) (lf 174830805049402)) (node (lf 141302345375905) (lf 1135033558256975974) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244303) (lf 1153006176934510612) (lf 3244303) (lf 3244303))) (node (node (lf 125905424130211) (lf 1144034161180262490) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564270277) (lf 9371864826031473524794) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1022425977131155478) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506491) (lf 1044917583902130198) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812045835) (lf 3457393) (lf 990888686185218086) (lf 1812045835)) (node (lf 130304812884109) (lf 113255335444508) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553901350691461298454544) (lf 9371981929517390020684) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 124809066807384) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 810742499852582956) (lf 114361826525264) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 8043699245025388494892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696388194831515674) (lf 139646433362004) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445872513900345131196) (lf 990888684440387596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 1144026464464650316) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 8043708256622689763380) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971941) (lf 1022413881831981068) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195163) (lf 846777894947979284) (lf 3195163) (lf 3195163))) (node (node (lf 1324114368224616454) (lf 126451354222599) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14698537163) (lf 1135009369000935482) (lf 14698537163) (lf 14698537163)) (node (lf 1941707) (lf 124809334964250) (lf 1941707) (lf 1941707)) (node (lf 3162439) (lf 120956614328346) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155659) (lf 3440973) (lf 1153040262198132762) (lf 155659)) (node (lf 15503515811) (lf 8926462064) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 981886980865081402) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859787) (lf 1022408385615937568) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 3391859) (lf 140748629196838) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 113257214492700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573265) (lf 1144026463994839116) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056419) (lf 17181728956) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1026915282100977708) (lf 140751985410136) (lf 14161191059)) (node (lf 16577405095) (lf 9371864818334892130348) (lf 16577405095) (lf 16577405095)) (node (lf 1126020867820241050) (lf 1008926170815397978) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 69826975096895) (lf 120958896668684) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 18143888236565) (lf 981897977524863054) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 9298086853637220974644) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 1022425976460066828) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473693) (lf 1153022669609173012) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597603) (lf 3490133) (lf 828750298675085344) (lf 1597603)) (node (lf 12416524455) (lf 927836086473162780) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 1035930176930496570) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 1022418281489170468) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017453136398098436) (lf 3391869) (lf 120958090723376) (lf 81000834017453136398098436)) (node (lf 7583703085) (lf 119854821228572) (lf 7583703085) (lf 7583703085)) (node (lf 14698569875) (lf 9371927887421373104206) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 1022431477910601798) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 927840488345157684) (lf 127558113624126) (lf 99516071190675)) (node (lf 12416622761) (lf 1144008871808499756) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 1135026961187274842) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249059040) (lf 140746884366348) (lf 17249059040) (lf 17249059040))) (node (node (lf 1318945) (lf 119852807913479) (lf 1318945) (lf 1318945)) (node (lf 5302181955) (lf 9371927873127721943092) (lf 5302181955) (lf 5302181955)) (node (lf 108203214782563297027211302) (lf 1022424877082640398) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 7674737328758622568468) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3408225) (lf 891800693458386976) (lf 1368199)) (node (lf 1400995) (lf 1026919677798285340) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465414) (lf 1008918473160163404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958119) (lf 124807187660848) (lf 1958119) (lf 1958119))) (node (node (lf 13892706443) (lf 98965106622492) (lf 120958897029176) (lf 13892706443)) (node (lf 12148170899) (lf 8053981212) (lf 12148170899) (lf 12148170899)) (node (lf 6376071191) (lf 1135020364117508174) (lf 6376071191) (lf 6376071191)) (node (lf 13872496543863466164312) (lf 140752723837016) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214797333) (lf 927843786745823290) (lf 1153035867104346182) (lf 2214797333)) (node (lf 1126002723126591642) (lf 9298185928430976794668) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457250336) (lf 1035953266137808996) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211529) (lf 990906276760911886) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 139647037456468) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 1144013269855305780) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 1022425976996937748) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473717) (lf 990888685111476246) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384581) (lf 3309929) (lf 846777896021721124) (lf 1384581)) (node (lf 103915728511147) (lf 1144016568389681180) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 1008918474770874444) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 1022435875017654328) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 7516422151) (lf 14765490238) (lf 11879456911)) (node (lf 103916265447589) (lf 7600896322462261133356) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048137830297449857048) (lf 1035953265466703956) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 208915598884972) (lf 666609716973174796) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 7969822190145161576596) (lf 1144016568389681159) (lf 140752254074968) (lf 7969822190145161576596)) (node (lf 1441185969377509408) (lf 837768494254080052) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1153045214162190496) (lf 138546787582064) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195157) (lf 1153009475469443092) (lf 3195157) (lf 3195157))) (node (node (lf 125905692598437) (lf 1035953267547095140) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 8486430117691059191866) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 892971) (lf 1044959918186889238) (lf 892971) (lf 892971)) (node (lf 3408193) (lf 990882088310046746) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 140747823890458) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 139647037456496) (lf 2751782949) (lf 2751782949)) (node (lf 12248998395249496195084) (lf 8412724206189379584058) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023323630321834) (lf 1022424878290599968) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 3539315) (lf 828759094768107568) (lf 10403045515)) (node (lf 11879637135) (lf 119852807913500) (lf 11879637135) (lf 11879637135)) (node (lf 8265082710607389065360) (lf 1026933971449708622) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 15235514430) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 94565516541959) (lf 17181409374) (lf 12013756563)) (node (lf 101167016493206) (lf 8412643133699505373228) (lf 101167016493206) (lf 101167016493206)) (node (lf 123709890977997) (lf 8486529214475047567450) (lf 123709890977997) (lf 123709890977997)) (node (lf 14093884496544902398014) (lf 76972122685452) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1279039888305635348) (lf 1035941172919189582) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926090784102505085681668) (lf 1026919677798547508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705543946405) (lf 124803965763596) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211553) (lf 120958896734228) (lf 3211553) (lf 3211553)))) (node (node (node (lf 303109) (lf 3424599) (lf 972880884343177248) (lf 303109)) (node (lf 15637749925) (lf 1026915279751708700) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 1135009369001164858) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484269) (lf 1022435873675477028) (lf 16980484269) (lf 16980484269))) (node (node (lf 774698310208405636) (lf 3506557) (lf 1153029268558086192) (lf 774698310208405636)) (node (lf 11879686313) (lf 123153356161052) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 8486529207877977800782) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 1044959921408114758) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 1026919680013271092) (lf 140753058463806) (lf 98966046916740)) (node (lf 34638576115755) (lf 981879284283686956) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087631) (lf 1026943867859796064) (lf 6376087631) (lf 6376087631)) (node (lf 3195139) (lf 1153003977508569102) (lf 3195139) (lf 3195139))) (node (node (lf 15100813465) (lf 126452763508820) (lf 15100813465) (lf 15100813465)) (node (lf 127007486189767) (lf 1008905280631341108) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 124809334865934) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391789) (lf 1153040261795479572) (lf 3391789) (lf 3391789)))) (node (node (node (lf 204817) (lf 3514795) (lf 990910676015448096) (lf 204817)) (node (lf 12550758539) (lf 1135006070465789980) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 112158239785036) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856913489) (lf 1022431476434206768) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140973581) (lf 112155286536199) (lf 101161378496568) (lf 1140973581)) (node (lf 12550824099) (lf 139646433427484) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856315781142) (lf 1026940568519524436) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1024123) (lf 17181671523) (lf 1024123) (lf 1024123))) (node (node (lf 5972959257) (lf 1026922978548154426) (lf 140752253927494) (lf 5972959257)) (node (lf 139100905971885) (lf 9371981911925203976236) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890961569) (lf 125352379547748) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326217) (lf 120955809284110) (lf 3326217) (lf 3326217))) (node (node (lf 55528357437477) (lf 119855693824090) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047094345) (lf 8043699252721969889338) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 124804502634516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 103364160110614) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646737) (lf 3457387) (lf 103365099372580) (lf 1646737)) (node (lf 103915728511141) (lf 1008918473160097820) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 1026932872743518284) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 120958628094008) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 138546786828293) (lf 120959433932868) (lf 14026940557)) (node (lf 134702591025317) (lf 8412553061706957799468) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564262040) (lf 1144039658134208596) (lf 14564262040) (lf 14564262040)) (node (lf 141304224719037) (lf 990876589812301836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 32437539397643) (lf 1026932874152804428) (lf 17181671518) (lf 32437539397643)) (node (lf 175925618933792) (lf 8043699249423435006004) (lf 175925618933792) (lf 175925618933792)) (node (lf 811075) (lf 1022395190134030348) (lf 811075) (lf 811075)) (node (lf 3162391) (lf 990882087907393556) (lf 3162391) (lf 3162391))) (node (node (lf 8412490009117514285188) (lf 125353252028516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 9371873833230728282170) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 1022413882771505178) (lf 811083) (lf 811083)) (node (lf 3522881) (lf 990888685379911706) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1153012774809681952) (lf 1597573)) (node (lf 3288670245) (lf 139646903238776) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531337228) (lf 9298167921729048674362) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584194637) (lf 124809335013408) (lf 7584194637) (lf 7584194637))) (node (node (lf 1155085) (lf 3424633) (lf 891816092124102704) (lf 1155085)) (node (lf 16040386703) (lf 7516880924) (lf 16040386703) (lf 16040386703)) (node (lf 1008921229187940496) (lf 1135020364117213262) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121131109) (lf 17181925438) (lf 8121131109) (lf 8121131109))) (node (node (lf 46731190509587) (lf 94567060668460) (lf 972886377069330494) (lf 46731190509587)) (node (lf 135252279607446) (lf 9298086849239174463532) (lf 135252279607446) (lf 135252279607446)) (node (lf 1135030266232520908) (lf 9371972930014716657754) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1153061709118619886) (lf 1153029266142167052) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10805797007) (lf 113258624122958) (lf 10805797007) (lf 10805797007)) (node (lf 125907840311491) (lf 1135006070466052148) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 1022399588314824718) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424547) (lf 120956211675156) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1351813) (lf 3391835) (lf 140750106132512) (lf 1351813)) (node (lf 1400875) (lf 1135001672419213340) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 9372080998813587701818) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 1022413883576811558) (lf 7584211047) (lf 7584211047))) (node (node (lf 918828891648401540) (lf 3408255) (lf 1153035865627951152) (lf 918828891648401540)) (node (lf 3959857203) (lf 125351842578460) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 9371972923417646891086) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800679) (lf 124808529166416) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 98964099989511) (lf 1153040265016705092) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 8412724198492798189612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913288357932669026382) (lf 1035951067651424352) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3293443) (lf 1153018271159943182) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 9060614228) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 1026919678603984948) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 140754333843470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522861) (lf 140747421237268) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598057) (lf 3457381) (lf 1044956070567280672) (lf 598057)) (node (lf 24741897609229) (lf 102260219002908) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967695) (lf 8412697194487219961932) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 1044959919931719728) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 5637373959) (lf 990906279579484216) (lf 2214731789)) (node (lf 31339638579221) (lf 7600869300864496861228) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 1135026961187029076) (lf 6510288981) (lf 6510288981)) (node (lf 2072827) (lf 17180680286) (lf 2072827) (lf 2072827))) (node (node (lf 12416393367) (lf 102262098051077) (lf 1153040265822011472) (lf 12416393367)) (node (lf 1135011022429913260) (lf 1144008871808794668) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345441489) (lf 1144039658134372452) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326221) (lf 990874391325884436) (lf 3326221) (lf 3326221))) (node (node (lf 88255274378863047984037892) (lf 1135026961925505114) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 918836586081779770) (lf 14564270279) (lf 14564270279)) (node (lf 128108541542600) (lf 1022407285433204758) (lf 128108541542600) (lf 128108541542600)) (node (lf 3391803) (lf 936831192174034966) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7379454317793767374980) (lf 3375473) (lf 1044956070835716132) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 112158239719452) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418129) (lf 1035940071998275660) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023669) (lf 124807724630084) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 139646903238684) (lf 108864268386374) (lf 1204243)) (node (lf 134702322458773) (lf 9371783753541599313964) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696389844703002698) (lf 1144040757645852756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 139104664527037) (lf 720652912501719052) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10404224881745549475850) (lf 112158239719431) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13624713411) (lf 918833288083767348) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1022405085738827788) (lf 1859779) (lf 1859779)) (node (lf 3293463) (lf 7305703368091958116372) (lf 3293463) (lf 3293463))) (node (node (lf 1368103) (lf 1144039658738401380) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 1035930175722389562) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 1022425977399590938) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260741) (lf 120958896783386) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 792721501656055840) (lf 1335435)) (node (lf 7046832169) (lf 1144052852877934716) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 1026922977675739194) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 140752723378208) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 3539321) (lf 103365904941104) (lf 42334217805837)) (node (lf 130853696258190) (lf 1008926169741606940) (lf 130853696258190) (lf 130853696258190)) (node (lf 745555) (lf 8486484171881704013902) (lf 745555) (lf 745555)) (node (lf 8389566549) (lf 124809335308356) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801187861) (lf 1144008871808172039) (lf 120960775290942) (lf 46732801187861)) (node (lf 8120639541) (lf 1026915279752036396) (lf 8120639541) (lf 8120639541)) (node (lf 138553297944780) (lf 9371981937213971415130) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304291885280) (lf 1153040261258608652) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10738679958) (lf 1144027563976278094) (lf 10738679958) (lf 10738679958)) (node (lf 1026930679425286276) (lf 8486484157588052852788) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 1022408384407977998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260709) (lf 990899680093700116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3539291) (lf 140748226281504) (lf 319495)) (node (lf 1417387) (lf 927840484519739420) (lf 1417387) (lf 1417387)) (node (lf 44535523106831) (lf 927853681478058060) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 124809335062566) (lf 7449927759) (lf 7449927759))) (node (node (lf 1216014781417381894) (lf 3539327) (lf 1044956071641022512) (lf 1216014781417381894)) (node (lf 11289668610479358230546) (lf 126451354222620) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6376071251) (lf 9371981930616901648462) (lf 6376071251) (lf 6376071251)) (node (lf 2089207) (lf 124809335472216) (lf 2089207) (lf 2089207))) (node (node (lf 1677910037) (lf 1144013269854748679) (lf 140750642462788) (lf 1677910037)) (node (lf 1126003273486450858) (lf 9371954890327439704108) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332689952801) (lf 1144037459111051360) (lf 53332689952801) (lf 53332689952801)) (node (lf 3514795) (lf 140747018321934) (lf 3514795) (lf 3514795))) (node (node (lf 87650737709102135901454371) (lf 138547391594580) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4899528773) (lf 1035926878395613236) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 1022413882368851988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195187) (lf 720658410059857942) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1384583) (lf 3408231) (lf 1153049058693939232) (lf 1384583)) (node (lf 11068532859376786292772) (lf 1035930175722176540) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781587041621250719886) (lf 9298140910026889052236) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488242360368) (lf 1022424879901212728) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436088337) (lf 125353251864604) (lf 120958627856440) (lf 5436088337)) (node (lf 11363716797751741530132) (lf 8412526040109193527340) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120901657) (lf 123152819290196) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 6789068428839538032652) (lf 2072701) (lf 2072701))) (node (node (lf 14563877013) (lf 102263507845178) (lf 140751447769168) (lf 14563877013)) (node (lf 4228325425) (lf 837768492375031860) (lf 4228325425) (lf 4228325425)) (node (lf 1153045214430691536) (lf 1144040757645934694) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3260687) (lf 6789122476433113088020) (lf 3260687) (lf 3260687))) (node (node (lf 99517413499043) (lf 123154228772960) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012101) (lf 927843783457488954) (lf 15638012101) (lf 15638012101)) (node (lf 128108541313192) (lf 1022431474689376278) (lf 128108541313192) (lf 128108541313192)) (node (lf 3522875) (lf 140747555454998) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3482023) (lf 1153018272770555942) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 981897974504865820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461164236816) (lf 112158240014412) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 15235514556) (lf 2007219) (lf 2007219))) (node (node (lf 5570224147) (lf 837764097616855084) (lf 140751448539216) (lf 5570224147)) (node (lf 9002839869819446395028) (lf 8265060173910305767468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825607806998102042) (lf 138546787582036) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513900345000124) (lf 792710506539778060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 1144026463994478599) (lf 12550627467) (lf 12550627467)) (node (lf 14161633475) (lf 8265069185507607035956) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1022418279878557708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 828743699457835028) (lf 3277083) (lf 3277083))) (node (node (lf 11342766243) (lf 126452763656294) (lf 11342766243) (lf 11342766243)) (node (lf 13893197963) (lf 1144016568389894202) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 124804905287706) (lf 1941675) (lf 1941675)) (node (lf 3211591) (lf 990899680496353306) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286731) (lf 3457357) (lf 120956614590490) (lf 286731)) (node (lf 15503515811) (lf 9060679792) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 981886981401952314) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 1022413883174158368) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 3424627) (lf 846777896827027504) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 113257751363612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 9372081008709192351820) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 17181925564) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1035922481221517356) (lf 14765490270) (lf 10403111059)) (node (lf 16577405079) (lf 927836086876094508) (lf 16577405079) (lf 16577405079)) (node (lf 1126020867820175514) (lf 1008926171352268890) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 69826438225983) (lf 103363489021964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 1008919575154917454) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 9371873829932193398836) (lf 55530505183301) (lf 55530505183301)) (node (lf 134705812644037) (lf 1022431474018287628) (lf 134705812644037) (lf 134705812644037)) (node (lf 3490077) (lf 882808890990297108) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 1153022670414479392) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 94563637493788) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 9298194943326812946490) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 124807187562532) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787531) (lf 3416479) (lf 96763331985456) (lf 112709673787531)) (node (lf 7583703081) (lf 1135026961187029020) (lf 7583703081) (lf 7583703081)) (node (lf 119860928987282) (lf 1008919573745631310) (lf 119860928987282) (lf 119860928987282)) (node (lf 16980549861) (lf 1022435875957178438) (lf 16980549861) (lf 16980549861))) (node (node (lf 810731505810817156) (lf 98964972666932) (lf 17181671486) (lf 810731505810817156)) (node (lf 12416622745) (lf 8265123224305089069100) (lf 12416622745) (lf 12416622745)) (node (lf 6510338127) (lf 1144034160576233562) (lf 6510338127) (lf 6510338127)) (node (lf 17249042656) (lf 1153049057351761932) (lf 17249042656) (lf 17249042656))) (node (node (lf 2214830105) (lf 123154228576340) (lf 2214830105) (lf 2214830105)) (node (lf 6912860231) (lf 8412724202890844700724) (lf 6912860231) (lf 6912860231)) (node (lf 131407277777063) (lf 1022425976594284558) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260711) (lf 990906277163565076) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3440993) (lf 990906277968871456) (lf 1630343)) (node (lf 1532075) (lf 1035926877187244060) (lf 1532075) (lf 1532075)) (node (lf 100949364644900102929465358) (lf 1026932871938080844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 103365905178672) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706443) (lf 102263507337244) (lf 140750106329144) (lf 13892706443)) (node (lf 1532083) (lf 138546787516444) (lf 1532083) (lf 1532083)) (node (lf 5973270551) (lf 1144027563506466894) (lf 5973270551) (lf 5973270551)) (node (lf 13872496543863466164280) (lf 140754334449752) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410069) (lf 927843786880041018) (lf 972886377472131142) (lf 3825410069)) (node (lf 103916399665325) (lf 9371972904725949218860) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401054597152) (lf 1035953266674679908) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227913) (lf 1153035863346249742) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 1026940570734198874) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 9372080995515052818484) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227497) (lf 1022431474555158548) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506485) (lf 1153018271696814102) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646725) (lf 3342697) (lf 828752495550857252) (lf 1646725)) (node (lf 103915460059301) (lf 927853678659469340) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 9298167931624653324364) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 972878682836893752) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 9060614172) (lf 12617236542) (lf 14026940559)) (node (lf 103916265447573) (lf 837764094328520748) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034163400) (lf 125351842578516) (lf 15034163400) (lf 15034163400)) (node (lf 1711436586065756268) (lf 1153002877862707212) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 1144016568994218042) (lf 140751984640088) (lf 1269787)) (node (lf 175926021652528) (lf 9371783757939645825076) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859683) (lf 139646433427568) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 6789140490831622602772) (lf 3227925) (lf 3227925))) (node (node (lf 125906229469349) (lf 1035953267681312868) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 927843785336537146) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 1022405086678351898) (lf 909411) (lf 909411)) (node (lf 3440961) (lf 990883187821690906) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1153049058291286042) (lf 1138821)) (node (lf 3288670247) (lf 138547391594616) (lf 3288670247) (lf 3288670247)) (node (lf 100344827885064449117683724) (lf 8486511182484352008250) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 1022425977802244128) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3252619) (lf 1153022671488221232) (lf 11476885643)) (node (lf 16040468647) (lf 123151745450012) (lf 16040468647) (lf 16040468647)) (node (lf 941365585509941392) (lf 1035941170838667342) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9224480056518695862450) (lf 15234482238) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 94566053412869) (lf 140753059151976) (lf 14161240211)) (node (lf 135252279705766) (lf 8486430109994477797420) (lf 135252279705766) (lf 135252279705766)) (node (lf 139103322218715) (lf 1026940569324912730) (lf 139103322218715) (lf 139103322218715)) (node (lf 14093884496544365527102) (lf 140746884104204) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279039888305635340) (lf 1035941173053407310) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926681079912863791333380) (lf 1035926877187506228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229124) (lf 1044959917515800588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244321) (lf 103364025892884) (lf 3244321) (lf 3244321)))) (node (node (node (lf 565253) (lf 3277145) (lf 120958896832544) (lf 565253)) (node (lf 12416589993) (lf 1035922479140667420) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 1144016568390123578) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 124809335046180) (lf 15906480301) (lf 15906480301))) (node (node (lf 918813498284261508) (lf 3539325) (lf 1153030368069730352) (lf 918813498284261508)) (node (lf 11879686289) (lf 1135030259721961500) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 1026933972255146062) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 140752723689542) (lf 8523817079) (lf 8523817079))) (node (node (lf 98966248267908) (lf 1035926879268028468) (lf 7674737355146901635140) (lf 98966248267908)) (node (lf 32439015923739) (lf 981879284820557868) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523604059) (lf 1026943868396666976) (lf 8523604059) (lf 8523604059)) (node (lf 3227907) (lf 1153011674090078222) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 7516880901) (lf 15100813457) (lf 15100813457)) (node (lf 127007486173379) (lf 9298167918430513791028) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 124804099981326) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440941) (lf 120956211937300) (lf 3440941) (lf 3440941)))) (node (node (node (lf 335889) (lf 3375461) (lf 972865486751203360) (lf 335889)) (node (lf 1417261) (lf 1144013269854748700) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 1135019264605585484) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856716849) (lf 1022435874480783408) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731791) (lf 113258757996572) (lf 140749836894264) (lf 2214731791)) (node (lf 12550824083) (lf 1144052852273938460) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557378146326) (lf 1035947767908483156) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1040507) (lf 17181728988) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 1026922978682372154) (lf 140750776680518) (lf 5973155865)) (node (lf 103916332548268) (lf 94566053969964) (lf 103916332548268) (lf 103916332548268)) (node (lf 141302345474257) (lf 1135032458745348196) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195149) (lf 140752253468686) (lf 3195149) (lf 3195149))) (node (node (lf 55528894308389) (lf 119854284357639) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159881) (lf 8265060181606887161914) (lf 7047159881) (lf 7047159881)) (node (lf 108807751456828358694338600) (lf 1044959918052671508) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309881) (lf 140750106050582) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384601) (lf 3506539) (lf 140750106165284) (lf 1384601)) (node (lf 97318390243469) (lf 1026932871938015260) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 1026932873280389196) (lf 62127843434513) (lf 62127843434513)) (node (lf 811059) (lf 1044959920468590648) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 138547391594524) (lf 1044942878306795588) (lf 11879587985)) (node (lf 134702591025301) (lf 8486340038001930223660) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866572952) (lf 126451354222676) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304224653533) (lf 1153006176397639692) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 50031738724379) (lf 1035940073407561804) (lf 140753058463838) (lf 50031738724379)) (node (lf 4765294659) (lf 8265060178308352278580) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 1022398488668962828) (lf 811043) (lf 811043)) (node (lf 3211543) (lf 1153011674492731412) (lf 3211543) (lf 3211543))) (node (node (lf 8412526037914533249156) (lf 125352379449351) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107521035) (lf 981886979388637242) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 1022418280818081818) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 1153018271965249562) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 846773497706709024) (lf 1138823)) (node (lf 3825541157) (lf 139646433427463) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082885) (lf 9371954898024021098554) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 138003474546720) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740957921293) (lf 3449251) (lf 936852088397889584) (lf 24740957921293)) (node (lf 96768433111182) (lf 8053751836) (lf 96768433111182) (lf 96768433111182)) (node (lf 1728595) (lf 1144027563506171982) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 1022425980218163268) (lf 8121131093) (lf 8121131093))) (node (node (lf 46732801122323) (lf 1135001673023848492) (lf 108857959956542) (lf 46732801122323)) (node (lf 135251876954262) (lf 9371873825534146887724) (lf 135251876954262) (lf 135251876954262)) (node (lf 123160135155916) (lf 1035947768579670106) (lf 123160135155916) (lf 123160135155916)) (node (lf 140754603163886) (lf 1153035863212032012) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 10805764239) (lf 1135020364721520718) (lf 10805764239) (lf 10805764239)) (node (lf 125907840344261) (lf 1144013269855010868) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022401787338113038) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178789) (lf 81370169196564) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3440987) (lf 972865486348337184) (lf 1613957)) (node (lf 3959791659) (lf 1144008871808172060) (lf 3959791659) (lf 3959791659)) (node (lf 1695823) (lf 927853679062138956) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 1022424878693253158) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 3441023) (lf 990910677089189936) (lf 1171471)) (node (lf 3557187619) (lf 125352379449372) (lf 3557187619) (lf 3557187619)) (node (lf 102762974708232082422267924) (lf 1035941171509903438) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1040503) (lf 1044959922079203408) (lf 1040503) (lf 1040503))) (node (node (lf 1253527) (lf 1135006071070359604) (lf 120959433162820) (lf 1253527)) (node (lf 11585104749883086422042) (lf 1008900882047959084) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 9371981940512506298464) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 1153022669206519822) (lf 3326211) (lf 3326211))) (node (node (lf 2885984291) (lf 8926462036) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 1026919679140855860) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1908841) (lf 1022405086275698708) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 1153049057888632852) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869320014184452) (lf 3506533) (lf 140752253616160) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 981886979388424220) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 8486484170782192386124) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 140752723509296) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 9060384796) (lf 1153035866164822072) (lf 3288473613)) (node (lf 29140480991253) (lf 810742496564248620) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 1144034160575987796) (lf 8120901717) (lf 8120901717)) (node (lf 2089211) (lf 17181728862) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 102263507779642) (lf 120960238469200) (lf 14563877015)) (node (lf 138551150149804) (lf 9372080991117006307372) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709622460577) (lf 9372081021903331885156) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162383) (lf 846761402273316884) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 1144034160575987717) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 918836586618650682) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542568) (lf 124807187447830) (lf 128108541542568) (lf 128108541542568)) (node (lf 3440955) (lf 1044956069896192022) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3408241) (lf 140748494979108) (lf 1138699)) (node (lf 130304812884133) (lf 1135019264605519900) (lf 130304812884133) (lf 130304812884133)) (node (lf 101553310987325458780586000) (lf 1035940072535146572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 124807858847814) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 139646432673799) (lf 140750777450566) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 7600977387255553949740) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844703002650) (lf 8053981268) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 139104127525053) (lf 1153009474932572172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10404368996933625331722) (lf 1135019265209892940) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161584323) (lf 9371864822732938641460) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1022407284762116108) (lf 1859747) (lf 1859747)) (node (lf 3326231) (lf 990888684977258516) (lf 3326231) (lf 3326231))) (node (node (lf 1324080283297005574) (lf 126451354222597) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13758980235) (lf 102262098264122) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 1022431474957811738) (lf 1958125) (lf 1958125)) (node (lf 3293509) (lf 1044938477978583066) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1153018272367902752) (lf 1597579)) (node (lf 7046897705) (lf 810742494416699420) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 9298185936127558189114) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 140754333990944) (lf 8389501005) (lf 8389501005))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 1044938479454978096) (lf 80999653353768227677749252)) (node (lf 130853696225422) (lf 1026940568519524380) (lf 130853696225422) (lf 130853696225422)) (node (lf 6107586627) (lf 981897975981359182) (lf 6107586627) (lf 6107586627)) (node (lf 8389566517) (lf 124807723860036) (lf 8389566517) (lf 8389566517))) (node (node (lf 83417800140907063963435012) (lf 1144008872412823596) (lf 118753564753982) (lf 83417800140907063963435012)) (node (lf 8120639529) (lf 1035922479140995116) (lf 8120639529) (lf 8120639529)) (node (lf 138553499295948) (lf 119854821408858) (lf 138553499295948) (lf 138553499295948)) (node (lf 17249059068) (lf 120955675066380) (lf 17249059068) (lf 17249059068))) (node (node (lf 10738679950) (lf 1144027563506122759) (lf 10738679950) (lf 10738679950)) (node (lf 1026932878448541828) (lf 981883682330198068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798918) (lf 1022413881966198798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 882786897133862932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3244383) (lf 990899680899006496) (lf 581639)) (node (lf 11611234467) (lf 98961684070428) (lf 11611234467) (lf 11611234467)) (node (lf 61029271347279) (lf 9298086866831360507980) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523735119) (lf 1044959919260631078) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187983) (lf 94560953008135) (lf 140752253747248) (lf 1187983)) (node (lf 1482931) (lf 126451891093532) (lf 1482931) (lf 1482931)) (node (lf 5973368903) (lf 113257751642190) (lf 5973368903) (lf 5973368903)) (node (lf 2023655) (lf 124809066037336) (lf 2023655) (lf 2023655))) (node (node (lf 2214797335) (lf 1144013270459334708) (lf 7969930297422576746566) (lf 2214797335)) (node (lf 1126003273486450842) (lf 8486529189186280128556) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332287299617) (lf 1135030259722158176) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 1153029266276384782) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 139646433132549) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 9371981916323250487348) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 1022418280415428628) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375413) (lf 747680007824130070) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646727) (lf 3424615) (lf 846773497975144484) (lf 1646727)) (node (lf 11068532859376786292748) (lf 102262098051100) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1071971074416656526) (lf 9371927886321861476428) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312604388730732592) (lf 1022425979412856888) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 126450682527751) (lf 1044956072177893432) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 810742498443296812) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 123153356161108) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711436586065756268) (lf 846758103201513484) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416458905) (lf 102263642062906) (lf 1153049061915164752) (lf 12416458905)) (node (lf 4228325409) (lf 8043618184630142189620) (lf 4228325409) (lf 4228325409)) (node (lf 1013430876934635680) (lf 1135033558257041510) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293455) (lf 846764700808249364) (lf 3293455) (lf 3293455))) (node (node (lf 125905692565667) (lf 123154362990688) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335817) (lf 8043708259921224646714) (lf 14564335817) (lf 14564335817)) (node (lf 128108407095464) (lf 1022435872735952918) (lf 128108407095464) (lf 128108407095464)) (node (lf 3277119) (lf 846764701210902554) (lf 3277119) (lf 3277119)))) (node (node (node (lf 5033271307) (lf 3506545) (lf 103365233590310) (lf 5033271307)) (node (lf 8707709976289488486564) (lf 1008919572671741980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573325) (lf 1135019264605814860) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 127555966140515) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 927836090164428844) (lf 120960776110168) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 8412634126500250615852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439131) (lf 139646433427540) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 1153018271025725452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 1144026464598868044) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 8412643138097551884340) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 124807187365900) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375389) (lf 7969822183543728963604) (lf 3375389) (lf 3375389))) (node (node (lf 1384615) (lf 1144040758115811430) (lf 1384615) (lf 1384615)) (node (lf 14698504387) (lf 8265123232001670463546) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 1044959918455324698) (lf 1958115) (lf 1958115)) (node (lf 3342663) (lf 1153029267081691162) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286739) (lf 3490125) (lf 1044956070164627482) (lf 286739)) (node (lf 1892519) (lf 138547391594608) (lf 1892519) (lf 1892519)) (node (lf 44535388872717) (lf 9298140900131284402234) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 1022418281220735008) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3473779) (lf 7969822198936891752496) (lf 11476770955)) (node (lf 11879669927) (lf 1135020364117164060) (lf 11879669927) (lf 11879669927)) (node (lf 123709085556881) (lf 981897974504915022) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 124807723647038) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 94565516541957) (lf 127558114312296) (lf 12013723795)) (node (lf 12013854871) (lf 8043708252224643252268) (lf 12013854871) (lf 12013854871)) (node (lf 9224362949183415074970) (lf 9298167939321234718810) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529118) (lf 140750105968652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15944730714125) (lf 1026933973664432206) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 981883680853753908) (lf 55531042054213) (lf 55531042054213)) (node (lf 134705812644005) (lf 1022435872064864268) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522845) (lf 891816090245054484) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106501) (lf 3359063) (lf 882808891795603488) (lf 106501)) (node (lf 11879653541) (lf 981879282806915100) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 9371981919621785370682) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 1022424878559035428) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835723) (lf 3441021) (lf 140749300023344) (lf 112711552835723)) (node (lf 7583703057) (lf 1144034160575987740) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 1008919574282502222) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549813) (lf 124809335324742) (lf 16980549813) (lf 16980549813))) (node (node (lf 83572884127876) (lf 98961684070407) (lf 127550328913982) (lf 83572884127876)) (node (lf 101716906541208) (lf 8412697176895033917484) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523620447) (lf 9372081016405773746266) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 1153002877996924942) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 123154362794068) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 8486511179185817124916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 1022431474152505358) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309863) (lf 1153035863748902932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 139271) (lf 3473761) (lf 936836689732173856) (lf 139271)) (node (lf 1400971) (lf 98963563118620) (lf 1400971) (lf 1400971)) (node (lf 100949364644900102929432590) (lf 1035940071327039564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2089199) (lf 138001327194160) (lf 2089199) (lf 2089199))) (node (node (lf 1695887) (lf 102263641554972) (lf 972878680487870520) (lf 1695887)) (node (lf 1466531) (lf 139646433361948) (lf 1466531) (lf 1466531)) (node (lf 6375923735) (lf 9372081009808703979598) (lf 6375923735) (lf 6375923735)) (node (lf 13872496543863466033208) (lf 15235514462) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972893717) (lf 102263507550266) (lf 120959567380550) (lf 5972893717)) (node (lf 139100906021045) (lf 1035922479812231212) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961617) (lf 9298194966416557129828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260681) (lf 972855591146553358) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 1026940570868416602) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 7600977394952135344186) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 1022435872601735188) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522869) (lf 891816090379272214) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253521) (lf 3359083) (lf 990893084097576996) (lf 1253521)) (node (lf 95119232770189) (lf 112155823800348) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 9371954907919625748556) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 120958627897400) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 8926461980) (lf 17181409342) (lf 10805715085)) (node (lf 134702859493557) (lf 8043618180232095678508) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159866572952) (lf 125352379449428) (lf 123159866572952) (lf 123159866572952)) (node (lf 208915598835820) (lf 990874390789013516) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 32437539397651) (lf 927853682350473292) (lf 1153049062452035672) (lf 32437539397651)) (node (lf 175926021652512) (lf 7600977391653600460852) (lf 175926021652512) (lf 175926021652512)) (node (lf 827491) (lf 1144052852273938544) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 846766899831537684) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 125353251962980) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 927843785873408058) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 1022407285701640218) (lf 909387) (lf 909387)) (node (lf 3473729) (lf 846773497304055834) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1153011675298037792) (lf 1204357)) (node (lf 3825541159) (lf 138547525812344) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386380) (lf 1008908578629353530) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194661) (lf 1022431475360464928) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624369291) (lf 3375481) (lf 103365904678960) (lf 13624369291)) (node (lf 16040468623) (lf 125351037141020) (lf 16040468623) (lf 16040468623)) (node (lf 1008921229322190992) (lf 113257214541902) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007157) (lf 16845094974) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 94566926450732) (lf 120959432949822) (lf 7748434236364146507923)) (node (lf 135252279705750) (lf 927836088755142700) (lf 135252279705750) (lf 135252279705750)) (node (lf 139103053766861) (lf 1026940569861783642) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457101795695841518534718) (lf 990899679556829196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1279038238836817932) (lf 113258624057422) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115943860034904068) (lf 98963563380788) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074085041039229092) (lf 140752723214348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277089) (lf 1044938477575929876) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 3342681) (lf 103364831199264) (lf 1155205)) (node (lf 15637815465) (lf 94565516541980) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 1135009369001230394) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 1044959919126413348) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7969930285327948841008) (lf 7527046280383705464964)) (node (lf 97318323159184) (lf 1144037459110920220) (lf 97318323159184) (lf 97318323159184)) (node (lf 64327403610133) (lf 1026933972792016974) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147495) (lf 1022435876628267088) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 98964972896308) (lf 990910678431367236) (lf 1237015)) (node (lf 11585104751532957909034) (lf 9298140892434703007788) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 9371972933313251541088) (lf 69825364451407) (lf 69825364451407)) (node (lf 3252619) (lf 1153012773601722382) (lf 3252619) (lf 3252619))) (node (node (lf 123156108083344) (lf 8926396500) (lf 123156108083344) (lf 123156108083344)) (node (lf 927851487757353094) (lf 9371954894725486215220) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266394278) (lf 1044959917650018318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 1044956069761974292) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598033) (lf 3391845) (lf 1153040262600785952) (lf 598033)) (node (lf 26941055131685) (lf 918836583665713180) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967751) (lf 1144026463994544204) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 124809335144496) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3288473615) (lf 5637373957) (lf 990899682509619256) (lf 3288473615)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 12618104422855913029654) (lf 119854284357716) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 1007707) (lf 17181925596) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 1035930177802911802) (lf 990910679236673616) (lf 10268893333)) (node (lf 138551150198964) (lf 1144008871808729132) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709890896033) (lf 1144039658134306916) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244301) (lf 140747018584078) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 119855693889626) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 8412634134196832010298) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 140752723279892) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326265) (lf 120956345892886) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1646745) (lf 3539307) (lf 140748494716964) (lf 1646745)) (node (lf 103915728511117) (lf 1035940071326973980) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 9298185946023162839116) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 140749837197368) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 138546786828295) (lf 140750643232836) (lf 14027071633)) (node (lf 103915996881045) (lf 837764096207568940) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159866572952) (lf 126451891093588) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304224653501) (lf 846764700271378444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 50031738707987) (lf 112159112429644) (lf 50031738707987) (lf 50031738707987)) (node (lf 97322144410151951708749891) (lf 8412634130898297126964) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876195) (lf 1022399588180606988) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 6789194534027151147028) (lf 3227927) (lf 3227927))) (node (node (lf 8412526040113556504708) (lf 1135032459349426276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 1008908577555513402) (lf 13893214411) (lf 13893214411)) (node (lf 1007659) (lf 124807187480602) (lf 1007659) (lf 1007659)) (node (lf 3490115) (lf 990893083426488346) (lf 3490115) (lf 3490115))))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 7969786161343779700768) (lf 1204359)) (node (lf 7046766629) (lf 139647037456504) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 8486529196882861523002) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 124805307940896) (lf 8389501029) (lf 8389501029))) (node (node (lf 42333143965709) (lf 3473785) (lf 972880885416919088) (lf 42333143965709)) (node (lf 130853696258214) (lf 138546787287068) (lf 130853696258214) (lf 130853696258214)) (node (lf 696403) (lf 8265123242996786741326) (lf 696403) (lf 696403)) (node (lf 8121131061) (lf 1022431477776384068) (lf 8121131061) (lf 8121131061))) (node (node (lf 46731190542357) (lf 1144008871808172037) (lf 120960238354494) (lf 46731190542357)) (node (lf 1515577) (lf 981879282807242796) (lf 1515577) (lf 1515577)) (node (lf 138553499295962) (lf 1035947769116541018) (lf 138553499295962) (lf 138553499295962)) (node (lf 140204511772910) (lf 990910674673270796) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10403111055) (lf 1135020364855738446) (lf 10403111055) (lf 10403111055)) (node (lf 918844288368394372) (lf 8265123228703135580212) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1022405085873045518) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1044916484390240276) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3473755) (lf 120957016981536) (lf 122887)) (node (lf 3959775267) (lf 837768490630152220) (lf 3959775267) (lf 3959775267)) (node (lf 52232238784587) (lf 8043708269816829296716) (lf 52232238784587) (lf 52232238784587)) (node (lf 7584211023) (lf 1022425978204897318) (lf 7584211023) (lf 7584211023))) (node (node (lf 1215980696489771014) (lf 3473791) (lf 1153040263674527792) (lf 1215980696489771014)) (node (lf 3959840803) (lf 1135032458745249820) (lf 3959840803) (lf 3959840803)) (node (lf 12544308434414017740820) (lf 1035941172046774350) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974951) (lf 140751447810128) (lf 974951) (lf 974951))) (node (node (lf 1237139) (lf 1144013269854748677) (lf 1044956072983199812) (lf 1237139)) (node (lf 103916399648923) (lf 1008900882584829996) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690018385) (lf 123153356292192) (lf 53332690018385) (lf 53332690018385)) (node (lf 3416479) (lf 140750105985038) (lf 3416479) (lf 3416479))) (node (node (lf 3422855203) (lf 8053751815) (lf 3422855203) (lf 3422855203)) (node (lf 1035941177349128326) (lf 9371972909123995729972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243941) (lf 1022407285298987028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244337) (lf 990876590483390486) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187975) (lf 3539301) (lf 1044923081460269088) (lf 1187975)) (node (lf 59926403915789) (lf 1008908577555300380) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074416656582) (lf 981896876469731404) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510992432) (lf 140754334122032) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 119855693643804) (lf 990910677626060856) (lf 5435957261)) (node (lf 31339638464533) (lf 8043591158634331406380) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288969) (lf 1026943867054456916) (lf 6510288969) (lf 6510288969)) (node (lf 2056411) (lf 140753059471464) (lf 2056411) (lf 2056411))) (node (node (lf 10805780629) (lf 102262098051079) (lf 1044956073788506192) (lf 10805780629)) (node (lf 8523341883) (lf 7527109350565335220276) (lf 8523341883) (lf 8523341883)) (node (lf 141302345441441) (lf 126451891175526) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211535) (lf 990876590349172756) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414894044227608580) (lf 1144034161046044762) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399365) (lf 9298077849736501100602) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 1022424877619511318) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473723) (lf 140752253534230) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006739467) (lf 3441009) (lf 846773498109362214) (lf 1006739467)) (node (lf 130303739076749) (lf 1144026463994478620) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901283135817486237712) (lf 9298194953222417596492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 124808529936464) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 139647037456412) (lf 972891881338503248) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 918828887621337132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844702937114) (lf 138546787516500) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445872513900345131228) (lf 846773496364531724) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 1144026463994478597) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 927840484922605620) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1022408384273760268) (lf 1876069) (lf 1876069)) (node (lf 3162395) (lf 1153018271562596372) (lf 3162395) (lf 3162395))) (node (node (lf 10847144904496058220550) (lf 126452763590758) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893198019) (lf 102262635135034) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 1022435873004388378) (lf 1941731) (lf 1941731)) (node (lf 3342661) (lf 140750106083354) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 7969822190140798730272) (lf 1335443)) (node (lf 11342766245) (lf 837764092583575580) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 9371972912422530613306) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 1022408385884373028) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 140750106263600) (lf 81000833945388945089052676)) (node (lf 130853293572238) (lf 1035947767908483100) (lf 130853293572238) (lf 130853293572238)) (node (lf 6107586579) (lf 981897976518230094) (lf 6107586579) (lf 6107586579)) (node (lf 7852564565) (lf 1044959921273897028) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980732527781374738436) (lf 837768495663366196) (lf 140751984590910) (lf 83418980732527781374738436)) (node (lf 8120639513) (lf 94565516869676) (lf 8120639513) (lf 8120639513)) (node (lf 6510338139) (lf 1135026961187209306) (lf 6510338139) (lf 6510338139)) (node (lf 141304291885280) (lf 1044956069225103372) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10738647182) (lf 1144027564110495822) (lf 10738647182) (lf 10738647182)) (node (lf 1026932878649892996) (lf 981883682867068980) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798886) (lf 1022418280012775438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 8560172037099036901396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3318163) (lf 882793494203629600) (lf 1171591)) (node (lf 12550774955) (lf 981883680853491740) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784527) (lf 9371873843126332932172) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 1022418282294476848) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892722831) (lf 94567060045852) (lf 140749300285488) (lf 13892722831)) (node (lf 12550840499) (lf 1135033558256893980) (lf 12550840499) (lf 12550840499)) (node (lf 6376071239) (lf 1135020364117442638) (lf 6376071239) (lf 6376071239)) (node (lf 66528440295481) (lf 1044959922616074328) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825410071) (lf 918836587491065914) (lf 990906280519008326) (lf 3825410071)) (node (lf 1126003273486385306) (lf 1026915280557473836) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1585320401457315920) (lf 1144037459111116896) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3383707) (lf 990900779202691086) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 139646903238740) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 98964100481076) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243881) (lf 124807187431444) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391797) (lf 846773497035620374) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187973) (lf 3457383) (lf 990888686051000356) (lf 1187973)) (node (lf 11068532857727317475340) (lf 102262634922012) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071971074416623758) (lf 8412724216084984234060) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974965) (lf 1022431476971077688) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 126452897726492) (lf 140752253812792) (lf 9731956877)) (node (lf 11363716797751741415444) (lf 9371756731943835041836) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 66526426865737) (lf 1135030259721961556) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711436586065756268) (lf 7969660049559096819724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 1135009369605242938) (lf 120960775340120) (lf 14563942553)) (node (lf 4228259873) (lf 8264979113515059462196) (lf 4228259873) (lf 4228259873)) (node (lf 1153045214430691488) (lf 1144040757646000230) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326223) (lf 7969714097152671875092) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436579) (lf 1144037459580928096) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 8265069188806141919290) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 124809334931478) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 990879889286758426) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812062219) (lf 3539313) (lf 140750106181670) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1026933971449659420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 1144026463994773580) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023635) (lf 127558584074344) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 94566926155820) (lf 118759873036376) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 8486421102795223040044) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733373595) (lf 1144052852273938516) (lf 121510733373595) (lf 121510733373595)) (node (lf 9335178535360133824700) (lf 990893082486964236) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698373275) (lf 113258623828046) (lf 14698373275) (lf 14698373275)) (node (lf 46734412128323) (lf 927840486801653812) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076773038304280612) (lf 124803965501452) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391773) (lf 990893083023835156) (lf 3391773) (lf 3391773))) (node (node (lf 15503532199) (lf 1144040757645852679) (lf 15503532199) (lf 15503532199)) (node (lf 14698504331) (lf 8412697184591615311930) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 140752723329050) (lf 1958091) (lf 1958091)) (node (lf 3375437) (lf 1153035864151556122) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p39603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132a8e6d17f0d364732953c3330fb613ea952c379075d4a8e10981d0a5331b5c28285030bfe4a62950c61f0dc51c4e36a86470e251f6e3ed87ed1075489e2a19175a2ea20c2415c8951055219e2f98655244e219a405c63708ce17cc4058442a3971b440b691caa53f1fb43ed485f90f6217a457c8af0fa21c2636687090cd20cba94ed1b911414a6e32b82a1052d4a6633f8716a52f126c28f84f2a52b03c4249929380e20aba948c6d90df219ec19d52218c2a4882947c8a5108520264588808a42f15a490b528d8d6618e4383528b8c061a1c2835289874a16728e7c849239d4a1e2ea9285845a0c9a941c3ef08514a061ed80728eef22743bb48698e8e0152405c869114a202a3e6c83f0f9949fe24d84caa4fb1b6438a527b8b56176293cc13500e51cfe39f87a8a427484c38352778c6a1c1a435c86b0be5492628686fb0cf21402165c6d90d160b2c16692490a1149d6250802486871b64281868b06851cde39b88a2a4e7119c32c52138d9e22bc459873f0e6e228441992130bc21b8a938c24524a549be922860aa4db1b6412286470e2e1a041a1526b87de49a6063845ca4cf0c5c1b5523b916220c28e7c6cf09ee13d42f3923a8e1b1b3438648498d9622bc459873f0e6e228441991ce8e771cec42451898db24622932c4d3099513a636c82c506791396272806f09d1498e36c9170a4c30fec1fb80248dbb1b3436e921b24bf1b3435986390e11168e2b485a2a4bb1874373c69b0dcd496e112821f0b1d496639f88670be5495e403884b0f61495639d8838a4a70b140b292518db20d0a927c52f0d9a493436e88a10e7e20c445791b4a49b14bc1f5863d0d9a197c3308707091e13ca925c8a5106549261fe8024a48f08fc8ce524587ea0fc401252438e0e123e2478832a4831a341bdc08f06f60434012523f8546195a91ed219116948ee3338706a47315cc2ba8024a46f1b641628342a46b1ad42988706900b21ec40252338a2218a437e52318c2a119c1f3809b081d48be231845ca45b195c915c8a3114a21d2394c7290eaa02e2914d17b10e5489e4588872a44b18d4911c6cd0e1148861518658a43f15bc35286230b1d487606382450535486e90088aea433225442e5185a30a17ca90bc3a50b4548562318658a4271b3c27986610dc1484624b84c8a41b17f42fa920c8e0f1b34383520f88c61952906c6a50b1d482e279840f240f481c4185209915e481e45887fea40b058419352039062480645888a0a3ff03f4094474790e21d1a8fec2c90d1a042418751fb86e20ec217fc033043e06f40f642f585ea19ec17f51f981da06ba055c02f04de02aa8fbc76323eb227c3c551f3820604043464049809a012403c809ca3e30afc19d51ef8112091c30551ed857a0c3a8b9c6bd22e547ae0de81eaa3d301141bb83ef075d479e2b78573073147961e783d10851478e36c823f0c1547861f7860aa3b708ec8ed4277805e09dc21180aea3bf010c1118072824b03fc0ac8124a3bb08ec31683f30c15476e3218298a3b301141ea8072a0b7416c3299048a3af09bc15751d5a3a602b4316827ca3a700bc0554797913e1e5a3fcc89d0ff1474624280728dcb1cfc45086e4a39f13d427b8661239b178437251cb866a19bc27c4739839e1ce28e4c6d30c461a9437c51c787be01ca8e2c885112a1f528d3c0fd0255200e36b91a68e730e2434f809b0ace160442887390f5a200c39785f108213e5608d8f94a387019c27351c1892e134c26451bf8c9211828ddc17902fa00928dcc8b10fa146ce0cb8314a33746b429f517591622102247c73711651226244806b091d43968ba850888ef11dc68a89f91842356c1ab90e5233546962328542a1cb466429390e50de244828cdc5351ab61c848ccc527225127e636b817f237511de55d91bf08ed27d636c91b888ef356c55d91c10e7e21043f0877d233211dc61047b78476031c14d472f8c42466a23bc52313ea27e40d383570a8615040c5818d06d20d9c1e4814701ae086402a87450e5e1edc40a82a901ae148c36691b3013613dc1f58476a333356c55d91c10e7e22848cc91a51ab146666ad8abb23821cfc3be81a7058a462c1a3818b23322ee28cbc5670d42186c8cb51c18a4620c43668ced093213d48dfc16502da30848dec6d923770b148dcc245068546de269853ea36708d441c873b0fb220cc39b88b306ae46ca2c6c56f0b1946d6366863d07d61c1c33384f2a3671b3419786690a4e1c2a8d8c6d30c520fcc37f86790a0d1fae45d83690e7b1cf43f551af858a1a328d6d17b108146ae37185e3065d46a61c98024a34f0fe428051a58d9a1b8434d8ceca3471a7430f86dea33b1b64162833a8fa71b348ce873f1142464c3e9873711661c2c386865f0bbe1b7a8c9c3310cc6464a8d0c8b3233f22943e9519d8d9a1f4445783310cd21c2a8cdc09b04bd466608d8ceca3130b148c45197839e16028cac4650a7d464e19985e30dbd46461ed85daa31f1b3441888330e7e1cdc45088b30dba177c383518d8eaa2274409518b8db24626122833aa30f17cc4599185914a21a28c1c4d90d62460634b831b0d8d45fe367849909e545f63f0917b916222ba8bcc73b117145de04d818ca2eb12842518024a2e715c432182070b6545c635d8716a2df14941f383a508851756033806d055d174e2e980710ba9) (ReplayFast.packedGroup 6 0x142c28052bd844e07c2955c22f0bad4a9e1f584f2a54712c4950c81f10694a5e34a84dd0d854a261c4857ca4931364361520b845e176a900c6450e21475e41584c888b317fc22c51d586e20eca8e6c7270e69472e26a86c2a2ff0fa48bf51b5807a4bea8d5c027259d464e36892a690170f9c405516f8d9e482a872c6cb235522c62b792f0914b0054965489f87d2472a41cc6d11071227636591cc912b1b5c8724893805e4752446c6cb2325222e35b928891131b5c92448878a5e46d2440c63b22dd20462b4881090f715a49694879845a4af2438c6cd240121be36892aa90db1b3c94b486b80564a8a42cc6cb2541213e07491d68b4315a42d043338da20cca2bec5670af90476014811c8b3b15a42ce41d38056074a0eac02b03a9074601581d0871b00b41c6438b805a0e2a050c02701410276013809c813f009c04f40a3804e028a098c039026104860148120816f00dc05b40b9806e02e205dc037017507de01d81f683eb00ec0fa438f805a0e3a0ebc02b03ad07e601d81f8823f00a408f43a7807a0e9a385c6cd0e15167e2b4859e8f5722943d5477f914a1dfa400c8a510012076452881c90972294427479191621e423a4c8b10e91209e4588858902f22c4413473190e21cc23f9c8710fe51e9643887a48f3721c43cd475190e21d423adc8710eb51fb643888168e5b223439647a3911a1e8a3b7c88d0edd1d9644687648f8f1fb43e347b38fda1eca3c3c7ed0f0d0dbe425836e9047212c41148079096201a3c2c84b0f09219643d886a90c721ec43c41bb912a06ea428c89511251f0644a87c0903f225440f47f7912a21423efc7df0fed20fe3ef8864905f1f7c41748198fbe20623fec7df0ff91fc641f88628f7320fc3dc47a7907e1e9a3cec83f0f390aee44f82ba8e57227c39547ef913e1fc23bcc89f0ef11c9e44e87268f3f22743cf4671911619c23ddc8890ce11e4e44386708f23220433845f390de17ca3a5c86d0be50dbe3f7836e85771eec15d41bb8f2606ea3a4c791037501563a580548e871d2402a47418e86015239ac74100a9002e39a800a8e631cc400547338e66002a396c72d00151cae395800aa5fb0e2430c869f0822024c14181c70b0120ce45988a5106613ea197c6d1065d0cc63688330866b1b4419a46e38d961b8a387c6cd0e1d13de36784f689f71b3c27d44f38d9e13ca27ac6cf09e913e636784f88aff159c2bf45818ace160239cc6210e714a9602292a4a4fb191c93e40ab81d202aa92dc56f24b547fe01891fea3f701148fd521d8c924872919c6d3246548d631e9234a3e31b648f851eb843e47aa092c031024909de0758276876701141d943b7808a0eda1d8c04507610ebe02283ae876b01141da47158daa1c52388c6d50e211c5e36a8716a2e31b548b841eb806607aa282c6d70a09140e36b85028a131b5c28445018dae1402283c6d70a0d46c628791b08df71b4c37d40b1805e02c2056c02f015907162ba81c4825700c409541278062049a2d9c5710b65469e01891a6815f00bc05740b3805e02ca094c031025104b6018812c8b1f15bc2c745938ade164a2d8c5710b6116be2b885ae8b5b15c42d641e9806607a20f8c03303e107b601981ec83df00cc0f74399806a0e621cbc035072d0e7601a839c873700d41cd439f806a0e7a19dc6d906750cf636c833c867f1b6419f43418db20d028d1c6cb234516462b785908b2b15bc2ca46ff8da61bfa37ec6d30df91be636986f88def1b4c37b528b8dae4a2a8f3c03523cd1c9e393800aa5f703741de92b2a5f30ecc2b983790d194bde3028603012248e28bcd033218a0d8484f48118c72167a222c6cd0c7a1114387917910210a1e143830ca5eb00fc0218298a5e7186c0e7825aa5e315d430281ed04fd4bbe1f3846508894bb67f681851df94b2e00e83fb25954bae7848f93031240da974c15f035d4b9e0c181891dd54a3e7d681891e393fee1c48f9b1ff6061c78746e58d961b92457d17b1099228e94788a28fa31b2c457473f8e7e1f42972c6990c2e1b7e36586dea5c71f0c3d7c87b0f5d4b861f5917e8dc31b2c370426384c6182a96fcf631dea061c7f05201893614b427a48af8dbe4804457480f90f6203a7eec52d0e0d3bbe7748eef030e3f72774c18303123ba2372c6e50fa14b7639e8364a5b70acc16c52d985b2214e429887b0f854b5e42888950f5947168e286709c7b082c71e52cf80aa4b3c051485d848a0a7a418c8311162210429f480d90ba2254406506f8af641ba96ac87b10a51ca601b8728a5a718e42ce4745911a1d1402a52b388f24acc02a52b580aa4ad40e852d190a22254453476b913a1daa95ec15d2579220e45288830ce14b0e0d492c30edd1d8e44f8762a59f4afc3a152cd8a3e14b42958ca8992f14c464b51f58a4a328a3a6d1f50e994b2e1d98460a59301040218314a58f1a84442c895110a19c23dfc8a50f7d4b163c48755913a1d52961c88d0f194b06296853119414afe44f874ca57b03b403952bb8082010c18849c7938e271403952b9903612ca95bc05503a64ad63cb8742905b153c0d7474789c601543a3882ca5671d144468814a56300fc14f4799911a1e624f9c9f113e601ca957c0e500e545f68be8364a55b058403948398d6a14b424d84f51072212c3ec88b9066617a438752ab846a0cca954c13f029a)) (q (ReplayFast.packedGroup 6 0x535e9148654a9ab11dc698547fa8fe0e5aa69d1f329914ffe1d983af23d24ffaa68c109020e1a32a67c3ef0c921f7aa66c643052d532ea5f8734886712b407a8120885710cc2fc842a8ed30eec1b6811f0ed20e2aa64c157024d531e14987dea98b166c0fb54c38c4e163aa60c0db0f1a06a28f0c39b072e18948f054bf8ed604c2a5ec02701ae1cd2a5dc5a7076552e62fd8609085d52de0ae80e1250152d60c4811ea96703dc0c1811ea9631aa42ca47758ffa1dd222fc4ad06da0e2a22cc45908bd1ee63a187b9055152be29e9164a95b00ec01581b30b7a07dc3cf87950e6a170c0e954ab81e2124aa54c4210925529e098800703e952960ae81aea947057ca4d94a180d606baa4fc5f50bfe10baa4ec4d909a62c823efc62d27751da63ef8768a937057c27654998fc20d9a95bc65322d916f601585bd0b6e4adaa4bc79f03e95256038806909211ca603f8728a92703f4093549181ce4ba2a47c611245952361e08744a91718449cf54898d761c6438954878d7a190c10385aea90b0dac32b88630fcd520e31586a70dfd108e20b84230c150c4e10a802b007204fc434430b86261a04185548190be1e4aa3fc4e708fa0ebaa3ec10b0d1951ee15e868c838307040f654798a8e139aa3bc22b003e47cc17994758b0e07b2a39c5890bb951c607f8126a8df16241cd546d810a02b2a35c1d528d307dca33c79f0f2951963b0879f03ed518e03b80b9013e1d5e95f8756a8c30b240125433a8661d62a2fc585073506660978165016a0662384d17b23721c223f1c7e30fc2467c8bd8708a8bb1a2433e8310a8b71b44a2c88650fae22dc38454598cca19b4a2bd22328ab4684197545381d602b2a28c3f90a11513e11381eca45b48b436f544d845207aa940c0352501512e1e4853d01b64acaa24c81d1121511e42886c4a88b14b49b954439a5a134c6734b918d3e1a843498b90a88343fc87b853b205550fe2ef9222a87b1b3c3668d24a8771e4444754398cd20cbaa1bc15905ca0c9aa1ac07f017150ce3b78130a86308340fc542f8d7a16caa16c3c91d6950ae0d981f69c733a9471c859b1d7d1e763ce8742a85334fc2dc8d2ea84f01a40338326a84b126c24b8cd4a847508c5e186a319f9508e34a869717295086359925f247a21ea8eac3cf23a9507e11e860aa83b214445a541b83660742a0cc26d03d5505e1cd8428a82b46b42a154138742133aa08c15b0259503e67c8c7f1782353c39c8b4ea81b486c371540ba4361b82a04c4d30236501e24b84b2a80b039c0595403840a16caa00c7630ed94ffe320860aa7fb071c39753fb81be02ca9fcc7c105b54fde3538347057e1be42fd8340a7eb046c16d53f38d221b829f8c69b26414ec630c93b0a7df1d443b353ed85660cc29f5c3e908214fa608d84b6a7cf48ec3be53e58d5a1c2a9f1c8450a814f8626c84d319e94f7e31583490df14f761038314a7b7187437153d98cce179c27953d797ca11945e953d5838e0b7a9e9c62b0df14f460e3837d0b294f3e0338126a79b05941198340a797046c56353c9839e1a842bf53c78d361b829e2c6a70df14f0e3578884a78308ec14053bf84760a6a9dec6a90d194eee11d860aa773073c16c53b78c2e187c59f53b5893213d29d9c6470e2d4ec61c48580a75f079c17e53ada4c2182a992c6a926494eae40e88b2a75318949d3c6a90b194e962f584f2a747020c01253a182da20e29cfc69d0dbd4e7626a84caa7371354258539983ce163a9cbc2bf06792126424870aa72b1a7437053938d221a6c67a53918f2222829c7c7450eb1499624b9264a71b1824140538b8b6a163a9c4c06b07314e1e033849284eb09d43055347892e4d1a9c2c1e70c4e16529c1c5e10dbd4e061a386fea6ff0acc19a537d8c92182a9bdc49709614de635a84d30e1646b42a0433b847e0cea9bbc69b09a61b84451854085a7207c428888509660b4c3635375a4aa22e438553738d5a1a449b453718e6e1b7a9b7c6990dbd4db611f91f0810f021c8e9489d89322272965c3f325954dae34d86b509a64d8e9b18540a6d3463c27985e10bce4d9e36f921b0e0d4d7e3518884913b1a6c44e918f09e622cc9af536589b215029b1c84310821cdc8bd86df0bbe1c1a9b0d17b09e64d7e2f38706a6bb16d41d085aca6b7486c36f5359904622aa9abc371075d4a7636f929d06614d5630c84d30d3e125c1c484b108124d4e4028820a6a31a4c24d84d525454d3e2889318a69b12b47d9534ba49613ca9a4c38b0fbe01529a3c4d509914d1631186a50ded4d0e44586c32683209c447533f8c4a0e542c6533d862e0bda98dc62326354a8e1c492a2a6771cdc44853398906158a99bc2310bad4cd634985b90d894cce11885daa663214441a532f8e861e9c0fa532d899220ac41a532b82b204a2994c5b92513186494452a3a54645fa993c47d0a221582992c1e705ed4c8e459924b22fd4c8630f86de913b492c39b889ca63f0e2426984970d3e12c298ec72b0ead4c6e352858ca63318a437b53178bf21bda98ac3e910d94c4e3238714a62345d42a0530f8afa4c36258930b90462152984c61d0dbd4c1e314850f0ded4c1690186e09103119444052cf8d224b3a981c4d522c94b3e30e92cf2603480c36f52ff87f2143428052fb8c521be2978c4d922c94b4e26e853ea59f126c1f484f2a597) (q (ReplayFast.packedGroup 6 0x21a2ae0c34b1a560524ae086f12b6e570c6fc95c581fe04aaae1c1852aee3622adbd5b72b2557061a588b10a6a19dc126934f025a04ac033801901fe02b46ff8d8f28bb06140698079013a1d363a681a8a3ff15d417f81ed00da47fca2e55abab56386aadfc6f11cd156f61eb88c2ab571bc4709556f8ade15c411885d900de0c9a79ec56f0aea55ba695d5a52b5522c6ad288b11e7a34c4ad54d299a5634a2698c56f1a6234ae2dc85bb1a5534c62b785711a5334a42e08d30ab7746e43de55b9803202b2adbc31b2b1156d601e80391bb156ae76495958de23b5a97cc1831bfd22c679e834b0ade15c431595ab25f2565445892e9035e01bc03685d92b6a1bc4ad855b59d9256ce75d86c11cd156c676b8ec30d8239c2ad5cf3d2b62386c2b8856f0ba656ac76b55b19e7a1bc470995a51d9256aead581a72b5f15bc2b895ad957616e455955ab8ade15c42dd85c12b53069c55855a7817e1172ad2c56f0ae2174aad1ceb10a7a3aeaad0c3350be213e2acfc56f0aea08ac0f6530f8c320e2498755979d4212b476155758a3e126c27a48c38ade15cc1cd47f18fe21d0a460c8c1118601ca79ed5750de23cf4acb559d9d863ae429e8e1aab37106c1eb8398ab2f15bc2b885d32b263b5a79ec62b06963cf4aba86f1034e565c70d5599844a0c3295dc67d0d124aea93dc03124f5565e97c95951162563e0d781512af319f4344830eaaeb18ac79e834b0ade15c42ba85730ba6563c97c9595116206bc037806d02ae07b41cd957917762ed4aba8bbeaaf315c42b785d32b2e564c7168dc90ade046c16b957919cd565e7178dcd05ae39b2acac05f00c206baac7d58f2b26069c70955938ade15c4ac8cab5158616dc55e558f8ae215bc2e98ec8ab1b0564096558b8ade15c45498a910b6e2a3aac4c56f0ae2291c52285b71485561e1eb80eb083e124aac2c8b3233e0cc2ac1ce131b1206240c28dc9024a37e2ac0cd8903123722abfce6d06c2394aabbc26f2aed55f62b785732af70f641cd55799c4615ec72d55779c2639a41b08e4eaaeb16dc76452f9a5f2057402f81ae981715bc2b88c0d181616dc60754a981d652a2ab9c16100e608b4114827eaae305f40bc9238aadf08a40f6556d916a497a64bc701259a325aab5ce1b1ce20d8472a53999d523af42628de0a5f322c4a52527b81fe021491c48b180d203b407388b09ea301a40d74f4990764a7c1984f3d9a6e15bc69685711a6619f42fe85b70ba63cf438886f11d913cf62b8856f0ba634cc69685b70e463b5a79ac3571e5f34fc796c64722e13cae35286fe9e4f18d4356922293db1aa49cc49b78a4e2ff2493c3d524f50bce01c82f31e55162e2fa85fb05350c1e313858c85e700ec797803d1e820c1c1808f350b161aa479d8f49124e0f541e78f5105e63cf2493c6a900763cbc01e8f4112663cf493d8f5105e71b044f689b71e5a12b41798f268b1700f47a0858b1e763d222c5d1a71e4e00ec79783011e6a0c1c01e8f41124e12b479e83cf0b15249e01d8f2f124e0b5c79682ff0b0e3d4436089b68b17469c7938307007a3d041b889330b0a162c7a8527b844a49ea4f6c6c10af627b2499c3710735162e183803b1e5e0c0479a86c1136e24cc25682d71e7a3cb42c5839a9e7705546d9c3d309d536c61fc845c860f00ec797803d1e8201046d98db106120c1c1808f3b23fa1a3479a8379094a0d6c799956b25f20edc1e883f9051a1172ab5c03b040e3cbaab4c78b0ec604720dec1bd03d1559e07491d2aacb0b14ab1c6bd061d55860ab8128aabf1654115858c872718941c98594aabb18b414154e98d2653a2a6dd4db0a810b2e020803f034109260bf82cb0491556e1f9850b0a0909260bf824924a10b2e34582ca84931824124824b11295566118955782ba0c9aa6ed4dd111d07c611481f0aaab1d6c3bd5553868e4f12aa8c4fb24aa22e491a488b8ad2222aaa7d24b254d553636f9203254d4b4e41892a6a2eb45d4969554b8de2412aaa4d321245648faaa3c6df2a8b4cec36154ad842e52b29a1c6370ad216ec9a155438c8a45c2aa0c827114154fe45488630ca90b2e28483ff05954d6e9ad92229fbb1ad47ee553da6b648d2a9dc205062154e62e086c2a69b44ec9a69164a35f1b648d75537a53e22ec9115535a6e2216aa99c17f28a153ae30d831b039e53aaa98d4e70afd54be2db8633247d54b6a7386c2aa571b0c9a0859caa531efc4485527a44617a419755258f82214444282db09521b1aa91c6c52a43214443b551f8546096aa8ec31b25b5546e08684a4aa33118c268855ca47f185491f55178bda0cb444155158d8212c23c9c8650f25544ea0e9222aa230c6c159888311221b1299cc1ad2671543e96a8836aa1b5424208550b8afa1024a84c80710a9541e1ed839eaa0b0e9488a55038c6a0d5ca2d5501874a48d429888b7101e110aa7fd25511561b8aa7ec6d50d7651eaa7dc80710f953e611a832ea9ef16d41508656a9eb18fc8b854d78c6a1ab42e094d724454a0e23e9282a9e70df4218533d916e22d496a88510afe1b140e3933ca9c7538c45b54f183ce189c13e54ef909621d2a23d447116953b62e094eb8afe539c36254e98b8215f2a73c84b112153962db857ca9c7218c32b54e18c221b8aa6fc12f23d953768bd8706a9b746b438354d9a4521c1a9ccc6272731) (ReplayFast.packedGroup 6 0x18ac33b82230332181434485752bb6058c03380e92b81058e3158223033219dc37f879d0aca068c302958900e6578c042946d24f648e4288810509ca058aaf1c1390c56088c0cc85730ade19dc3ce839b2b4a159430295890d1215d414181ed059e0be407f815b2472022c72c8e7f1ce635f473c8da1079a087401680d30d8200dcaea5589806600bc141479dab4a15940cc862b0cee088c37f86050d1215bc2ba805d00ca01ac03780710772578caed879d2b12570614181ed28e20be2ac4c26d24f61a2433b82f71bab39fc72c95d72b111e76aed824d1cfe396410e81492bda09b4042946d24f6389491c842508425704aeb81051ce639dc6ea857b01b600e43ce55eda8e2560aaedc6050d1215bc2ba8677050209f493d95daabc715940cc82231cb2578c11185652bd646d403781990cee1a246f781851afa09b417b812cabd7088cad29592abd3034caf3c0790139579672c95e386c2390aa27c56f0aea513aaf0c15b09dd577e09382f8a94301bca5055dda9260be2aedc2f903d9524e187814f829e524a2b2c62b0cee088c37c85650dfd57660768157035d1596704867d0bfa15442b255c7ab8e2eeaaebcdbf05ae3892aeac8692ba71f2c19055d1826e48e20ccd5a50331573e21080acab9b15bc2b995c89c3f085c1088e1e8f3b1e740eb55b7805a00ac713557387960f1c74b52b583664ad28dacdbf030637ba1f1c15928e10666315867704461be430286ff07c60662726c0d301b636121f1c15d0aa206bc07680e705010666315867704461bfc33e86050d1215bc2b98e4d07c609f4141822d2b6e0564ae495730a22143c09380ff01fa0c541458e09033246d473f55738c56088c30283e30506393413e822d2b6e05640749572ab97006409355c9884a0e72adbc6890cee0bf4193816102a639d673a8dd5098a39e21f1ce4d0c5619dc11186f90dfe17f43018f3d05d20f8c2a695b7084203ac24480ad01061182ae0c029005a37021f1cf3d05d2088c1f1826d2b6f3824ac195939bc239faac1cd7d031236fa1f1c62b0cee088c37c85fd07c645c439143e38c56181411182811c9a19dc37c86ff0ade15cc2888549073a560c1f18f3d045200cc192807301be17f49df5583802a015c056558185d23cf2726cebd1c9955ceadc8126aadf1c8c33e85fd0e2d46d60d38de098173ad429e8ebe8333302c6fe8de3033236ba605c6890c0a0d042b78de1181639cc6f78e250af605b46804ebd8ae215cc745c3d1076539362b88573076e17f430192689b7739dc29e8e789b73194c3dc4dad9a56384470b85371c1d34ae6958eaf0a723aca695c53d0a763af2458cdc70a7a37122b2c7170e45088e2fe86030c0a15bc2b885730c560d2c45885350aca36b472681611a561bc42a9956f1d1a509c193805b00c6082411682232ae656346dc83b108ba0e6c0418429015936e676386030bfa115c6dc8ea71b763b22719c8690f1e06a26ddcde11c9e38cc70786531b7538ce2638e8a9b7710e401485712b02380c7198143236936e62b88dcd1b8a36ec6dc86531b86560621c859b196934ae2b28e4d02c20d2c79e88b10bfa180c302856f0ae215cc33b862b0dee4d3c2a39411073a55bc7469427064e016c0319573015a020c22e83b11a5555de0c18dfaa9af382c0c18df0a5f3383c0c18df49a57373c2fe860308ae15bc7188ea11dae3ab476a8eb90af610e46954e4d9c9a36b470d834b0aca509cab788b11c9a563433b934f1b9e4be4a0bcde11dad4be60c492f928da363a726c565069615c42b98e4d07663a360378e8ca3cf194c7274e8b9d160494ac0802f010a377c020810524713a2e6fc8ddf0306469c6e44e4d86961594ab78dad0de23aec7268e8b1c1a12fc70b4e8b8aca0d2c3788dad2b0609bc727835f1d1539366f08ed1097e3aaa71cc60f29ad37862b785712aed36b62b288b106920d2c2fe86030ae215cc33b862b02ba50f4ac98de10de21c64ab7832700e208b411183b308ae36b47578ebd1d7e393471c8ea50ca610e465a4dad82ba0c9c2b980710c0615bca0b85fd0c0615cc2b8815d064e01c41d9845723ce563475895b71b5a56fe25f8ea69bc318ac33b88b12b260d2c2b2815d287a0d249a7958d1d8656fc6f08eb3097e3a8aadfc5710ae60ecc746c071064d37862b78573073a17f433e87110c06115cadb8dad097e3ab26d6cea9098a37840ca8e8d1b5a10ec5ed8357192956deadb84bf1d3a12b46e555b79b8612b474a4d2b96fa322c08d8a7e8acb22c433b862b1a561594ac9c5570a961bdaa1ec5590a9e1bda2b2d5931a5622c41a4834b0cee18aca1e86f70a1a3b0c2fe867d0e22068cad285651dad50f6ac98d2b11620d241a586030d0e1bc438c8501287a3aeaab6c191061d50f62b8856f0ba6068c2b28ec8a38b055c09645658aca15c4adb86c12b5e47145c8943d18462eec6af8d17056605b408d83570662062c3c287d8a87b50f42db8d1d177e30a46b2849905660d5c35988852ad94716a1e85650ade15c460d8d45176a343c6a982b302da1a8c24c83570d66471419855af8ade15c467a95ab99ce16dc6774c459896311c2dc8c449a5734acac9d5bf1ce155deac995af156316ec2e08ab09a5756acae08d2b0696572437895b72aee5602ae4cdcf2ad656dc13781891b1d571e2db8bbeab835704ad555c38196)))) (q (q (ReplayFast.packedGroup 6 0x4254798858388a20eba219c29121263dc400f909728ee10cc0f494bf0b060f5400c80211c86391c9e0826727fe02b2a5fc13b007200a4024858781e60324a654433a8ee161c2bb8f710522424c0289091095a04ec01c80290092006400782cf0586079c21982f90ece1fcc434838f019210048ec80af02ba3bdc0699014a8ef01448488f71027603cc00f81ed059e52faa3ac0d721290c261dd805121210a46263909a80a3008410f404986123efc0249085043a4274028812387aa424c1f0966680a710e484d40518092421410e909d042a4174107907706123efc0298051009a0824079801f0042390c723947501fe51dc7f385a90bb20ecc2bb85830b12424c848836d02621db43b887ef0eb60e34af884011e620a44b178ef70502101c0f4909502460394b1154758092421410e909d0412176c0249085043a4274107907706123efc2d5909328ea599e2629096a8eb0124842821520ba087484e820f20ee007c10496670b5251d47b883091f7e01347218e4709d613940af8535202a59b4346810d2cd559b61848fbf009a042cb35cfe703064b0ab34c15f08a5599e0249085043a427410482c305f21aa42ee56658b121762b31d18d08f155a6ab481a880930084024905d0416085c83b909d2cc60b262d582c8ac4b0584b1256638092417410b909d2c8e424c84b83092cc313147df565f830e58dab2ec3db073501261848fbf0042012435e830320ee084484e9647212e596e16484c52125596610f909085930f541d940499c8e390c164804904120b8490290970612595e7df96538986426a024c3091f7e014410480f3003e19e4081810d1ee23f9c098876d0ec6012484b96532caa0b3c08e84e5030658a480a565583d20c1c0f6565382c2593e1ec84ea809301441848fbf01e604c43b68763003201241678433023a42440c190152ca24262024c05106123efc07981310ed61e243b692bf009a082400c801f03d207b412686270b1a42640249015030606a429c909a80935944024964eaca3061cb27cef701ce57fe21280ac859357fc164564782c25902affce431c8e51dc7b88021059e0c9410f90912bfe425cb20c3e109d557fe1848fbf00a203cca5fc433280352fc3b042c99c86391ca3b8f7105920c247df820901e6007c0f685870b121a34848810d1fce57fc0b0815d212e40542568183280157fe1048326861308247218e4706124214180830520ee0844105909d2c824172184d6471c86391c1078215043a41dc82e909d061257fab25c0e7015959260c19014abff57fca68564781fa591c08382f90d52592c84e82cf1ee20824b2485dcac8f592c84e96470412390c72383010d7a41dcb20820b20b9593607391d2ac8f591c84e964b8422087483b83012109591e16780fd1ee2014c028820901e600647218e472c96534435496470bb1592e07e81070ce60c1417c564980a6014407980192c8f01ac1ea83df07c20f6c8499095212e424425681210ece1fcc22f96458802101cb21c0ad1ded5906084801f29a20b84a3a563f895a58f61cb9090ac770af49de563986e20f3c1cb563780f2027aad7c23100e5500609d94012b5d58d60658407087e518ab19c077019602e2b18c0f52c620484167942722f158c63b0876b2b5d58be04180df015958b62a9909eac5706b403956298aae427ab13c3c308e958961188326abf303fcafc548d807a5232b11c00f002e01cab10c00d002a01ca175d1f3024d0b8617582e10d19587e1de843908e958761ee80ef0915586e2128396a69300f41b69348ac330dc48ea83af2c2f19042d7532b85ca4caaa59c143296504961728124a8df10fc05c421f87b651ba0dec21f0379585621d80b8833300a40cc56138052051c1e48198ac230db42cd83a6ac1f037c8e94453805e039c039444d889a114c305560d8c8a1c5ab05c6b1092e1a54363888f2c13205c26656078d221b7ab02c357046a1c22a41c34b2905580e1ba839c85130a24147860aac0303dc16b811c84c30954050425984b2178c130547387b651caaffc58705fd57f63d381f6a58704f407c92c3026157ee2a886f10e3d57e60ad8126a38701ac8e155f7841606cc0ea55f5846208a42c75401a802047a8fbc1a923ee047a8e3c0f1238d57ce01683c510d157c603f80b685db0bb4ac64ee99dd23b72af7c27d050603a405655ed898a378a425c84b10b5575e0459238a5a712649694e59abae3962af5c0cd1b4d578e3298e0eab1712b4ac555df829e3742aedc5bb19c5570609d95af81ea04c2ab9c67d0d12065418a4e3d8ae238f4ad7838918f6510e2db8c749c7b17042dc8c73071233b270fc56f0ae22ec45da85bb17651e76ab98e9f07863ad22b2ce1f1c7a38ba111c14b0286371a0ccc8690ece047a0b1c22303321594af295c10d1218141118163068215cc2b7862b0cee1bfc3ce839b2b4a15940cc826d05ee57ac8da8e59282239fc6f78e251ce639e42bd86c1183605b4687850d288557060b18565044657ac73acdef030a35f20b1c2230c0a18ac0b18e750506089c1404e758c561814111816300da01a402d86770dfe1e74ac4808528da48e4288810509de15c42b983b31ce9058e315867704461bfc3ce819902c60104022805700b25704a36851109de39d2ae0c059002e18ac33b82230c0a1a242b785750506577c0f641638ade) (q (ReplayFast.packedGroup 6 0x3f9c0c1811c83ef00f40248009213a0f0403e8f710052036cb3541238092002484e807d1ee200a4029901501b652343c6806b09ce048c1488fbe82bf060c0d441238a6a014c80a807d1ee2087c0d44053a136048c8498053098e3efa091c0531f7e00e4004909d024642541e5815f00fa012400b800f07a6114c0398ef701920384a5e8f310eaa01dca37909a80a7057c00b800f00a6424c1e98073035a139a029c009213a048c84a807d1ee204147f380290092014c0ca8f3101a252343ac943480fb3dc40a18147202a01f484b412387ba161a03ed09900a3152c27240099ee2005c03e80090286051c80a8433212d0026091805120ba3dc4004909707c213ac0aa81611f7e421416b80f30217500408e400980fa048c7b8804901e60084085811f0ec21d9c3cf87f304a610043b49091078a117c1c7838b212615dc00483d5124e176483b859703ed094e7b88123059201f4010810b2b72012407980c901d6584c84a410b895a424484c83db2c3501f67b8812305923bdc03e810b04ae425c0a3844b01e6047c3b3804907760c24b11909701a6035c0659015212a094c798444b809203cc1dc83df28ea06621ddc0f3028e047c3b382c900920324184d5f3212216142ee425781e600841f0945f2122095c7df813b023e1d843b5813b28ed095e1f082c9009203cc00b800f02aa01cc064825703320eec79d909284af0514225410b9ee2113c77b8017001e042c06480d301ae032c80a90951e620f7c2c38073212e094e0a89661212600842c1410b9ee2048c77b807d0216100416480f3009206641dc811f0ec21dac010963d077200847218e470776424ca5d94d128ee3efa099c401077215dc1c283992121042e16480f3009206641dc811f0ece1d4400b800f0042390c723809f00f201dc7f38f31020a04340858fbf0d1a04cc84b94bb21260ef484a858701ca40540398161210a0d74847413381e601240cc83b90042584c2629095212611442d383b080fb0b24091805120ba3dc4014804901e6005c0108e451c82390c7238133212e051c25684af0952424484c83db07360e5c2c284010836425406b83c910d21d043a291ab0ece4afc40a825704a6047404f82d705aa01e403b807d210a3f9c798810d021652dc34690150d5614f43c9847b0c6e11d2099c12300a241747b883e102663efc0aa84ea826704ec0798133023a0b3c16b9625210904cea5f87608247014482e8f710266045c08d830922f23bdc0c38fe721320414086810b1f7e048c9a490970a96526a9a4c123007200a402480211c86391c256963f2122106c1cd90950aee161406b83c90d1a1d043cb95f720ee16a4b2d51798032005c07380ad0866425c25690910ed3109484c443387c259a2184c021202a060c0c48fe71dee42640828fbf02460a1484b964709ca15248bc4285895a58fc21290908267014482e8f71003204cc10f8fbf050a40540c181891fce3bdc84c8309212e10cc3b483c9078a4254848841b28a51da609d85ab8072138601480492cd510ce06480db28da108484a4309827603cc184947702c21db4842876305ae0482184c13b2c4613bc2a49630850b3dc4099821f1f7e014482e9099050a588c18485ab212d0c260779095019204ec01c8029009203cc1e488690ece048416782d72aae4212142cf7100a204cc10f8fbf06123bdc84c813b00724174014804901e6057c0ae9097210a0bd416b81210ece1e6c14281d7283615dc83b84c5124e424a142c049012a026c43495f30792424484a841b0a9e2db42708b7284f709ec2fd82848613006407391d30476224a10fc017020a3f9c0c18187202a3bdc0a88452826701ac1dc83d507be0f841ed9093212a425c848814702463efc08281332c923f9a099c029009200640828fe7030e3bdc0ca80ad1e6210043b440519ee200a40248019002e10cc7df81051fce0c24099901502a2113c10f8051030e3bdc84c845301ce065405684212ca20f547988401212a4244849876981a24d2210fc1510042087c84884ad212e42641f085ab8a9613ba028cf7108663efc22782c9026640540a88309009203cc00c8017001e01440cc9091019201cc8ec83df212642543b480d70802590a227c147028a425c225d64721090b26010803d0076424c164907682670084b2c84331f7e005c007844b089e42541ef813300e5113e2198fbf020a3f9c7b8844f212e0554b20444f81b6060c0a180f3089d112e7b884331f7e04147f3818302860c24079806b00ce0324225909509d6425c227c4ad0a7a47da225c0c900ce01ac0828fe70306050c02480f301ca3cc401b8199095a425ca3c9098861310cc7df802107720c24849805121220f141e19097212a0554b1183af0906139a219cf710092008409d829121260f54028909108660f0c84a94770ee61e9c2258f3108a20ec42cb85ab03f241da225c13b078a425c0798021078642541ea8587202a51dc3b8875b0eda52ec0278019003e390c72393c11dee09dca5a84350896113ca1a860b1fce099c086810b03d24ef40f554b587aa00841d753c180ee062402792bf0ec6027c1c194b48b0f057c077962288670a448498f71027600e401480490866161c9e0566b8e6a52fe3b59476a78304ec01c80290092003c01091d928ee1dc49e08868a8ef03cc09853c182be40541ea80db019a) (ReplayFast.packedGroup 6 0x204243dc6b310f5213e116884ea8a7020cb07543382ae51c2179c03705e524ce1e78932a70b1aa49c25357879e4d5a8fdc3cf23f547ae01991eaa8031924063829ea30f15a48c3925ea78b079c9c284252ab94ef61a4919c8ca3336c3088cdf0c2a2c64328917917dd194666d861119be184c62193bd0a1e332454685e10bbe178c0b6865119c20d5c84983330cce4d263ec8cd7a4aa13e2328ccdb0c1e335c3098c430c22337c54693bd0a1e33240b686a50ade17842f1934906661f543ec91b910a249543f084f9092a1984333865129fa2e22328ccdb19ba0c6c1b286510d894f0634b951ca77b336c3078cd70c2a2c643088cdf078a0d245f7934919b6184466f86151632520c5c4860f19ae4ef46708cdd0d2e0c6c1e2834917de0acc35286d30ade184c621860d0bc60cbc3ea91b90f821f84a8e8365038e0a842ca864704761f7c20c827ea77b336c3088cdf0c1e335c9a293a78e021c8a9a4c3571e5a33829a1d1b9065d4ab60b684f6a4d70d2c9e251e185f6053c18851c7a81648d28bcc349248d45161f9909b8a1e141284ac5e109ed424e1ab816d2a6e0cca848c7db0669423e2ef85e328ad421611692aca0ef089c13682aea0bb089c0f44fbf87be3d4611785dc85db05641764f478792037439a4f3181d602ca795c3dd09d5391e31486fe9c8b0f6cb3242ed85da0baa720c03902821d12416c1e9274e07aa3f9c07100d60aba0e9c2110af606cc0e947f18bf211723f7c537087e11d23cdc21d029a1d123b9c0e904491da6300860908c11d4e07781ae8ea303ac210946c8e9b03bc97445ab845e471a046c08f011a182a2d3c0ef0925014e075805285870b0416192608b0f0f9c204458585464c842c1d22b0cb113861e883b087170e2c1cb429d8eb202ea14ac29d0c020a52257c5690c664962254cc8324d6331222fd1731a69113e8b98c2688970fcc3148501086719e437f43c58c463caa1ddd1f10d4e0e3e2fd86fe871752e48f040af815e10a2184c1dd03890a1630794e484ef039c112c08523a507fe35b84d5268507b634893668267090404841079e8e454421d9144815f18b48e9842a80fb45ec91a404f88b24754b1c91e90c821172024d35706e24782004c00900e201b4184838f07163efc07e8f71005204147f3800900e20124010804f015e01f4b1f84d3212a100484c82851dee035cb2f874f0ea61d1440c803d08ea07b4849404f877e013c84940af815e424c25f909a815f0084057800900e20ecc0ff800900e200841d986bd052502be010838b1f7e002403883b30b2e0e3c07e8f71009203cc112822b046241dc82e908503660b5ca328120809f0e2c7df8107021200240368071004209dc84a804f213a0f341e3909728fe4242027c02107163efc084810704ee4254027838f01fa3dc40828fe7001201a402480f300320894115823120ee417484282d70776425c03e81210ece1d443cd941b2bee0934099965f078a3bdc848841f015d0eee1c58f3b1f7d0e3e1c58fbf01fa3dc4004806d00e2051c184438b801201c40369653061313ac84b42c98fe21732149c3af2c2e0eca086c10d28f9095e03b825680fb00240388021095a58fc03e909084cf01b47a842578196027a10fc12f033504060d981f4817f00b41e1886880130024133909702b613ac05f9095001203f47df83d107ba599c84940bf843e405400480fd1f7e040c080804901e60064010827704a63bdc12b802d21220a4c06f80be8527002410f901501b603f47df813d01fe3f9c0798f310526424ca1982908527095c016909100420f3c1cb8257005a42440798049001203f47df821f202a0084080810304ee094c3b48ef684af00840048101020609dc10f901501b603f47df813d04ad0a4603f961484ef0ee41e583bd213a09dc8494253804e036c09e825284ef390c72383c30526424210fc0090206040400b80211c86391c0ab821f212a09dcb1184531dee0a441e583c3077a427484890930527517ca5d868c852303fc7f380fd1f7e03847988079004e032401c80490526424cb0a875921321d140a08291212d0a4e07f8fe701fa3efc013803900920084149909702821cd43aa81ed28690a4e84c82918a96578213bc06b0012055c0d782672c52425a133c00901fa595a10fc00902ae03bc416909882471d3404f4009826e002205fd5ff213101f620d909880a7107c05640099f7e0024b2990968013002484e821f212a0f2c029901501b6048c84983d300fa3dc4014804900420ebc21a82671f7e04140aa8fe72c4602fc7988037271e50d2133c0db0b55095e02480f304a700e4a65421fac5a13920f6c435075d048e03e8009213a3dc40148049024642541ee81ed1f7e04140aa8fe72c460324072948d1e621d64a1a8441213507b600c8f7100a640540919095043e0f7403e8009213a01240798017001e007c7218e4704a6032406980cd00e63bdc0988f3102c21dcc3b690850f4e1d8c08e82cf05ae417413b81e904ce113412b829303d9095e1ee84230919094e7b88009213a0f0401e807d09c1087e0c48ef7213207de07595ce83db41dc2cd81f88247014c80a812302aa07dc7df41239ee200a401e8009213a0f04024807d00a6405406d87410fde21a43b380f30032007c091962307b242441b69645071a15dc2bd81f720ba3efc0f68105059e))) (q (ReplayFast.packedGroup 6 0x2d145a78adf16a628d42e0811b06363e5ca918f7aad2b22443df82da838b07148c451a98c4a16348d4858ead27077c01241c5838a0d1c38e569180aa206423a568f949a0c6c565568b99060c6c5ba568797460c6c69251af95963e5635885a989aa1b1a164d0191eea060c7f541c5838a0d520ecc3cb0591071614686d90d4a188c378824506860b148de91af0b5205ecae286ab038a4874b4381d9158e59ec7ca568797822b7cb41c2a321450a3614691889ccf1704b384e61a84a1ac426a8e610d8e1524733888e851b3cb41465643a3d60a5c14f82272c850a36146871caacb183c2db952f29de4f22146c28d2ac959ce4138872aacb0d241a386f10e3255945e18d6516a6354c56582a3039e046cb3985d5025a4af47b556739eea417c095801f03dd559638c834706921bc437795652b1a4a1c122921d299a5a0c35781d92d0d533610394ccaacb5594b39567d86ba4062ab2d68d2822559490e967d2d161abcb43568d8baa1fcc275568b83b21abcb3e5565a2e63cecab25673a37a5714b45967306360d6c1ae8bb70b82135482590b522c206b4b40c22f055d59ce16291bd2b8a5a2c0bd8177048a508cb398191061e559418586ab03e65a02b39c55d289259cab45cbc1158e046cb44c4d51f5159ce231968905423efcab380f1290e0abc038806303fa089ca00830d0616585424686ab032e4914218829f06fa18c4b39568989aa421a9eec6bd27b95a1e5e08b4f1a9e356c2dc94b6ad0359bc5de8b4b1a921704a5b5087a10e0d6c1ae90169cd7101c0c48a769ccf39ac7338790ace759cc43b865b0cb2170430a8b44ace71fdc428945f0d8a59c62dd8d48a1af517c55c408f811e02142174e65a1ae3dfc25690ce9cc3509435884d50d8e3994730943aa10f421c1af901e851b59441469188acb3126427c5645850258bc9df544980824bd601f819ea48358e42c683d52abd4836258905da8921b0a146c7190c461a9436c86f1068e0d241a18245058a48dc8d7816502ee05ec2d486ab0256071490e828d03b341740ec8bc2a0bb5a0ca119640851b3304690967b07d659ca0eccb532d022b2a0e2c6230d4a559c0e29659037a41740ec9644838b188c352920d051a1fcc01181c52abe0e5c0ec96708ba303c415745a98ade190c30592f50ba20abc02f8057017a0a7c2d48203248117462e882270b1d4bd62b786430c164bd414b81bd0b52080c2ca868d006a0dea1a1c17f0686182428253cba7962f02b42c45907b2064c2ae56839ab62b045a58bbd2d03046c1518f74acff34942958cc4ace7508cb3f94252d0259045e18acb2ce63492b40cbc1158e330469093d525c159fe68d8ac1177a1264b39d3d509f546be91b8177058a0d241a386a50ade1b648d7967300461292b3ecd5b16962ef4151831b211159ee660852b1a41590631985bb09aa07fc3619641162959e668d852b197559de30a809b08ce45bab38c2af01e2527a2d4c1bd0b52163a906c6a50c4659c4905905d24194ac602192b0aceb0e5caafd55f0bb61632b39c6230d4a58f42b7868d021a0dd42525671ac7a01c41ed81e90b1d59be35786330b76167c9a086c4acdb185412e566b885610bc01a9244accf05fc93656658d9e1264441525ba4b659862c791910b29596e313826b2cb3163c2ca83db2415595e7469332ab33163c2ca83db23224cccacc56538bc213e2b28cf2d0e395926a9086c2ac8b0a7cb21c0e3055d07fe34a81feac83548491f53d582361a8c41a883b103e1f043c384b703160df41ae93d50b2958fe063819ca353077c8d4563d8b2a557c0f452698c9249a22f9c3e90be6219494f8837113d4d2e7ee849b0a5a4d2c459563b9e0e3fdcb18c085016158b691f9629a4b221ca723c5111c8d58962e0860f25aa1ebc431945f04ba101c32e561d87aa1772b0dc2bd03b65852b0cc2070d7a521c18685b5062e1b12b0bc24523e15856121820103894a7697288a1237245ec34c8617253a0ccc33485e92445584e54a8c4b01362c82b08c6170d3215fab07c3f30a09582e0c28368a87f1cdc8bd943f0dbd5806281850509460ffc01255f3840a0712af4c4a107fa1402aedc1db0389474624391d0ab9f1704aabd4471e4d54de349869919f5548e746951d84621772a71c6350c1e3c9c2e094e2aa2f073ca5f95bb2781540638a8601233953e60e782352a3d4a6e3219487040e16d494d5343914217a49a154eba2e6521ca74c3d5075d222637e85f911115396a918656a52318ac11f9290a98b507479354bf856653e2a5dc5c12bb516f62df85bca30f1b348c351f7828647da024c3cf009152de35094eaa897052ca2553798a4e4de2405c613101545be1f4916ea78b1aa49e247ef87921fba3cdc3cd0f354dee34d937a8b0b18442c241ed8d5a07b2129c0f904a552d626a960a82bf04f40af49b78a5a26daa2cc63d2a0117be2f795168bcb1794a2c52a38d3e4a8a225c50f089551fe0a2960085230344148426181aa0982a37c0d128dd51f61e39610a8f315bcb1d5463879e586299ac0cb28c51d2610894c48adb1abc99a41bb8ada06ea2b5c56d0e910dbe2b5836ea0ef03a483b4e4584563912a3bc3df24150eee1a383baa8e708aca39547587b2586aa32c5552c39506e105941aa8bf183ca745457830a57a2445c63b111550661139418a76f18449db48118d66) (q (ReplayFast.packedGroup 6 0x1a542c690bb06fa54527dfc56f14c60af44b2896106460c9417182e523a20e4ca58858f072a4a0499986bd28f20294049842f07de53aa052c0a5109e21e4b0a8ee1085e3bc41bd92e6814b3be422980a50592258e0868180817f13c438e8a63057a1bc437786eb15e60a8c3698c1f0b825c240e381cb25560bec0a796a10baa51c40938021003203cc055970b012a5b8c18f80bf1f7e597421540bf8b82258c8038fd5290e0614613813120a618cc3b885592d3202fc8ab56e39cd25b8c86e570b9b123c7cb71d6e305d55a8672790bb0ba61af4175806f00da1772b40ceff211243740749680a5572bcc151832305ca4aac7ba8faf2d420abab84c6150afe215c3fb87b310ee096cb83c5e90cad4aae53182bd15e60a8c30a896512c20c5c191832523a24aac0498189085e52141f7950d8c6e2faa955c31705461854955950d03060daca4287e70bd21ebc12e52ab811e06040829707109e0abc9ee8f1f00d64aaab83ce4f21760434b71c6bd0ba554367f5884f1dd50d665318af3054618543698bd901360d6460487dd183e5434af483daaa1b2bcc04d896512c2071c0ef82590f62201c9188beb07f24bfc25084a30a0a009426a80851e2e5a3477c47ddad8a179ca86435994c62bcc5ec809b057a0a8c30a896307d2543460f83752dc60c741ac839105de0f6c00e80210162049c2ea8ef887233dd40f88ee086b30fa404d82a30c2a044408b82fb038e09643d487b10f5e48ec40387e72d521044207818308e602fc1b487dd06b10dd617183db2962163c1c8837526661af4a3c550d87125434a2f505da0ba12d2b82d55b2bd246eab81c5c10d86225c96a886328be19741be96f388c610a2b52cf2d038a3de457982a30e3a1a54b528b6506365c0460f86a51c8e2f64531811b01365bcc096812b0baa0022b80c615039e1704a76857f0cd24b62b52cf2d038a3de457982a30e3a1a9c15e8e4717b2298c04d945d0a1a154460496a5062e0be4088814f27ce5bee0b2819aad4b2f645798a6301360af415196a527ce0594b7d96f39ee207c476e53e7ad524f9c0c756a58136044417e81c704b21ea43d7923b0fce5aa40c1836aa8bb42640f88f029ef33cb438e81c50a6a18acb798f790dd61bc4a2e56898c1e170432a545d96ca298c08d831b12ca2584b80968902ca51748448f7f04de4714b52545d92ca2584a2e8c1f0b825bfab44d6e11d1a509cac68f75210a5a22b80cb6506361a54150823b299a309cb3781f3280207fc5f556ff9d1a5634a8e8faea8bb0934746958d2bea3dd4193826f10f204e4770945d1ec15bf634a838928be4c2c25b56f988ce19527bccf2d0e3a18ac0e28f79181214341e286ff183e19e497f8beb2dee4b2c5ec56f78c6e1704307838908ce53bea2f92dda9de19527bcc1c51e5a5bcc5b2831b0e3a18ac531811b2dea1ba42a88f790a222f627bccb6514c6046c18d96f725ba0594b7c8f792df7053c0cd56f9ab1a3dc4942813503354b7624c831b1ef65aa460f883b27aa4b72b7bc11b09320c6c34a82a1047609f40e382df0f8a208cb5e56f5a18656347c556f39e5a1c7431586d3038a1a9ca41834b1c8e14342a88bd918120fa4b7996cf183e5b147bd863702ca58fc5f556cf857a4e144f696cf264a57d435e9190ade72f643098695054208ec14096df04fa024c60f81c70b820e24a86857ea1234244b5456f1854608d443787d70faa46e43d7881f0fc259b4259818906d15bbe3d487b3247621fc27c96ed87ca179c90a842eadd751c4a1985d520315ba612e818d0f0a1ec2b73c37d096d5b9627c85eb11095b8e5318af317b2026c77f81f121115b867f795c51efd040e0818502adbf079cb65801d2bdd5b7635b8884adb707cc18b830caccb15a43579664a4eb556c965817d02f249d2aedc2c12bb55b668c288750cad549634a9524adaf12b4364439787b20e5ab6ac49907d613e2aedc23d2bb55abe1f796ae851b15bc3139385051a5b2ab69c2a306d15b4612195f2880b101432c43dba9620f6c2c756cfa70a27b4a3c837507b54e76358939cad9b12141cd56cba70a27b41edc3db072d5b2623e83ef085d48be9178658ad8f467c43753af8d524ebab62c3892d315b0e3368864ad8321dc42886c8ad7f0d548c456bd89aa12cab5dc19706155ae604d862104b95ade7c58f03031240b20e2cf2d03895ad611f82bf068a0d029b6c34526d95ace1f584faa4e718dc93956b18b76195ab57c47d08b95ab628185050d1618241a051a98d5246a2213cd4d0b72356220cc419084e182ab55c8630cb15a0e34f83892d065aa624c969cad4f046c7c541c5838a45e438e56a59fde40840c28efead474b5440292fca9db183ca7656a180d65472b4fcd1318e25a761f484f8ad3747bc0564283abde021414156998c1e1704a2f9697a9de195ab41d50f0b01548e1f7926886e70afc4fa41c5838a1c72146c3730c1507c607480b2838b071414681f0a57b0dcc1ce50658c524a0a7cbcb45169e2d4c5988b031ef71a7c30785c109320e241f48f7b0af907c60f891889ef7543c27c4f699d1a17721c7c38f068107c6378834703e21754942812d237a3e5c7b48ab9149a5a3c0e792bd20c93da62ea812d02f6559cb4692eb2236064489084c31f9d07c68de95c51f2e5a0c5e08ac71a9e359408d81cf06363da40f88f7a9f2f) (ReplayFast.packedGroup 6 0x2c0c8088a350c2639941ac81e5055e01ac7cb865710ea492c8768b312bd239acb3a4f97857a18cc5a58e6b8d7a0e1a732ca3520222c0c34a90bb0e563be4735887710ea2144925919f21da2cc4af483db05de16247ba90a9030e12b473286c29cd72c0c30986570cba18cc2038b4b2152227eb1c91728e5702cca0280b100ce006404281270591072e7c782bd0d4e1b4c48d8e6b1f2e185411a81cb157231c4b5c87a90f621ecc91d91b9100e21fc44f92310cae344c659863325fe352433f8387840e0c320e5c91b057a1a5481381c9039642640e3802b0baa07c417d96e3024e51c4b85814f063e00840799563073a174c89b90071faa0e241c3838100f200e453b872b012a1d027cbcf97146939ae19182e512c6174c85d8faf109e0abc78f806b01e203b41cf915720a639ac89b5099857a170481396a1038e0bea7c7c2bd0d4e0f147c782f7123642641139107055e01ac2ee50278b825c227c7c3c512363e164b185d3220d258ea8e94868fbb54bca90856c83c30af438e86a70da618ac0b1948306961524288850d0aa25b3c3ee82f905ee0784b6b891b09aa44023eed6cf057a0c5c192823b122e246c4b181c705d23dec62e8d130c265b143ee83890c62182c95e902703123e127bdc695093205b47bd8c712d3e184c41b88351076218c428929f0cae1b142f4866906693dee307857f29da21343348e67a47646e4ad0496385fa572caf7491b8b6a521c733491794ee2ae455396f71ef62a24413c1652c7d14ce796871d0d4e02fc3698695038a0a8c1528f8f202214cc28886291c8e258c413891706fa125c35884d52419245e7968a35250652c480b8b1505de2cc41f5849902da13e441a883b10a21e1c94f96a4904f1c7435386290a2210041518f8f2022245c48d82a7054a0af43698535168a183c7f2831f06c2448c1be893328be45cc42687f71696174c41388770c661abc2ce8655077a1d148b488152c3d448e3078567146a245c48d86d12506405c58a8b310c6e0fac24c816d09f220dc41d92d510c621943c3945f0caa08dc11c818d03160e041c394bd02261c9a7f2d01121ba39a486985d325061af48b9868d1fc70de4a754963946a246448e82a1059e0c5c191832505c6474481e90d3072a15dc2b78fe90b1e176c59885970d7a081c0b6808f1fc63f940eb94672861023e0478962a1a70df45a2893328be45cc96a8b4b112e15b281ec429085618242ff9453053514ce79682a3017e3e3c80882a1057a1c743538695160614cc28686f1146a2cc40b696a9106a20ec4288787253e3994362831706c20be4088818aa02316d42dd94871695399633486af066a2d2c11994cc8a670a8c79680bf1f1e2c0c48b891b0e3a1a9c36996410dde28d47cb83752dfa13c4af483db05de14ccb1c947322e62d2c2dd883da1ba0d6c8914533854e0a94299831f06c220f41c187430f4e39942ab8559280a40442568ee1080e3e92808d14f080e3c5a732c58d1ec212b482583e12abe165c10381f9202120f681e855709aa44ba299c535219e3dfc7328383022e154c3a290db21a620f42338532adfb0a8c51a8b03057a1a54598849902da5aa441a883b103e21443c3929f20620bbcb8796a58d2a16342da96a506b60d84198818b0cd21b0c256910ead4b1a5486786c9095a3dfa818d4b105f60df408884b69f2f2c0c5a283892dee517c58a8855104640c4598816d1f2d590658183c5168a0e24b7b945f162a215441190312a1b2cc47cb816d146940c634a92ff092a4e6a7c7c2a1057a1c7435386d30c56058ca41834b0a2214342a896cf2a1a071c7c781e105f204440a796d72c821704b52836120615906b20948706c2399c81856d78ba6177435e806f05d55a9630786950b8215fc96a889729da15b433386ab2dfa0c441038c789f1f1a9c150862b0696520c288850d0da65b3ca8681c702c61a5418b82e92c8253b47c786ab2c060b82b20c2a10d2a2ae46898c71047605b41f4861305025aa40498837106a4f9c4028851081e104432996d69f1f0c5c34a860f0b8215fc96a88970d923e3c2e9951daa3a0f548b950ed82da5aa27c7cf8f095a43b2a86c23b04f94b0e23e90af8c92115a82ec6950b1e0bec2da811120b9405e1f98431085203ac112955a9fd30fcc191832505c64744a58858f085e0e54b2384530ab93de635891ca817f07147bc96a5017e0d327e0c5950b1a41dc2d5842a9f7f19a416d444f9f82405c7f490af01b64b0a1acc58f0b2a08bcb1c9173232102fe796871d2d4a1bc437786eb038a3de457982a30c2a1a541ac80bf18120fcc24b86b109aa5c0c60f8fbf2a1a024c218842f072a11f496592a52c82113a7dfc695062e0b8c36394b111220df440e84b0817f0714796871d1ef25a9437586ef0de20d6457982a30c2a1b4c34a84f1093202fc2b78fbf2a1a024cb83811105de0e4ca58858f06fa0e542da84b71042218c32e865708c618c431b838b17d55c1e0498a63057a25944b082fb03ca5c1c2ea82af01da47442159473290e309c2dd8faf2e230624829570781263dd40c490190ab210ac0d681ab072a01caa86c2bd15e6185434a950d2962163c17d837d0b6a044425b88210f5e218cb83966caa1b2bcc30a8695038e09643d687b3103e21fca86858d2e1f0df49cd570da3a210baa86c5b50b12195c941950ca557))))) (q (q (q (ReplayFast.packedGroup 6 0x21d43e0885110020b6c36484ad0b0d0e4634a839116ea5a2c53b8c5d0566046c24c87dd82da0b6c3dbce670f790e4638e86a5047618ac34a838b072214cc2f9c31b0566162608d82db0f8e226c26a86c88a670a8434a8ba321da20d442891cb095f1abca668bbc87231c74352862b0d2a2934b478aa7056639845268e8d2bea0c9c052815302ba071c9e087bd24765becb54438b8b6a16ec252858f290e071c5de8d1b278243b4191d23b0f790ba611d8f2d0e3a058c3158009017e1b4c48d82e92bd207841ce831316ea5a2c53b808f02361bacb7f8f7f21ba04b403696d68627246c34a861305920c4c5db8cb306360acc08d863708ce0b6c32a88630f850c4e48d83892dee44dc5c285d30636258c86742e992360ba45ba968b14ee0c7462e42e992360ba41898109176e344c18d831d823605b4b7f96e086271a54426885724761f1c8768ba32d0e075a174cab92dee2a2432487b685932ae4b7b8a8883c319241fc860a83af0acc9fa41098712517a052c58f0b2a227c999408f86363e148614009817e3cb438e8695038a1a9c15e853303c2023c2a485110a1a154437686f1014a042430a82351f2e0b2400482f905ee053c0e3956304b61ea43d9923b10fe48fc3198c7921da346a004c235062e0c9400481f106b2071c174825b0f5a1ea43d7885123721f9c362836b0cd20cd40b281851dd100260049015024e075c7b842c9846a185415e86d114ee2a9c1f482c905f20bdc0a781c72ac6096c56084af0f510b2611a86150d2a0c5c1648359038e096c4ff87ac8593135484b41d78012060c0c48fe71dee02140c041098d2a2c0c51a8b310c2643b40b68837106a20ec4318851253e404432b85e90c660cd45a580fb8cd25862052c2bd0da21a54a868615046a246c48b80a505f20bdc0a781c72ac6409c2e98c711a26352473e86330be5029648d82bd062e0c944b185d30fba05b47bd8ff5038e51c417e408f9e5a02fc29981e10e3a1a9c36886d3038a04243148e470626023c30a8235071602940eb85d501f600cc0e381e520ee096c15787a900ae121c7e0842f0b120f941f99487095e346c24c816d2ddd03eea58839501f5075e05282350ade1a5484481d7063a42ec1648577057a0b3ca5882fb20be053cab1919103fa41e4afb81b3292e1e52052c56f057a0c8c19282e305ca52c42c78035072a464435e917328f201148ec8fe923a2029404991e9085d023e79680bf0a660424189871d0c521a9c72381e10da6071448e8919202228d41c8808f0baa3f041ca80fb05de079483b9473055e3f947d740fb8ade0af42c782fb24161af4175408f838a3cb438e86d3017e1a9c29981e1021218a47238313072228d4808856f057a42ec07d82ef28e63dd480b90a9166212b40b690b51fd6154c1f0808f0d7a557a07dd089063e0c742bb80fa872328d448c891d0ade0af4191832505c60b947f491d12962163c5988395250246440b686bd28f2023c0528feb1eae062443c8fde86271c7431486a71c8e078436886d30d2a246c7e18235072240c42ea884f062641dc11381eb055e008c035848720790c4e2ea82bd05f6053cb7181272ac60c7c00c80f30ba602ac8398fd52e160254098968d0ee2458426f8312909f185448d82bd1572159c81381c705f6053c093956300322b0405586332c5a5a641f294f28723246c19182e512c60e442e990bb1f5e213c1578fe59e3e03b4b884fc392361c7431486a71c8e078415e86d3123a24647e18fe5063a0c7c81885d5200e0bec83b822703d60abc8e8802300d640f61cd842aa00f2d1451a891b029e049ca3895630032174c5a580ab200e18cc78f9699030a0df48915031857a5a8485d82fb0ba608acb0e91729f87246448e831706460c9486991d1207a213c21542c9838e0bbca39825b1eea405c85487ad095a214485a86c30aa6155c355808f0591075e11a85b50b1e071c171825b21121eb43d486c1103e46e485a92ab0aae19bc80c835d065d03ee167905f05f6075c0a787951f861dac09880fb1f1f1ac426a8286871708d430a838b094a3e3c0e3825b0f6621fc91f86330c6e2b04544948728e64a0a7c7c2bd2962163c17d8395029e558c2ed8e6583fa0c2a252c5b50b76113ea438ac0871723dc479856f0a6a0c5c191832505c63fa48e883932962163c1ca85b523221af43219479011e399431b8a8907161294b23845309aa5344427844e9ccb1a5491f887713ff21448d747dd9a261f7468d439195720c5c4b187dd15810a1ea58837d20b9072e0b2955a82133cb405f853303c20af438e86a70da61a547c786ef039615bc1ba8e650c2a08d47cb9099072225e44be9031247e18c4319863713fe31e461f83590d7a558c0ef9479050e04249d6503190ee21d440f87ab04b6071c81883db093257a462e49ff8c6631e48b995631e7611be26a90b4872308d430a82bd0d2a026cb5c96810f5a1ea43d887b3063a0c7c42891b9100e21fc91f865d0bce18cc239846f08220df4016837f2962071c1778391022612b436186690d560cd40b5830d03e6081c2b589ff2399426630a82bd0d2a426491f86331cd62b0284cc87710ea207c3d5825b038e40c41ed84992bd22a9a7cbc2350c2a16d42dd858f0b1a521c0e3837d2c722b0463c825b01361ec440392310822104c65d83e508c642ba732c375057a) (q (ReplayFast.packedGroup 6 0x2d3c150858f06b60d843648d21093205b443787d924aa1e1427c818d07ca0fac0498cc108fa10ba364ca09141616222f9c3f32585163e5638b4f290e356c1508a09141612d41af85891a4212642c78d4f014a15b486e889105c639f412a90728b1f163c99f81e505c640840d5962a8b130af41f9970504025854282829505c65aea25acac7096a348424c816d1ee2224473044b5969e2b1c34a901706fa125c26a8e611122226c8cf881d0e7a21bc25a853383060d9a26fc28b0615129608884b2864707147968009185a1a5419196510da61ba428686ed0de231fc5638d2102da0fa48768837106a20ec96a88050f5e1f043c3929f095e2d3c2528bc103af0c6c0eb44af846a5ae404d886f06be0632252cc7f04764bf4b678d4e863b0c7494440bd833a066c05e927888df54249f543938e563be21c8c4b110461eea191c1c51e5a0024616869506462f0418d82b312762b1a1c5c5690c7621921bad43b1cc10c8e0e28f2d001230b4b2886d30d4e520c5638c7f169e08d431082bd0646353c31183c506ea0e2c2da83911a4257a41ed81c70e5e12bc3d64391813608d40b690ed27ce20dc08887af27fa0bea1c5cc7f0c42026c11a94870b1e163492081c706fa1cbc3d888070822104c1f283e708c642bc66043238d2a0e24052857d063b4b5407dc89706b102fe0b690ed0fb60cca052c5b50b72521c6ad408f8c764962004cf2d0e3a02fc004808f0a221ba428685510a9a1bb437880a501f60c6c191838b14ee0c74427860924d10e2e15986950b110c7653b8917109e50040638459040e490207dcb75149a03ec5d140a58da21a5415082a3014a0c6c159831d04760e2c140827d126e17b42f8962f038e12649e087bd24761e4427c86af02da2b0410391da863b0acc5818a35063a2cc21c5c2b304760a0413e962f038e4f043de91b9066a05940ce432387161f1218ed0ed02364fe441a40a585462dd47bd8a4d15be08ec299408f801202fc796871d038a0c8c052831d0722023c2f185e90cae0c4e2578876811f02fc19181c51e5a1c7400480a5063a0e4425280bf06460714796871d0012029418e831b05660e443698163299e3e5404786a5078a0c6c11d831304d6596c1c994ea811f08ec38e816306360acc36886d308de0cd426f8313011e0aac37585f302365bfc86e96d71efd17ce307856715122a9c31b83eb2db1137e55c816d1a2511be34a87d70faa4b543e0885105b61b2408d84ad21ad0e46159831b1f090c767bd8a4d08de0c742f185e9046a195c56f8875249617ca18eca4d1ef611bc314869509be17cc1a68adf1c8e0f1430a8391176e225c8138e61038e0c5c18e45f38c521b4c0b194cf04762e1444f96d51745137e41a84af90a20d62237c16502da556c5d143918c2a1ebc431825d247e1974049863708c610bc1f78b8486b31a547bc431d927a24e434a86730cf6585418781370d621354922970285d3592491f42c9837a1af4a3185b0814b0024796871d038a0e44052834d078a246c04740a59e5a02fc004832307220acc18d8695014a0b2449d8a7685931c74369862b0476058c0f082b30636213c08d96f50dd63e1418e82c8814b3cb438e80bf00120c8c1c8862b06360ba453b87c518ba046c0b696f52dc21bac746958d2dfe02941358f7485d33cb438e80bf00120c8c1c8862b04760c6c1c582e90d4a0f1418ec31304d60d62189d0bb21125334b2b42e99e5a1c7405f8009072218ac1c586d302c608ec18d82e905560b24324860b257a0c4c1c48ab9063a344a189d1371ed2433a164c31b05920c4c08d95072dfe43721c5c91b0d4a0e2a1c8c323001202fc79681c516ea29341c88adf069a026ca2e439181f62e8c3098f7b0e3a1b4c3158163047607845c286372dee119c32b8bb710ea1a941e288010b0e0df42ca826b2162154c23740fb8c263dec34a90ed02da20dc41a883b10c6214494f86570bd218cc19a8bbd056203ea191c009017e3cb438e81c505460e441918adf202212961a683c5011d0c8e31482a10da61a540b1823b299e12bc18d82b31f2a24dc24c8323094a224436286af09be046c3ee44df8476137a252c2b306361a543df93f50be50c8e24c82b30d2a16d42dd84a5290e32ec08d816d07d60b6c19184f89f2b1a54af494eb12763e527cbc7c7113639827caca8903fe2b027c2c695094a24ee08d96951cc124de18d8695154e046c16d87c7113624dc36286af299a346a49bc5b50b76521c68d45f3856608ec2f984dfa99a2b02257c401054e0a9415182a10d2a24dc49d8a4d113e2e8c24c816d170a0fac27c8835107621443c3929f095e3dec36286c3063e0d6c1b084df066606343a08239257e02827bdc5b50b76521c5de4f71a496467c77bc4f91dd317c41994e7d82da492c8cf877f09f206342f8835f0665227eaf481e1113d398634a8f9493ff125c9cd45f38d2a59921c8c2a3001202fc796871d038a0e441a6964087233cb405f800905421c7436986950c56058c11d82e90d4a0e44af481e10be62dd4b458a770566046c16d87c711361f1436286af299a31e23e2c5b50b76521c63c45f38d2a213c3e285f3113d247631b96f8913f2e14a7581ff17791f1630985b50b76194c2c7858d290e071c1be8bbd19764f042c388070f89213e3098695149a5a3c2528a89056618dc233865510ee) (ReplayFast.packedGroup 6 0x4228eac52125c1473624c92a2a397125cb5e51afa78e464645388511cc10e4e0c18392a2c3125c9ce515787e610ba89bc23f200d44be2b4863b07d62192891d28907125452889cc8321da2b2a883c56927853fd626a83591fea12c2880c2a10501437692996d4a1af19f4162923702f64b240bb9238a1a7054c94250cfa4a65aa285ac34f2b8a5a9a858c42f2d9a10c2851c6030d1942662749097847e0d52004c0090db6594283cd6c3066941de24c816d09f141ce34d86cb092e1bb282fd5e929d541762f6866d065d0cfe928833f057e0d52823ce6b211140f62bd838c8a0f19e42834ef1830e3bc2818c3890b0d405608d8938a023192422e500782fe48da7fac5b506fa1632409c47d2a451ca606884750e52204a7f5c4630b093fa61f388649fcf27b41a84fe582da5b52253c6c3094e517a7eac235054621bcb05966c9f8705b477b4fc1830612ca7d2c3591f2b16d4a434f8f82ca4fb27c3c043008a16ca7c2c60904fd1e960fa87a50ee13d1ea4b8f469ef718ccb584f79863e048a3bcc76d0ef205ca7b9c31b1cc13da61d085a29cfb0e2425b4e6bacfa428a373c6110dcd24ee31985bb0d5e167a49bd2d50211246e0b2818c922f1844b03489f8c4e164244dd371112120062f3840e8fcb1f942a8854d208d1f968aa855920a1192e96281a8824701e40698185024512d660b93a916c112a61ad8361206d0e4e07b81432ad10c8e014802d096d072e2dd86af0d89071635486272d9d040e31b865680133cb40048d65020610040e28c310da235a428886290646508c5e182b31596046c0e58393096a3494af484970c961f543768d5f0c8653ac21a847d09511bb62b496dc8c970fcc56581cb17860acc6b485110da6284c50b8335046a2d4c0b187df2e0a533c321801f058e33146af83b7025658541d28f8704d63dca25ac11b0566126425a833527da17c427c883510761f043c382db0b130d740c544b589321f543ec881f24aa1e1425b84f9031e0df41f2809308610e4e7968009038a30c4191942317862b2c08d8d650206072c1598d690a221b4c36882a316a6058ca678cc5096a5b5469295e929d6125c6af85690d6e1e4444287bd0faa0e4a25ac2b3106a20ec3e0929f07270b6c1ad93ec839705b40e58d2486473cb40048d65020635a431485110d4e520c72383231a4a0af41f98a13142e5c142c4801b2c2a02ac2ea82272e190c8e79680091aca040c6b4851129062d4c15181c5186208d430a862915961a9c368849902da0e4c19a866d0646198c15884b48647118c23e8cc50c6e0fac19144b589320a8c30a84b5106e20d441d87af103e1cf412d966d038e024c21596e70222062493382fa896b13e41f283eb24d233121c9c6150fae1f643d7886324aa59b427c80932dd9040e0e28f2d001230c41c996511906508c5e182b31596046c081850d1a4a192c376410380123cb41c9965117862b2c08d8c83038a30c4159861328461b4c08186ed1a4a12d46a9856f0d4a188c1e2834d04760784662863708ce0f9c32c887710ea1f0440082dd27a21022376c613093205b487693e7212220dc41a85e910c6207c32c8407096d040e0048f2d17862b2c08d861328461b4c0e28c3105462d4c31581630476192c69281e1198a119c1f387e502060d841af86ec8fcb15648e28fa482073d84ae2810302551bb615982db0f861ef43e0880523721f9420793ed030a0d9a325c2a316a618ac24c816d21da192c3768d530d4a4f5225ac577096a163c31986371abe331435e820712c64bfc345830c909f47cc09547338f4e1cca3eec1c70f8b0b1cb0a47bb87f21412376d6a90fb64fb21c9c1c51e5a002461896510da61a9c6418acb0726143437686f11a4a05b41f490ed106e20ec96a88050f5e1e1c94f84af16a608ecb6792fd1aa50e4e0048f2d2ca2320c56581c51862284c50b86d329062d4c11a82a32d72026c3d487b128ba0e4c91d88070dde07c487692311b12349466295e925fe0784251824704860092374c4670b0d1b261fc92688c970e2434f861307d243b441b92d5100a4a2432984088be74c2c2c0458f8d3e184cb4b9288896b16d42db94871abd0c8eb14865883cb0e2434f856707d2184c96a880510ca4a24325840880133cb40e28009185a0c8cb2885110c52282c5048ac70e562f0435394831c8e0af40f295e9202e1624b82961503be1fcc1cd41e58012594479681c5185a12d41918ac70e562f042c782bd0a22520c3538d2102da17cc18b835d09aa1b24b46900120961dccb75855901da527ca5c82fb055e0794b2146c9a16a155c80c45f380123cb4b288ac7038a30b4690816d09320c8c31485110d2a1ba225acf2d0012071461683232ca22b1c3958bc1057a1444a418b4f0d4e391c31484b5062e1eec6908e6b09aa405c6ad86c92d1a47542f98cc1074a444a3ddc49902da21bc3ec925509f20f941f58cc108fa49a2395c69506360acc49d458f854200247969651158e282450583230c5214440e28c2d0d2a1a9c723858f06b61624690849902da1ba626a8e611122492c40e84f5096259ec1be92828b1f3cb400481c5185a0c8cb2885110c521a9ca418e470b1e2b1c5a782bd096a0c5c1b086e91a4257a480b94732cba125c7c746e9893205b443787d924aa1e1427c818b031a0f940888093086251cc17d458f958e))) (q (ReplayFast.packedGroup 6 0x28a438080bf050e1a54289871f18ca34bc24c83e92a122ab41a28d4117592ab66328a290e021c7c1438513017e3b2c59c8cd715593b2e05f8c651a5e0fa424c8a290e021c7c14385130d2a350630e9373261222a4450923b2d52059476586cd246e4494119870510c934be63282870a2628a4380871f017e34bc5cb831b21be2a6a697d109068a2a6c5928cd781363c84b1891bc98cb28a414386ad18a234d46324a29817e335c7968d09093228a41a38aaf25562eba514ca291e5a342405f86951a824c2445388a110a248ecb548d2f1ee62eba697c16506e5340626a8f1699af335c7969509050e14545d7831b050e430a66bd509050e1a9c7968bfd8a2a2bee39186fa94530a1c7968c66817f0a1c69780bf17fa2f341f4934b0c6a303a2c6d24322fd02fe69786ad06ae17949618afb0b1a2e5c24c80bf1f85163666b8d2f25862bec1ab86ad050e0d2c28a858d046a18849d3934525920a8ca8194e307d234022c6cb251452126405fc16d017e3dc42f4858c915f3c9c4578108a6a30fa49a54cd79a5e0d5c66b90e6a12714b49a84cd7a74e34ba62fc0c705292bee2f283570d5a0a1c5b68c510932317c1a58a6b15f605b411a886f21261f642f38cd698bf0a1c2f28b6d0d4e0d5c9d391c90df2317c3158c6115f60a8ca7152c39a5e0a1c28983570e021c7c8924d2f850e54747968c671a123054697947906962abc9618b3a9a5f0a1c6338723239234bc1c491c91a5e34ec2e0910d2a0e43ba861cc67078a430c6978e8d07120e7c875551d850e1a549ea8c671a1230546a086e1114248ec8768aaeaa2b13548b1550d8e3e4422a84c2870a261c9488454f381ce52929d2c17f13e91f7e29792e08f8f143c37f4671910a492c9d2445f8d9a19c2143c4e509aa1f1c3ef8f2d050e117c84d9099237a57147d594f302362e5c2969164a9e71f7c79684e5050e117c84c917909aa2904514831b15524dd686c82a3250e42da84dc3f302fe426a84ccf2d0e45117e26a871f08be26de803817f21311f1e7968287175e135424b87c7155d1f7e14384e51e5a1a549ba94f30d5a0d5c24b84d516be225c448888f10c61cdc8bd8817246a2f7c1f786490fbe1b4c9068ae92a121c144db86c9181e118c9105509a51a13246068ec5874245ca3efc71f18263b0c76293210fbe2ba2a79c28709ca3cb45d78c1529db0acc368831b0d62135424b86952853398444888830e463b029bac4d509ca3cb4391911ea0bb1b448cf905c9a6b14b444e43758e3e139434a8baf182a125c26a86b106361b441598ec106e90a1e1439311050e1394796871f09aa27e422f45ef8a5a4dd443842879e5a34d4a3982870bde0d5c69a84d509ca26dca149164a9a32144b0c5429a1fe1bc48af45ef9a6a0a1c15e8f2d0bde295ca1494738e464f0aa14c6a709aa125c356869517fa26dc38588b7116a22cc3d7881f10a2492c2598e6110e213cc0888187062e17c42f082f905f60d2c0e3825f15d117be69a82871e5a1c8c9e185ef15524e846814d3589aa0a1c2728f2d0d2a1c7c7628ec31a6a0d5c60986e1220622841a8917b299e48d45ef4d359e5a1c7c26a84e5223d1636459922288bf145c8b1428789ca3cb4143936d16764c4455784d5092e1a5438f8d41223e1b8430f91631152229c28b87af103e2144803817f096639841199003030e0d6c12e428789ca3cb4a6886a70c522abc60a86b109aa125c15e86951a761c8c9e191031a120d2c0b68b3b2de20ba4143845f28e6223c1d0812f2c110a1e35884d5092e0af434a8e6106b2586418b835b0b6a34d4a1489ed050e163459d81c706fa08d4258882110361ebc91d965304b5537e26a911aa9a33cb426a84970d2a1c7c6a091030dc20d44453881f10a212c41ac837d270a34bc2e08d3aa92f18d4308935a9f87295c2f28a409ef318d4a474f6d9eda1bc47b545ef8d5a0d5c2f28f27116e22cc45d87af2496467c39e85ef172e12647e18a408bdf467c9258f2d0e4618a420086950d4e1be41a5949709323bdc0b685ef14520a8cb3683691ef20d92a4bca9b1faa2c922f2c3570d5a1b3418d82b30bca54943eac7d5292d19c62f28671110a4a7ca4bc8b52a4d17962f685e4a8f32ebc0eb8aaea8e70d5c9ee8d34a8cf553c45954638c6a07b2a2ec34f21cd50c688190ef095a3e429fec61f26b5028603b80cb01414fe626a8f7ca7cf135488153d58e4a4c4a5d6cbad0a2e2ab418d90df8236437cac68fb0a7a341547d881891e414f0e3539306a12f425c92853bb892e4aae26a87c6a0bb41744414ad99ee62b625afcf7316bd3efe24b84d50d62398418b94df0995042e097810a8f8f1a5418d811b0966209441187c711323efa3dbc16d2555075e0b684990d2a0acc3db81d682170c5c8f640f581ea04ec08553adaa8629fa9cec5d523f14e6e17b82ed05f94dc69d782ed26494c461a396169f7f3efc363530b813649c49f3433b86920cea97ed54315054b266308d03166a303c55492c382da43b495ec83710761ebc3c3929f095d4aae98893b4a54721142a25281967e16e45a3517588d614848ba91d4a4f30c6cb8052678c7e16b2906c62b02c64eea87bd0f70de2453a174c6330b761abc174520b8d4a188c2ca51f389ba47a634a81090b82476496a8667112e1b0a8edc035006616521edd69307b5476634a8389261a) (q (ReplayFast.packedGroup 6 0x12b47b1570787d2188404d840f07864faa866c35f21995c0e07482aeae034a241c4846eadff00249a756fd8b6a16421a0c0090e3d092e058963104960d02b7dc7310ef605cab7ac24526f920064008654ade3126c29592a6addf572cab356edac224b4497245338a660b6aa25d44b06cd51ae105946aa6bb15bc9ae503d878e40f28eec6d723b9078636b81e08fdf03443f755bb8d6a56ea9d8c69f2761168e35985a2a41b1b4c90650d78c0a435a944c69f251154de34f9536abe70b1caf953c98c364f22948c34925215b9e38c96e6a99700eca65533d8d264cf2169c69705a54b6630d93c9039e4b62a73c61b0b724f24a73856cadd74a3c82856e78a1a5b9437b94ef0ce617fc38856e58bea17e4388867f0a01122e1ee848aa4cf1ae4933550787e618a4a8345ed906a20ec442929f0bda0cd2b71c463085d4c663539318adc31a9c9a74bb38b7616e45d956dda6a61042436d24b10d95b6601e803909995b5e40f88511fe95b3e31191daad771704b5d473f8e7e1cbab66c06709155b0e06391bead7b35245a589ed177954862e095392a425aee31b846b0ca95ac63198654ad4f170455c56a586fa5a862da931aad3f48ec8ea569988c6158aa1dc567287654e2939c61324e52b4656896f715b55a4eb498b2aad1318dc2359688ad2f28d49358a4cad2b2cc49358ba2ad2749ac5ce568f8a5a333ab45cccf0a46336ab1dc09b2c755a1e96886dead030fe4a8a567d89b23322b3dc9ed1a2159d628e87baaccb11ac32c565788e2184c32c56538c6a1952a7bc6d70ae2190c8ee51a58a524692a1fc891287e223a236c46d088553c64f694f729e13fa630e8fe88df71a9c37d564b82ca5142a9cc6932a7157be42887d4aa2b1b4ca8a5467abde14bca33564584765912b24c6930c3215fa935c62b24d522262868888ac8319249df562d89b214fab15d29f11761f6492a849b0a5a1c3cb14c5e709f558762dd888aa8d706cca35561582da5a72b05c16d2dc946562949194ac130ca41a655f58c7a2dfaaf7c63d0a5e1c3a98bc5030a0a19e498b55bb8c7a14c438755a184760a62ab4c4d10ac50e462b383890721209e5e88be3104e5aa2a8cc6c32a321952ab1c5c106b1553e2a9911aaa5b4eac8e54ff58d2a3fd2a93c6290a1e1bf2a92c5150775548e35483daaa3b423c9ad55158c924832a84c79703a1541e28794efa7ce1bdaa76d21b25c9537e372832ea77b1a541c493bca8f31704a7751cb8d2a472aa30c6110dbd517e08d8faca7f718d431e8ca4a7cf19e428053bd8b8254b4a2f53b7868e47c42fd9552a6531a5499453a78d5a49da9c1c871091f123c7ee53738c6a3f72338c6cf0e0e22d433888b2a6e30d2c9b85079846a185483c535d8ae2174c76b53238a1e10a2964d2d725e53fd624b8ff4a5870214b2552b9839e4f2442982dc8f8f18a43e352ab856608d40e783352b760b72950c6b10d2a125c26a87912571129e2e0860f0d5a1a5445b88b5094e4b5442882d18afe0b443625299906a13ca921c4b3254213ca253c5c10ace1ab43668695116e22d496a8851094e22128ebc0c70c92437e93486090535431e8dc884ca187031c0cf4fc3a3ae22d27e0c60105013b2e0a7830a9a8345ec8dc952699af4624a67835498cb16e4408408f8ad2023a2d1c6390b45304e9c1965896bf1ac426a849710562144264935d06b12ab61599391273d0e4e45392e486eb183c4324287a76e1b7a05fc393050e44dc05f4287955a0e4c05f86d706ea0a1c609862b02c63cb460a8b5f111e45ec91a8bdf04760782143c28706ea2f34556869526124cec5af43759e5a13941ba94ed0726058c3158aad017e2ebc356849709aa1b5c11d81e116f614c491a88b5105613241d083a522e62e9a1bacf2d09ca2ab41ba871f06ae335a574c2c728c12ab67968aad0d4e0e4c1a5862b0e461be2556cf2d0e3e0a1c57447d386ae1f4a289c16315590e4e2898393069a0b149d280be96130a8cb0287a92d710e4e289828707260d1c9ea871f15d3139428e951487270b3c289828706a2319458486f109ca13546a08bcd15d2295c04d8f1b016602c4b18940500ce032400c9003209e049c1c98faa9a8313542728357223d3406b0287a89613319414384e5161258c46a08bcd1a022ba2584c4e5017e1eec7658b0909aa14c48af4ecb817e1eec27282870d2a35045e68a5717be026c24b84d5246a400478b88b5280a207c7e0904a9a8313941ab94de98cb144c1a8828718ca58c47968b3b18ce2abc04d84e509aa34be78b86f11e35340652b809b1a0131962898351017e0a1c6328b3b18ce2abc272809b09aa34bc3788f1b27f650140ce4d2f8e46458a66bc4d5223d319698986f1253131463108357046a2ce25fed087218d0f6e8ed83da96db00cc01882fc967318f41f3945a95b30e2487445139e5a1c8c2894aad8d4e53f2514d1b9297d144e27293e6817f02fc514823f277a144a520c515290528a65148bfd050e2db459c84e502ca5aa441a88510a2a290456c81652d5220dc40296310c42026c5568f17095a4faa520ca2916da2ce45fe81652d5220d44288f7314812ff68de80be96db0a1c5148b3909322db49558a6a975b4c8c3854b39817e0a1c5148515172e2c946288a9b0136046c8de8aadab8a58c47704a298a2628a438080bf050e0d1c3538bfc8a27) (ReplayFast.packedGroup 6 0x228491d8cfd0cf22f8c662846708d6320c69f92cb05c234925f1c46319fa19dc33a86c91a4a533c88942e78d4e35a467e82870d1e19ecb0b93a513ea0d14692816525ca2d4c450923b2daa596466283e50bce3fac93442e19fca2b2a143c2870d520b847968d5285c30a1c35482e1183619ec8bb8d551a8a228431c917b274a3f7468742e186ae30743478be3050e1aa416786790cee19d43398d45070e081c17382e120fa51ac8354ce380121c92143c2870d52338c7968cea99cb229c42888a910be1abc347867b0ce6167cb6d86c499c70a1c3548c1d19c618446724ce3983a0a1c354918b17e20d5c356868f0cf6581c36e88a729a2338a8c5c6a9183a0a1c33d91772312338c1a286391636187c0f693a50a5a332a6aacd55183945de8c482e7070d355634786e09a8f53444534d438d921534401422b87aa08ac2ee4d0b87e614221c3c67b0ce60e1a637d3dd1e7645ca143c287183a4f1c45388510d1e19ec358961898a700f401d85a2897300a401684b897c7502c92f4989a6764972143c28717c602fcad5828717c602fc00486a91a9230746a785d30b761a3c33d867318de44340f982e706190a1e1438c1d0d523534793925f1a850a1e3568c1d0d520a1c4c48d351a15262635489e313ca0d5c124894e850f307434791c7050d01f603e88a0850f18e435686a9050e26241ab8be093131aa44c38989183a1a3c9b682491616326430f852d26cd0a1e5f180bf10261a3c3548c1d1a8e314c6aa9177047618e4b6183a1050e22a4450885f10f616ec9409605183145de34786a9183a351c6298357280207cc6378c189aab0fe41ab8bfe98a7307435486a70d1e19ec122936d23164944173963102ca1b8445587851aaa0fe45938c53153a146c8bb809b06ba3bfa6aac6490d521a9c33b86750c5e182a6a3c6ad1a6a30725f1cf2d09ba3074354868f17c6351c6a7868f183a149ca05928c9aa3488c6a6d21b278d2f8e3548d49183a149cad48be29a8f1abc30885bb2a8d31be30895351275307635486a718de355433987130d4e30743924ce9874207cc2d14c6f8d521a9c6a886ad19d2307405f84dd0d1e19ec24b8527021622d49468d472c324f74447812f102e4992085c68f0ce620ac42884cb02161b1a60ec6a70d52353435386a918de3074ad78d5506ae354479388b510a252ec2da85bb290e351a637c6a90d4e3544ad78d550d5a2adc674867b13ea585c9d2936d02ca05ec1738d1116865c4441d92550f0e22e4b8d8cb1243a204cab3851b18de026c77f818d06ba3c22b8dc63d0a5e1c1ab88d6d52d5232c44098c6eadcf0facb5055af8d4e1aa467487012b57002498954bb8d521a9c6a8835919d1511ea0e8358a6c701f444752418d5a511c9d34c2799ca33d42dc8cec984752ecad54c218ce64eca60bc701001130362dd85b71aa1300625393a697e745fca8793b097c71a6c26e86ad26c52f461e983b296c303b41574a5b87be56ba4a8d2292e31253e2598bf2904f0c6c34b86c48967296c60684b3129e25449208bd118461ac426a88271802556cb73817902fa309c610971117c648d445a885106b24604a9c85b516c246a460b571194b63034920881317a1209e2598a5b181a49045e88511104e309c38c934f22d619cc295920117c5209e2598a5b181a49045e88c2309aa1444296916b22be155c4135241a482308ab50c63d26954d5631a934aa483125c52d8c0d0966135434a9355248230042588389182e188c3528ff51122492c8bf852d2912309a920c4d50d6210042598c21277a305c31186a5248212cc52d8c0d2dce309c26a86b1092e5a8445a923517c6529e1fc96c2a6ab296c60684b3103645ec9aa8c010a1a5b9caf48c27246a2f8c1fc84b4a6ab206c91d917f2de214b4a538be2a2df188404d916e94b74d545f18c2114b65c444204a5b94b63084238935517c62fcc269853f0a4e529ab8cc2a324e55c5e2328525236d4d5652d83e708ca14942598bf309a64d5429f8c17108a188c352881f10a23fd4611448b88ca149421a84010a6a134c8af91552386122a52dc53509662f4452d923b184613645f984e52e2e2f8c29291d51802143c8af571794b63084b88d17b26d6529eaa18c26a6d7149c93bc6b524ed4c8e0d3904e94b7296c5e84aed834e150252dcbf309a6125c420881b14b612c41be94a715d93096272916295db12cc31485450a82118c292851f17c630041fc932294b71a5461144b3984a12cc6068a5b184e149c5f994a726d5296e61293d50967296c259971094b712cc9898c2689671ad45f984b31a6a3002259c4b317a22fcc92e88a122f648d45f183f91152218c30e8649018e49a42318c210c6a196415093bf05462bb225ac0c724d246fc24083b28967296c5f986b51846308426a869b092e184436f88a7103e214425984b106b254e408d837d0b6a12d2b8ac6ad0e0d5c4e12181e0a9b71ab429194daa1bf031c32480ef01da437a413c49918461ab461096a1106a1f7c41356a18d2a207c42884b12a721b0c1be96a1182d209e413881317c55c460048bf2ae1f006c00f8180a94f069c52d489b8d2a184444d8358a56b082c95a476f8ede1e8ca53570d80ee02dab85c26f0ee54b16346810d09fa0602071c3d9006a00fc071908482bf03340af92c52be15c2685b8f77095a42aa820d041209e)))) (q (q (ReplayFast.packedGroup 6 0x493c213888f22f64e9c6ac44278d4e070c62a82870d5213541ac8db1084d3206428911098ef31540e186ad0d1e19ecb0c9173111e0e8440b934698ab070c35686a718aa1c2c946835719e245dc5fc4c5583860a1c3538c550b6a16e4a438cf098ab22d442888b710be070c356868f0d8a0c5c0e182870d4e19ec3398e7d0619283e91d9360821319ec08493a50212283c3538c55249e45dc6784c558212283c353924f18aa45dc63b4c558d4e070c507828709aa424c6d88d1e8213283c0e182870d4e042462a8c8117ae424c6034c8198aa04241ab81c30d5a1c2c45a8851141e1a9c347867b249e586463b8bad1a3131560e18a0f0d5a1a9c347867b17f20d5c38588b510a23202084c1c3141e1ab414386a70cf231541ab870b116e22cc42f919f021251440b28d47066608cc73e94009a8f070c1ab81090d5a1c2c50782870d4e19cc9fe8a0f0d4e258c9278c768213070c356870b116e217c50782870d4e042461e896318ee16e41d2887a8213070c356870b116a21446a381c3050e1ab438588b725aa4a240848a0f0b6a070c35486a7290e109a6a3ca0f03861ab4353868f0cf63206927961919e1315650786a7050e070ca038bf8941f0a1c9728c55141e0a1c0e18c81114e2284428917b251a253c356911098ab31546a381c30d5a1a3c33d918f20d6473a62acc551a8e493c8bb8ccc98ab351c0e186ad050e4cec44e92cf22ee3152967c1c30d5a497408588a69a8f0a1c0e18c810d5a1a3c33d92cf267622744a78bcb1a8e4972967cbed259e2f22640c6ad1901502e26e80bea80f30ac26a8db0a7fb22dc96a88b502124ca46ac864116bd4ceea76928ca49f4a348e3c8b518cb214490c81c3050e19ec3398c652db615b2888c68f0cf65862085c1c309aa125c085503f8c5a10a2640d2e5114245ec6404e7d83e6081c6328cf09b631ab49d3941d2a7133be450917b0d6a149c640c3570e1521861ab886098eb134ca034c3b832247b25a8c09b1e1d283e33c817f0a12182480349b981ae4aca430c70d0e1617a4a1c44558c12115414f483985420a6a2c3c4991cf911be0b6835710710bc61c4846f27610b866d8887483870bc417081c3050e1a9c67d86170d1e1b744b18cee85e3070c1708b5119a226d44dc824906ae2fda0e1c2f116a2161c1708d1d0c6a0a1c0e192e5114245ec404c6b52445161e1788b51141e327c1708d1d0c6a070c143868f06ae301490e89630542345c2db948e85e30b844048635050e070c33c82f107e64b94450917b0a124b2c2c386b5244605fc374c3571821161e37485869013161c33c82f125960b842938d3685e3161c1708527141e1a9c33c82f11012329a178ca0f050e0b843548679187632f463d886107f222a428492d502fe4a2461496c31a8624cc1ab82f0987730ec17081c3050e497445492d50c6a4a242db8a0f0cf231d4284945107fa53ac65b4c758386497417086b5114245ec911817f06ae258c4a74c3b941e070c170828718760fe497288a910be258cb618c75074216dc43d4a0f8b0e14c417041c38b0e2d4417086a71ac6348c3748d3d038614c466141c38d4e19e49658c81141a283c143867307f2142481f88b725aa4a249d885b50b6e071c6ae86410b5e16b41d691bb038657ca81fc635141a283c35a922304920d5c61746e98a4e0b822c3c6a70b0e1ba469e82e10e024442404c51d1005161e14392e505c2161c31a88a122f6444a374c6a716a21ba4691828729da20226d8c73725c920265a882e1251a258c68b46e985c2161c3748db1246a22cc39b85ce8dd30b842c38db10d4e0a1c37491c719011ba631a860f0712119c1f386e90ffe45ec404928d08863b146ae4db18c6a0a1c35486a70d1e19e43399113116e22d445992d5103e1cdc927880325964b946408ac907124a242da85b71aba190424b85ad096e24cc89d85510a9a40fc6d881892c5e3c42927c2870d4e4b9466151138d6a1c1a2c3c2e10e020a1c35486a70ce6444c43088a911424b548bd928d1aae493c63d8389251216d42c38cbd0c8216b4499871d2275161e8898b511a3a1a9c6b182e1050e0b3c33c8586a49f2d4468e91c78cf24b2a430c6a71ac6173e97282868b0f18f430b86cd0ace4b2c63d8ac307120f9c92e88a911424b544028fe922f64ec4944858708224a340da82170796173c04d950910c1462e91a8cbca22734dc17087010d4e444638d84e509a64592837c3eb269541ae0b289f496a30b84353906b20de33ec6b186350d6a14b47ee858d116e320443186a72222357433b8675299e2d447ca923ea2230a1c35386770cea54bca678b50a0df0b848378d358d6a34d2837c2e10cf633d431a906f06ae2fdc83ec9f502ca4e0a837c2e119ea18d48379351189541be34782e120d633d431a86770cea41bca678b20a0df1ad49fe506b85c20a1c353906f05c20a1c353907d198614bc83582e10d4e4a344b18d5ca0fb185c92792e5197a228431a917b1fb941be67d8c910c2e493a835c8b324961f7a7f5c6350e19355624c954c983b16dc4454be3ad0e4a22173cf9525110b8614386a7184235946b4860f05ce30c497288a910c62f8c5a982e112c6357c2db96b085e30a1c873911105e241ba4b1c6a912c52f8e3538c211ad20a1c6b292e51152218c354952f1abe258e4b1838685c31a9c6b4828725ca) (q (ReplayFast.packedGroup 6 0x5c6c9468ca71a6633961039400990313ecb4e83e507d6318c653862926f931f68bd923b093614b4b148fdc98cb0b146108d3f274a34148c48775166e0d1c69e86b5093614b450788a110b130869898c2126221c92610c6bb0c8e4c4c1629189048a1dd41aa86eb0dde3084186831521a60a5a610cd3717561aec59b81bd040e566469995651a59301e31d921697af1bbc9c586569383126c29686b526d1258e351811b05b91dd63ba91791a79200630e939e8eeb4db45d5869d0db608fc91b900702ca341437088a124764f544388d3e8e37550c65346a9868a5ad415f93af07c64c92353c86329e1199e0428024897319bc333866106ae121e847951d26861b7a23fc19b0116067a239c6bd0c823e1c10380c70d924f7414a81350b55100e052803300620bea1d5c47f2b4d0e9e96691f4872702949cd438583be08ae8f585b3045616ba18fc0a522e217f4a7e431d8de243a2143c4c924fe0e9c3ba8130838706cca34941a836f1c9490041b58cde13ea084c6b1074a18ec25c40a598420c7408486a719fe0a1c97288a910c602945918cf92a5e06da052c31d02121a9c67f828725ca228491d81b5189e19dc33a80a519aa533cb788c94814b093414380a502121a9c18e8cff03864b9445492d52c22229c428886310be06d46278617138226f416786770cea533c8ee94f7192a33e43188cf30cae19542b6893b054e11a418f92b484f71ac492441b792c633ca0dac1090d4e0c7467f8cf9050e185c05292e51152201443181b508e6197406a8800836b0a1c0e181090d4e0c7467f8cf925ca22a496a88a710a20294347861710c606d435886c50726121c2f4857d070a59240e38805138226f416787410f2e0eac32e88010542024c12a8b2310d609ec0db835b068a537c5fd43ab850e0424353831d19fe185c052868f038633e497288a925aa15f41c289c1114e214443182e1192a06d43198cf30d621b141c989bd090e1cd43cf86a90c9a1c740fc9173290e081c1d58f5120f506d6084831d050e070c3538cff0c2e218c052868f25aa15f41c296490d9627044de8567059e195c32a80dd0426100c43281b50f2e1d04243c6b109b61b0a170c63705c10ec61ea83b0849f142c1f9871b0862121c11241b58426093c0da81d0924f4a2496a889709ba4a5c333930e8e370fcc28584288b9f249c944431d814a04240e182870d4e0d6418e88910e6e173c9728c848b9f1a9c0e180a509aa1aa42e7871b09ca459c4b185d28b9f0a1c35381c3021202941ac88910e6e2f5c35884d50d1e173c4b188131ac2331c31983a509712f5e9728d66863b029414381c30d1e0c724dcc8a124765bc2425c52b1aa91fee855857b20c102960e182870b82042405244b38d624d1a208c2052bb5044ea43894e82174ca442587fa8213042429881c302160a1c26a89b906ae12cc20882870386042c26a89b906ae12cc08481130cf2149c05f92cb0d4e2f5c63e44b38d5a12ca5ebc9b906ae042408986790386042c29380bf25960a1c3478c811872592c94e49b98212044c33c81c30216149c05f92cb0d5a0a1c353868f13722f5c0bf9451187a320461c4bd797ae32045e949b989aa06e49de8cbf2a6630aa208c1c302160424293849709aa1ab4143868f0c320e2498784b10b8e1724410881b10464b54402917b102e22649d892232db2398401585e7063e10444dc84088ff716e443d47f9a41e49a2382c4d5037113361ab935a83730e2492e935926f5044e08981090a5a0d5c0dc44b3a98a54e20dcc1c303720a1c30b86ad0d1e4b949ad88a70c7218d442891111a2906e60dc84b2897316e4a9544b38d4e070c089810b0cf60d5c3828d1905770e1c8b993dd062e0e8409794b4822706e408986a7180e585c1a28b2f050e45dc68c8c6510ee54bc68f41b98a5a0422089c1090a5a1a3c08986e1114e042c0e186ad10a2319488884b282271a3c14381c30216320430b81090d5a1b342b382cf0ce64db437088a9114e1ebc40f882b10a2319426a8531092e5b641ac8e61110a171c2e48317063e47b409784cd19ca472c25c84b102260e042bd83a70ff61fe415d8735037231545954ce5a2222a7a640c6170b824b9463bc6350d5a22a445388a110c621448bd86570d8a0d6c7934927a5a24972382d1c724bd0b862e096f8821731dc0e18109050e1aa4347867b02163204382835705c24e944b192e517ea253c2e08ce485c31c1430b892708c65a3c2e082e10ca9249e32480c70c2e49a422c83a108aa249ca438cf10b7254d443d4cf18a5a3332640c10b050e31dc30b81c302121ab4347867919024a749ad81650c6a5144b474c818216070c143867b19024e9436484631c722fd2640c109190214b45f64c8182160a1c0e18109243a0a84a71968e884f521c548410b821631dc084867b274a109c1ab853117b5109e143861703861ab4347842698ef04243538c770a62324a63bc6a703860424143867b18ee14b46694c77a74a1b245fc846306ae38e467b4427a5ca4d6c36e88a70c7a3204646410b821214c42968c868213070c35682870d1e04242138617021631dc9729367114e18e431e8851102644446464c778386109c143861728c6109c14392e5114245ec946870112c6535262ac25f01aa096a1c9c5c9042a5842085c1c30d5a109c143810b0725109e63b81c30d4e) (ReplayFast.packedGroup 6 0x2fc6704c6387ba4aba2d1d28d247a168a614c0bf0659306630f960697c7069c0c549a5a0aa456429d916a92af2e546798b2319f25594675433da12e0cf23f8c5f50fe1254e6c78dcf0312386a435c0bf13492006a0586c68f6b126ca2246458c3a1a442dd953f261118be8aa8f4b0876451a2c9c47d08b1139e7a2844122850f6e8ad914d08763d3a1d5c05d00b2139a1cdc3e728b10e5631e9714870718fc35c8f8686ef016402e84ea863b49a474596c2855318443488c772c0d09e6321820706ee483212cd5e923765802127c31d226506e6293852d1a0506c60bf9316822f26444c7802480931914631804902fe0b2c124811728a21a2c9d241178a62263a024c645185a012463d409781362bba024c24f185601245fa850b17a6297429a8645185a025c052853118521ad434d861d12ae254c26a925d037222a44538c19100a1ebc40f8851239627fc7fa86c70d86045c1be83830c4e16d410e8aef0b26026c0e3825f04b217c420780dd256502be052835105f1025e1278c2b0092142c5e98a5d16c62004453881f17ea046c8e58c288093191461680490a622f92024c24f0f762fd452e8049216a2d8a024c7bb12b22554af491bb02fa200c343867f0d161b5c02481df0726025c3138350812f077c40184a30d0e19e4af48959012e0f6c1ca94b080932fd43dd8a5d12b22554af491bb02fa200c34383f90dae3064024809715de33c49418cf4812f08f40f040499856306430b82cf17ea29740d8869b0d0e19fc345804917a6580c3178389049a076c838839304e209e45f190a91e1e086c43580970f2e1ed415440498bf617d423e83ab08ae0124057424f92b219146168cbd0a1a57a42988be507f21eec5fa817d0736520c1278c191a0a0e743148cf09a0b2bbc52e906519eb2f4cb188b5187122d42678c39d126611f4b64945308b1093e286948325fe128c33c95e90c460f6c127839588fa5b241ca9453009d0e6e52e8bf516c6571408d839b078a54541a6439b97ea3064678839d12660e6c23e968499e341945e98ce987123e6a65ec645185a31ee2938c0e8c8b599c3228c0f0d7658342928be48c8b599c3808cbd18f6191265ed6670a4a303c35d87010e2631ee0048bf498c730b45058a090491191638987150cfe17fc322850902fe2f92608c43f26692efe1af90e6975718ac37f46698cd214d427286690a6a3cb46b2852727c21c8c8b24b4da1d63e2c25690fc961322cc561d19f140b0d5ca5f438583b60e12334c32d0cd22b0a501c639046a18848c34669940630a45848d1d02da318c33487d924aa1ec2334c35706660cc42f4866f0cd2488c7b888b2940746f4561816523122eac6b28b091a3a28145018c111ac645e41a38b4d177e33a465e852f19e220ec3c38cf52b8a046c0c7809b18f61444a2f4cf196123474b6a8cf499d346f40bb8245243a500410081fd24c20abc0789268982330444384ca78d464fd2584ca0514060924584850d1ac6142c63d861d27261b7c450917b18c6329c2a686c92315329e584850d1ac630a4631850b18f618749c98cf50dae0d5c36e90e71aae0d441a794870c8608ec2da828d17c6352a631ccf52b563592584cb091aca318c28285032ab61eec2fc83ff19ea19e42518c7b197a14c491a88b30e6e49746b186ff194e2d345618cdd813602c478e4ca799ea0d2c5618bbf0256517a631cb091aca05fc61483572bd2280c502817d23762ba45848d650486318c10094011aae0edc65e83a50a624452631d4eb08e6521a584c7011612318c2ff871498c71c042808cf50cfe00243894bab8e021aec5d54c11a4aa22ac9c986e0975735943898b09801233d23f4c49b2d651dd61f7901086f7207c951432d8fd23cb41968d0506f634f43ba8b09166f1c8c9834b09865a34143ba83f306f634f428793e69557497c91e88108fab1f043ea47759a6e3cb469f863518c62aac3ba8c1117562cdc11a8b0897573cb43918d3f0eea30441bd8d3d24d62eac66e8c0785661a8c3e849dd8d6e301a1bdc37b0db64f524edc0b5089121f636b90a30a111fa63ba8f3518211f4624b86b508bd1b9624c935e865b1b9469f832d24aa1dd46088aab0f630d5c29686b5093605b427d962b1dd11c6e0b6937e86eb159c1ba46e5865a49543ba8c1119ba2aac0b696d50e35104e37283348817104c2f0840a8e9715c42b785d886f734dc69f87751822184431a837b166e1ba611a83570fa21ba433194548dd3488c32f87d08a275b0c674940086f7184469f8ca7114245ec45488630c6a1dd4608823b06ae497c94d8d32865b0cb469b88b910fa1f643ba8c111e5a34fc31a835724be0cbc69982330bc64a6a196cf2f065a1dd4374432d8eea30441598bab0562198c69b88ab19e234fc36a86bb28c234f4196874b0c2a183c59b8d2d02c64dc2196c77518220acc5d589dd13b608d41968b370c8e144c1a5920d2c360dec7f8474b99e234fc4558d370cc6518469e8775182219b436886470f622cdc90683e50e9618dc38d47b19a6e1dd460887e90f621f647ea8aaa99e319a469b88b92449329e9e38cdc8b6718649b745afa4aa22e441d929f10c10dde2d985af06ee53a2640d1ef0155319639186fc98431ad43854775a3121dd46328355058a308469f93a51a0a276c86b91bd02ca091436c86b5093614b464092551172))) (q (ReplayFast.packedGroup 6 0x479c1dc80410096396c0a2802905ae51fc08e8df10002001c69b8741005e1e5c6c0825503a1483e0258e5b02224784713947f032e37c28f3c0d101b6368c0ca8e0a9d2b34649248e949d33368c1458e349d2b346474b83b90096396c0a2802910d200f401d80371d2a38d46d191e707a60f5474c8e9f05161b0472486530cd1479e0148d191d2e0ee40258e5b028a21a401e91e687730ee41de91e6a41b0334af84f4b80f2035404e4d199a32382c07792d120d534660258e5b06ba3a1a0f5c8910d85012e0258e4903d64ad21d8c6192a1507ae1d880ef25d1012e1d880f103d6012c9748e0a8097012c1d881891b021d4474d41eb809607ac6c087a1ae1639ca0f5c3b103d64afc7a58d191b4601dc3d0809c9a333d2c1d88d191d3e012c94e8e27042e064c705814323ea0a2c9068e349e97012c06980cb1c16064c6d14dd7a49e375a3d0c24d21a5012e3d092831c1607ac95f8df1241e36040c380f707621d8c2fe8603023a012c0a3965f1d3210041ee94651e96031c23047a183d64afc6f8920f1b02061c3d092cf1c911e8606a87a12bcd4b3e9418e0b059e057494252839be2483c6c083b103d64afca2b824d0f42434c724520f9be203dc90783b103d61d8c97b8e0b29ae050c08e82cf1e7a389c94192cf042e346474f52f7876203ac974d4a525a3153c74d52cf9be203dc0f587631c16535c0a1811d059e39cc9678e4904de46f41a652cf9c16050c6f8802901b21d143ac92cf2be2368a967c0291c16050c06c87450f1a535c01783b102221a1c34485750ae600fc0418025021e054c74e81a90a6a14e474c92bb87ba13ba95ace0b06be3a1a957ce9b1d43154475047a18ade15d41268255289a389a1d8c7a107624a8e2fe8605053d1e861d88e3524924a743d092a31c16050c713820b24194a7694e8f3ca5470ec4ab952499d2e037406880d71c92368c6c091c71ce50ec63d08e97076203740688e490516368a3d0c3b90f410ec61d883011bae04ec907802910d21dc4ae043b18ade15d492487710eb64a8c724828b1b465c3405d8d81086a10eca0c8e951c4e0ec410b8e9ea54715bc1098e2705fe4a761718e7283d71db492481eaa50715c42b983b90f42346474f83c107663a523d0c56f0ae24cdc3ce41eb9c6a1e8433e85fd0ade15d438b8ea12b4a3a7c10881f50366389c11481eb02c61c72927c5710ae6130c2638e9917a23a52924c3012b82375a90bc03b04221d02907c03b007238d41808dd69d1707cc18b8e8aa41b00ec71395b703664cba900c5b91d3d47d61dc83c123cf3d2c74a51e18d1219dc79782f9289d473ead28e9f0d823a642ab8ea0a38f020c055518f86c2382a3f5c7eb24bd367606680d91b39462e31a8639168d461e2dc85b70cd145de9c795f0a2e3100c49c5147806215d42b9808b01fe00928a1c1891ae943ae8758e0ca26744cc1e683cb1d5d44cea168ebea22b15bc2b9959aa22305748fc50eb9c06166c70c50e98de20d52869c22d0ba1431e172958ca16b3b5c750857b1c6142a60bb817b2471428e9e490c7297d425e1f09070a127053cabc4d1984623462838c22f0e953c3e2b785751e1d41aea52958ea02b565c6e750119ae6381412a8e009fe307ac17182809f37002466a4f71883e0e627a5c5710ae60eca738ccf30b7233f2699d6870af9168631986371975138e7518e95080e360a0e4ce711a6615bc2d0800919d63d2c6998e710b421c740b1800909c6072418b85710c1e1a4c1df8cf30c661abca724f4b9a6639c42d0800919f939c63918e709cfb479c7644e718ade15c42e98d3309c63b5a0e4c56f0ae2174c0e44cf59c62395412a8d8e905f38c473882d71b9d1f3e31995488f9315bc2b9965c876315c42b983b0839334cc0e485a1a6ba138e2b88ff0877f0a8c59141c999ea1c8c0048b230e4600242b88d331cfa3d2c7b88f9b1cda3afc0a68e2f042a14d40e781c92022357c19086332a5e1f243e788770f3e20bc90c81f509c60efc2d050118ae21c8c0048cf30e4600246998e7d19ea19dc7b8867d0d1215bc2b8952f10ee486449d895703e647827b8c56f001233aa7a5c72319ea34cc2fe86030ade13442ab855320223d2c22e90151ee232cc75a8ed1087e36ba80ac5fd0c0611742b88f9b1d6a3b446d7843f19762c54662869305d140462b88d6520223e6cabf50119ee255fa7f8cf711f3717042db8d5e9ee315bc2b896711aa53d463298e548b1f16dc2c74ee9992a14ac66a4cf582c639f495d871d19ea55e407e80311ce23ba47a88e1b06ba3a427a8c191032a4bdc1378e8299eb1a2433b82fb0ade15c476b8e311ce2373c16b8cf49cfb15bc73e867d0d120bfc1864e7d8cfa1a2433b8e7d2bb93d2e33e868905160c3279ad5e51c1139f673e8f2f8ade15d41358f0f844e07aa73ece7d1dd355ac2fe86052af2065414d4e8b8cfa1a241864e7d8cfa1a242b7871d02c647ac1864d659c32578c7024d33ab4a34cc6b187229a6715bc6a785711a66356a6b1c00919f1355e2ab92e89a970acc3508235039e4bcc97182d89a8f38b42bd8e9a9a7f180c2b785f70ae60f5c69ec42f073934de08295d69a6719a42dc8ed698ef31dc1964d2da02a23ca68ed3cb19f134661ef874a9a0b2b2c5e1811b19f933d65e18bb70b722ef265ecbc5159a046c67f4c7b95822b2c2dd8ac698ef) (q (ReplayFast.packedGroup 6 0x36a40258df6967f56042b28e29098a0c046e940e39aea56046bd40ab800215bc2b985f70156180c69e40ab8116000469f80ab01b63ac2055c0e301563b223cdca91074a29e2055c56f000202ac4998ea7007a37240148ebb1a7e3ac459f808b0446568c6ef94c1291a1e6c1088e69060238ea59fc001015615bc499808b167e37e40c18dc8967f0bfc59f40ab9af251c46bc812d01560b9473d426180823462055cdb501161f240008d3f01c644cc6fc8eb11d9239a473d8261043a0bbc0558e2d010600ac6d5803722ed36d60968d799c1a00026b9c0d901a635e26b2c03d007638da59fcddf1d4d1f260a581491cc51e6606d95ea87333afcaf68eaa84c356cc73e866881170004745808b0732098470680e10cfa17f40d785590e2e180c2b785f70ae61c740b194531a7909860458e8b04c200023b3c6f10e491d362b88e1f1c4e461c2e08bb8873300041cc8e8b011636ac130c5510e99038e3e4800081170e64000856f0ae6365cb2e95bd1c323a547008217005600fc01a8e0f0796022cabe8e1101c6381474b80dd04c21e647208dd101fa48e404190110602380c3b3941a84c3012c6f2874f1c2615bc2b995c9073a35cc200807904c1038e2b98e0f01c6035c6b9856f2b92384a0a0c357129d038e74a828b0116380c01d8e191c1e0f2c70082170056038c3a187a71c06386410b856f126643aca1540e3aafa38440a095de8117386470783cb1b6a3a646b980d7167e022c0a281471c0e038c708408b9d2a38041458e030076386410b802b006a15bc2b98741257e022c6f28e9b2cbd022e1458e03007e15d42b9808b1a6e00946e880f329952cfe74c8e191d2a18142b785f70ae23594808827f167e461c5a34e9b88020e7274cd62f084a384a74bce071c321b0474b4e959c323a5470395bd2afa38443608e971e5e382274bcd650cd13a5679e82e31c113a2e000957d0ade24cc7568ec3097e3b52713c5712b8e387a6fdcd3106590e660008571073210d48fd88c307ae389a3a6d4a11185116e307947887331d341cc80012b7a15bc2b980012cba02d42fe86031c6a116c755856f0ae237ea1ccc74d016a00042fe86030ade15c41d083990f9256f422d8eb51bf72a046fd8a7e8ebb1e9c3ae439987421d3405a85fd0c06118c22d8399000215bc2b9965d0ae22a042b78a7f1c3237ee2dc8a848733180c1d085fd016a118c22d874d000237ec1cc957d1d8e12fc75d439981ce19f42fe86030d0e15bc2b98e49084a0e640598163150e52842a885090e2229ec0e48e738f6a2a126fdc74d00020e8430185fd016a118c22d856f0ae60e74abe8a79080237ec26a8a849bf74cd46c34ddf9d7613146ef47ef892e12da3a6c74d00021fbcabe8e351bf6053c6ec4e5b9dae3d4475c4dfb800238d46fd8e731cb53a1e02c81ae9ce70004abe8e73030e361c25f8d8a9ce70004abe8dcb097e371a72dcd83030e370a71ac56f126537ee6f980012afa37dc25f8dfa8fdf02d400085fd0c0615c469f87ef08ba47ea3f7c74d0fdd383603788c28fdf000469f8e0d0ade15cc71a957d2b9237e43f784011c151fbe7398ea31d4a396c8c687ee9ce73ac4148875f10321fbc75d4e5b81a250d271ac56f0ae657247634e0d9a7e15c421a91fb1c4d34fe2b7857307ae3dc23a6ce0d0e9a0bfc00085fd0c0602d4042805308ba15c400091fb2afa37623a6c0011c6a34fc46145558aaa1d3264bc527192d38d605a80010bfa180c88a845d1c69389e7138eb308763aa271ac0012afa15c48fd8d338322376234cc6990c2e34ca6ecd3991c6a12fc2618dd89c6b3a942638ddc9c1b02d400085fd0c0615c470b8e3508ba47ec706957d097e3842724c56f0ae6021421293892bfd0bfe020810505fd38d688a8e12824f03fc461806f024d389e21f84411d45382e2b980010ade0e726f8c7570139375eaaa81749b8300fc9d14db9841e0c826d1c27f06a93606210851c9a3303f491c47a18bee19dc86386f88ecf0b3c8d3466788423cc21dcd5cb23a507460ab8752809700fc8a3400782b64aea000ce9d1bae00040a78dc08003012c72d81d11c92463c95780011b02039c83540018096001c00081871be2062470581d58cfa1a24ab641d1800e00040e88d810312382c74d80ed1d4241aa0e8c04b1cb600bc07481d51d1638d4021822103a255e48f381511d2e01cc96894a083ab001c00087a129ad074607481d10096396c08891e11c4e0b5c003814500523a1cabc81d510d21f2c190835d1c1605448e781ae83ab15c48fa83b91d3e51dc74b41d1807600dc74c40078096396c0888219042a39248f08e268003012cabc8d191d2e012c72d8145022200a434485710cee0ee474a87cb0ece479c0008da3006e1d043cb81d11c4e0bec16b811d000e075452283212b4a480217fc5750ae600bc33341d19a323a5c8f380290772012c72d81450002368c01b8741257e3a543b38041022217f4302856f0aea15cc01991e103a20b3c08e80f3000603dc0128df1010a360404e824d23d60a620e8c04b0222478472480371cb60514014856f0aea567c0f78e9f049a36e2000cd191d2e479c74a8767077201040258e5b028a00a42b78575241e39240008e27006634dc6f880f7023a0b3c17f959f03de39cc71a8e9f049a09cc90b8d81257e3d2a000ce950ece483c7248d191d2e) (ReplayFast.packedGroup 6 0x9c01b95c2836f504405282ea82bf30a454640c994be032452b81b714c6149c0528a3702be294a0dbca5d14be0324339825314a2294c1308a590d4a06da130c0c9014a28dc52b868f0cee19d42e09279124e287ca678a4e84a7294c0528a370636032452b868f2816094c52c86a527a9094e30785c12d825aea111c5b72a15057e356831b1cc2223c8bd8817251a4d1c762894e8193297c06486ad014a28dc18d867b0cf2057c5308a5309aa3984447917b102e48d452892ff14aa14b493f928d025e4f744a7415f94be029451b831b235e294a064ca5314c60024339871281571474685851680eb152c0d7404d80020df480a4047805e15d42b98dc08017034c066804d1c9a35ac0058d6f0446360c2638d8a8017034c02680ab1c9a049c6c680cd1ad60a2c6bb82231b06166c023803f1a6e002a023c0010ade15c401989e30af635d2005c00b0062098402680d3019a03046b5400b81a601346b880ab019a35ac1458d771c9a049c6c682231b06166c01f80010ade15c46be8f2f1aea15ec00589e32ba1002e02680d3015603346b5828b1aee35d40d980011c9a049c6c68d6d01ee060c1118d8306da011c016807500161cc43fe877b28fa05d42958d8a809b02ac06d804d0f32471c73b404d8aea02ac2b79419019a0004093815f1b5e36642bd8ebd1b4a0f7c0268da904a60e641808d9f01921b041d28cae873336a46d284c51b25094e0af92a2819336a46d7856f0ae2367c3608d44809b03340af8ebd1b4a000405581271b5e15d42b794191b3215ec01780c90ae20f7402683991b36166c4f28252809b0f741ef8001019a057c75e8da506da02ac0938daf0aea15bca0c8d99005e0324020815500e608846cd859b009a1fd481e8401091901360d9804d2bf90f7e0af8ebd0bfa180c23043998086094e842957884471144111415f82be19f417f80ab0d120a2c18a42238ae215cc270415f810600fc0179239034604dc0cd412787be41c2071c7a5026102ae06c80db1b3a35cc725808303ee393a045c0d329664fbc40a404b81ee47da000c0012afa00042b785732cba0004055856f0ae65724045812701c6057c10b804b0412086c1118de12b063cbc8a18db6844718142b785f70aea38847f88f3c82bf049c071804b000202ac88a808b181637340af8f3d05c639fa0afc04d011600042b28e2f04260c047298de3051657046d7877102be1d6c6fe970d1c923632093c0e3009600042b795811266159418081270732085c59f41279d7e085c71540e38096000405591152266022c2b78573024e3abc07195c902b2361ca388df704a6053c6ee40e3824e346475280e30116000405591151d5e036c75f856f0ae6088c6e38029291a1e341ce8425107e361a071c0010ade24cc02583170b9a038c0938d870116000405591151d5e036c89987c91c161004461847b1bee094c40a8ddd0e9e1d140a7822288f7000405591152266049c2e68d8700960c5c07187c91c16100404581a32b3a3abc06d806f28e2088c458874103124afc3b1809f0146000c126811d059e43a46dd41279a56049a23ac741257e2052093c0010ade15cc74d80010156445404587470156000488a91330096049c68c84750f92022c0a58317181a34f4071884b0e82015495f8819102a11ec6e183e31be511ee88a8d5d2b0205644618d3f28e201ac038847b0876379c6ca86531bd60abc145824d295a37a26aecdc50872372a425c7c90116052c18b80e300aa20644254d3dab9a0002606c0ab00024454899804b1a321f24045814b0ade15cc01480550e8a20643c6883f2b92212e00091151b0a360cb0f8d8a907f022c0c481a888eb1f24045814b062e000488a80350ade15cc461839d00ba01bc2128e4d01c61d0402a92bf103211d47518d85102a34fc6fa818904ae369c2628d371bb520560c2963681c700a4015802701c635b23e4cd65060256d20ccc18303311d1e06487991c9a020caff4127800215bc499808b000202ac88a8eb501b6302c0a591331d5600f42e68d8d004e049c71945cd80025734055404b800202ac2b785730e8e012c2e695c91b19066607b81988b9b000405587470096022c3e49115226615bc2b9839d126610042128d831b0e36146bd803d0d8214f406d832d0a22142c40a814f1ada00a42e648159b06361c2628d6e8e8f19f434487470436087410b8e3f1c46524c8f047479cda086410a8e531c5e424c8f0404b81161f2400080ab222a44cc02581270116034c000856f0ae6230c1ce893300d601c42008eab007a46acabf824d055d049e0458001031206146e681271bf9012e045800100961d1c0c481851b7a049c6f64747800202ac88a804b1cbe34ac04580d3004e1f248998e351cba00f4a4688150ade15cc461839d00d601c420091ab08f6093415182af1c7d012e695808b01a6009c3e4800101564454899856f0ae634f43a38dc711860e74499806f08023a94a38948d1bee1d3c0c2804a8e8f022c0698027000215bc3608de1030a24cc19691150ade15cc461839d00de1004288850b1a7e173401e95b5029e370a2e6c56f0ae201543a38819107e11ec23a864f181a173468b8d5d2a6e212a606cc0d0b6e1a6c4258d0e9a7f3714a388df49a7b022c0c48de09a57022c00080ab222a34aa68cce35000102ae00095bd0155012e04f825700f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcae34980770d5a018c030805f00ca004416683570e1622d442886c50ada16d423d424f91a211444d4861900c6018402f8065002201dc4d083e9049e251c8c491bd06920d1c0b288ff124a31f49a5809b039e1ea42f4825e849f268446883e900ee05b427b925511724e9c4d7400d80c6018402f80650022114403b86cd049e003419586ad0d2a12dc031806100be0194008824f00ee00341958451006200d42be8929138a046c1c487690bba3e7a2bec06300c2017c032801108a245fc41a881f0afa24ac08d91ca8afb018c030805f00ca00448bf8835103e20dc96a869507121864994857d0b0e16d408d9487125912de030805f00c6019446d88d71182159c1c4849922fe2fcc41a881f110a0b5425b432b88a227ac49889cf0d3e0e2424c917f106a207c25b800f8236239a006c36306960d1c007800d03021144030805f00c60194195883f138e24044a5849907d205b411a8357232520fe018802f006a0e247fd86f1006200bc01a8fa11e26061c7fe432b91ae23142d7917e849f20fc031806100be01940088451006200d428684ef1096093c4f588e712620e2408d8f9c849f1144018802f006a502c44d824f1f563e6476f86f10712026c1958900849f114401a811b049e24aa44dc451006a236c127c389049d212e03080650a1a13bc018803506c61bc49a6483f80c6018402f80650022018403284eb0ffa457a3e4c9bb0f921344031806100be019400880770e0200c401a871d26991ff601880351f5a12b489a47c98ffa018c030805f00ca00444dd8a0d0d2a1f2403b86ad006600d450393a71b6222d44f788510c4e5bf436147c98f9224523fec06100ca28344dd8401005e1ff4277940b0a3a3c5a3fec06300c2017c0328011137600c401780350ffa3b8c2568f108ffb018c030805f00ca00443fe802f1e391ff60178f19005e152479147c9813623b23d2c92b0b8224ba3ccd195235a0e523bdc24519c91dc629483948ed3272c2e089c48eb7159c9634747a44e4c52398c1a7244e5bc2389cf4909e91bb634d86111aa91b767b08ef11fbd175e0b692aa8b9b00c401780331dc209547b5407780c2017c031806500ee3cb44df8a130022173436e82cf0bae0c5c37691af14311bb6006926b11e6246438996e10dda33744bc471391e6284c4df806100be01944ef84ef281606bc99146eda4d624644798961005e003c00696e10a1a25e44eb8181013605b477646dd8b9a018c030805f00ca3cb40088a1312720c9c18d90e08ceb3b747ae81851ea917660a48f7c8baf24e415e91708b9b3cb44df800921310a2e063828a8b1f0d441b1448d8d5e16ec94b447ba90e26aa166c3170636249415e840280ef3cb403b42bb86920caa14dc88f09561e4203bd189058a284c4df8077068a0d1c201891914320c5c8c893f080ef284c4df80610062018c0328939064e34b418d84eb27f1004e03b80cb1be25c32008cf2d059a01cc00889bf057600441668073002614b44d04117818e192414d82950c12081c18e4013818e004ca53811707650aee15d8011059a01cc298897e8577004416680731e5a26fa085c69f261d004616680730022042c0098f2d08f625e4296853112d2259ca5382bb076511ee16680730216004c796847b29d60ebc2ec85d7091a163c2e68531131616dc4c745cd941216dc4fe458f8b1e266c4fe89d70a4a0e944ef850b2291163e34f802f006a149c2988981130a262c4c783f30a1618e421886290c5a265447e96ed291e095478f448d93e614c44c3447b859a01cc00980c707de11ea15dc5dd290d088e96493c882170b3403980110026042c2988675006600d42ed82230b2218944b3410b806600d479689790c4a476c2c88a130bb619ec15d4011859a01cc00996212c46042c2c78011018e0fe423dc31d022f081c2e6401180260ebca75840100623cb4008899b13fa0e942468a090dda119c7d184ad09d644f2008c4510022004c298898b132a045c34d847b24ba229c83982b1274a0d5c4a1458f9e5a163c2ec89d70a6226022ecc52d0a56266a2c7c4511e5a163c50c8223290e16d4509889b1411163e06384510a5a274434d8223290e081c2da829513960a847bc4223802600cc01a831d0bf2176c2c8410b859a01cc0098f2d0dba0ecc11185d902161924063876905360a8429689c5139218e42c789ca8bb30b3403986dd00260ecca53810b9e5a0b3403986dd044614c44c38389131600d408584bf09d6264c2ec85b92261042e08589928447004c1d989fd13e20e2411189d7294e266c1d286ed9336100401a848d1412119c89642238d3e18641c483e90a56266c063845908c6088c50446dd802619d610394eb018e1736a00829504760aba2b2c98906b113861c4919688f7184436e44518d4a5b3a1b1c0a5057a2db2195c23b0c565622166cf2d007e0114166832b133e0e648df432b808a45cc79682cd140215a4021803f008218ec14a830b033e0b2c15083170346149429589e113b205fc4b286d10732270c24b83df259614044be850d1436187434d86df1152229c4568fe90dda1cf4195836287bf010c020868b0cfe0c521ccc043007e18242ff829e859b01148b98043007e01041668295033e0b2c15081a30a622634296898302fe25141ab87ea859b0114021803f051719243b4829e84c305dc16689f484a7) (ReplayFast.packedGroup 6 0x1a6c6aa49018c3653e2342d58b0001012e0c1804a836f1a140db456d88ce15b247fc6d92de9082e34a89fe8387082c0e145878d3e161a22ac64908a923f630c970085e3186417848fb8c325a0a435c69310d502461fd80908203082c08048f98a224192479c0cb2e190bde05282f685fb029417e42f9814a0be2476c0a526790e4634f839091cf1b4483c48db8d26448a46bc50b202d234631396de918b1a4c813446d8c6e11b2461d40b2cf9230635092aa91631a5c93c489f8c2a547a0f2c6cf03c912a62548e6a91371ab4aab486b8d5a573a42ece3d0001192ea37853b0c9509b613687728b9b101c2e6485786920f12425c6a3281120561a383c4901b1314083443b9fa210ec7e94277a596556c1f99357254a0f441e991e50856157431682768ffb45fca87928885f7029417d47d9800235fc2038e888f9300348fe926e81cb10c421783d701ca12423d9c00d14b51e962a4871e88eb009c23a404b819a012a109c21302011da62ce880d088516ae00685d50b551cfe063864910b91c4e35686b31a2d1786348869b19a1173eaad962e8b9b034c40a41b782b606da2c8c5311b61163e30786b109b254822bec6b109b254e22b6c3e70c6e110a25bc471262a147c91d88412c5912ae67581cf0d42186c159823509564f2495c884d10ae46e43d9833504be061c54c44ab99d616d4a438e7084471a8411a822325b20d6c851447b840e500413c44519f2206247834403803a00840c040c5818a40ec1ad9024818b0d848664091848e0314048436388e2119c5ef432b8fb24a7c92a88ad09f20b562f086e2859b445c7848407221d0aee34d93012cb10a6e24d84f8849f1bdc315834c80ef1aec2fa871080cb1a849dc4063839e1cfca5f4061830e3fb202fcf272436518201ad17d0e1900ce31a865680630914a66402f8c6a48fa007c2a124390036017824d00ee003400786910d5a1b6c380806100be00c401a806300ca4c8445388a110a245ec00893a7251a4f942be85b50d8a1b0c1ad82cd09a21c741579708805f00340078077005e093c15485b50b7600ca127c02f121100cea438904805f093c006800f00c6019401780330c5a189c4b789e70bba173c2dc857c806700bc03b8701001a1b6c38e824f001e1a4435686cd00c2017c03180650066279c2ee92e5114245ec0089487251a27da019c061006200cc01a80630b224e142da8327125e0c6c7c186c51cde434483482d5053500be03b800d001e018402f806300ca18d4308802e849f003c0068077006600d447f89af055216d42e0889f135100be00881ec801f19a403b800d136a1a6c007890f264222848bd806100be018c03286352a9216d4a438011251a27ea007c00d136a1a6c33486110dbe0034334861100ee18d411d806100be018c03288a91142218c8bd8011251a4a6c4fd400d80ee00bc019800d001e093c369832b136a25c4487847b047655740b182bb139e0d2ca6788e712b61264498899302da0d5c159852f0e250cae006800f049e0d8c201845106560aec47f89010956003c48444ab80ee018402f806300ca0044600432b849e1144006800f06c6100c195831b00c60184193803100ca252c4a389550bba23142e0811b1f010cae03b85e5065626a2201c45100ee00bc019892b11f2248411d862d04fe0aec49782a10806247a1b1c24f08a2003c1b18347069623ec2e68900849f003c0068077005e00cc01a8a0d12ea245411d955d0c5a09fc50382a1049e24d49c2834513de257c201c35729c5093e03b87010e3a2834030805f00c60194167831b064e0044870400f80ee003c50689bb049a093c4af85e50b1e24d2127c077001e28344dd806100be00d40318065048a093c49a82bf0022100c18b84b70ada12ac89d44b780ee1c0438e44ab895612da2b6ca0d13760184018806509d613547d544b78d5a1a5425686c7111e283c80389d0849f003c12682cf2d7d003e00684b7001e018c030824f059e0c9c0e780330ada0c6c831456d80660c6c83486f120cd003e12781cf006200cc4da800f11ce046c7b6424f80ee018402f806300ca093c4da897112620d8c1a388e712b60d5c23d89cf02da21bc3ec925500224ed223dc629005e00d423d424f849e0d8c490856d2312247a2b6c0770d5a018402f806300ca0d5c008870b1166467c4378165236224a40b688c0849f1a4c03b86ad00c2017c03180650ed224841a3893f06ae004415e870b080622d418b88510d8a15b4127476980c2017c03180650f921ff43b488c10f4a13bc43581af2816069caa5904e8f4b019402f806308a2093428885dd055e24bc3d282a321751da61a3807700c2017c031806500221da46d88954907f45ec3b847fd924a0d1c4a347c9849a58242e6c2bd08060c5c03b83570b991da6a0585110ff91736031806100be0194008869300ee1ab438595cf116a2144362856d0b6a15f6a4389f6896f1144006807700c2017c0318065135227ac4b586950d5a12dc4958363068e236c4a58011057a0d5c201870b062e22d445988bb10a2467c39e86c710de0d9c1b2940b030614442e644b788a227ac4d4806100c60b3c18d832708a2093402f8031005e00cc03188db02363b6c7b28255055e3dba23dc3f30a1e10c2127c5b5290e25b2007c9b5006200cc0078f66801b1f2400689b508a226a412789f9128e)) (q (ReplayFast.packedGroup 6 0x54fca454199828606620e0d65503823392678d4950ba10ece22c83f7076533962ba868c93cb010c110807293a327444f245d9967a176266ece571caa1a322e6cfed1dfa173485542f5844e08b417a465d844e08b417d465b87c213b22efc65d0bbe196a64bc6110d2248b2631cb0108ce2c421e7c045079e01ca4efc5c10b6e2d2212ac25513bd27be293851f154d27ae4f789ea98430f4c0aa84ec98271dacae04c0f8a6a304c6078ece982714d436a86d30e3d303e36b86d30a2d10b62fb8603085930366148cda981701240dc4b6d88ce2db2600d17329d64d5c011963c8ceb3bbc33a4bdf830a060c7724bcd8c560aba5dad1591e42101c89c4baf87b610fc21c8f409063085410c906080c3018477e44938a42136441896f087af0f5c2494b9789364cb4b784433a5fe14342194b6d968e22da47fc92f11fd2d1e3098863100a1024b528654968b1a8c9f44b43814a15c435e947a8f670d24919415d8abe156c0ae80ef0f652d0611d856f0c4e182a59fd3b524064fc2006c03f001907a6113826b055d06fe0df81e8967b051c0a5814d1eb52ab63658aac8b531a5c18d85a8966702949c043ad941e22841d64b278b5e1ec2592d4590ca6257a265d2a906ce04f40a584ca96374dac9d58c749617073c97992d727612bf6269936b0a4e466a575c50d262d2ba60b683350fb621c256dc52d22fd2aa681b8f9303063fe2546c5f70ded29ae0ca829494b71c04515852d1649295e2968a9a9457149c28f8b309433147c6044a1388fe0602506d02521b214f486a4a098c6a57d2503cf1d200a061c7d64a018082010c18549ff859606840cd80e100e527f6420854093f7026c30a823507d243b40b6864d906e20ec40287af253e103cb5c864d11cd27de0f0848893e74bec28a49f18906120403944618bf217d401f804508c127be293852d172d27ae5d7851f1745279e34f86a3176d2796a57915a93c711c42328a8293c32aa4535846714f9214e7828f8d031240ba032c06510a6465a4efc57b05990d8e1b193d7181d0d8e1b18bcd08d62f1a4ebcfed1ffe194c80644ab972a2c8c2558bfa93a314ec29c9152939f05b49c149c7a59a271a4e4ca3d01362b524e3cc97074e34222ebc11b0bad256e8cf924b02da4ab427a85f112b526e61d28b46871f029415f8347071d240e238941491af069c9bc42cd93922bac7968b4516821ab41668b430d2212e41ab845f16360ac46a8943f0c72271a166cb4113922bac5158f2d168a240c1ab89b916662c6c26a93a10bca2c9c56d850d04b20294af4801b139e14c458588d70c522bf41ce80b1059a553c89248d78a1a57a437b8cf111ae2bf4058954f0599273e2869120937328ac0d38f2d168a272457583571371272e7d8941122c527264e48b410d221a5c5a1931115b527264e48b408bdf1ad42f749c99e5a2d144e48b43120627041248b2693933cb45a29189068e2b6c18d91bd02ca05fc5938c7d111e398458d49c7ac322cf24e2c69b182526fe159832e9147150c45186e293770a8401a47318a5611ac39849b9a6f22c6a111c2b3044526d62db93c8897b1ac490c8851220e167425e86c290031a5440049af8d261fdc428857f0d8a071c18b82f69357184c238865c935312641f4838927622fcc4d088550a6e201c20449a187124c349d8499b903e4f8a142d18725ba0a124cad6ab116d101631a823505460d5cb02896b28b621cc202499380de4e1a4c7c61308e25ac24c6c61d29fe4c524c5c31d1313182449082012801261e293917b24ed2616159875a848f081c123498386ae488c8d093ec93032e445da86a319cd25fe17181e8861308f41844869804e035443449798d5a148c38347998a521e62405c569074a202a4bac4d50b211dbe91482e08cbf0fa49aa4589994e046c2c443ad8dc61b842ef865f24250836291896f0e161c3492a93d881c720dc41d929f11cd001615e82f6800708343b78759016e000c00280e2848f1904a1783ad018e0a7c12382431272009409b93dc92e3089c17b496f8a4622e461043318cde0cc24b6ca31149252fc52f496b846a18d41518d012cd925a679684f1086a14bcb3c475da1761bc484e41178d7a19047c3948722e6081c1d68117018e500422a845d047616aa399c03b0e6604020fad20d0eba07d24b3c0b1016600649e749558c2250349b5494386ae488c459919f0e6e1b8433190e48f0300ac01489428efb009c01683e90c265b744aa418f804e00a40b6877d0f02063a4b2c027005a0f9c3098467081925860d581ad00e5257e445923d2469256e33783348f031e0424c881f06451df63318661004e00a40b6818f1cce1df24aac4990645252e16e92e304bd251e4dc86e29287207c3e083230cde0b72495c62d0dae0fcc285941f125500360068c62927f00348544259801a0962239c00d08e524e60068ae8926b00348dd4931801a49d2497c00d21ad24b600691a892570034b824249801a092205ec00d017924a600691d0858700341614927801a4212492c00d2ae121e6006887892430034930491f801a491244ac00d1129246600691de804b00340124073801a01ca0e1c255038524564ee923d2b75243e31e86b50a4a1c1c8d697168dcb1b3c37245d78d42175a031c23500c509e635e82789213186481842e18c1e0b821d3c535074d04263498108920b) (q (ReplayFast.packedGroup 6 0x7c123c24713153a5e1d090ae9d2b126c2f6887095d305b457485e927053a2e15986970bdb1b442f647e982da1fa2744c49b2c2939f62dd895e97df30a45f74e778b76325a3f5ccd919122c943f54cdf99be31da738c0bf19b539be30886910c6a51849b388a9114e217c42885bb10f612fc3614cdf865a02fc66d832d19be02fc5f74cdf865a39bc05f8cde9cdf0cb4736c6110c6a1ac4735c691099939a624b9480897712ec556c69d1559399e365869b092e4e449e34e63857a0c52419c3eb106504a613081289cbf1a44aa293f29c571a8c7154e5da36a38226cccf911b3240ca72bd2ed2039394e0638e528b130acc2c493ec9cab0d245d5470d86ae56143864e538c9201cc9df4e4fa4aa22aca704e4d8d6a18d49c187071b06341a43ec52b19490b061ab946683b70d3c1a882c103b60bea112c6870cfa21f2086c085021a0892429d6eb0de2214a492c9c72215137e0cb84de90fb1a24492887c9c970ecc9344e3fa1720d6c86d4d4d9a9a48d26c1c6112819033e06790a693af360c4eb8d869bcb28046f2442d80020df4216449189b23242037c6891e1e0bf2033c06f00ce12424e8ce4b13a238fa725c9d1209d39267f0853920152ff65fe9087206a0d848504e3fa0b214dc824411d828e047271ec4d909a6312a5c9c4d317252efe5df909e809f47940274c7d98fa223a670cce10a5a33222cac6270b2903ae26c8a94810f03ac7988087084538ee24d83eb2aa106fe0de81bf2801380e4f08e029a7f18a48ab4b418c922d02654cca91a7d38de2698b9486230294a3d42c7858e0c42142c633050938d62698cfe9827304c3c4429984060a62362c6ad29ba1b12717c6350b19123e31a848f09f538b693280f518e938ae159905c930b1b444c24e2989a64732713c6352705388e112942709511e661d084b289bb13743cc4e2189b2134c67e4d3b995234ea374c61f0dd11fbe9a987ee9c33388470c85390a76453a710d04b20a214dc8224e1f80de5b3211ec23d004938668aa853d22bd384687e902d0a724412706c71f22d5382e82a91630a7245aa22fc69705660d5c22f40b19bf64d72044d45301623cc4044845c9c0f3ecc791818920b1380e4f18a709a7f31fc2328cc0895312a469f90209c031ab41ab82b32bde46026fec1612509166e8a6916d0b36420a69fc4a91a7e411a6fbd12906b643826fac0d901a63bea6cfc3d91b3d37ce01f804508b137c624c924292b70d5c89448a38c3a119445144b98a82069c54542d582ca260a106c4b906ae148c10685af116613cc39b82d491e7493437088a12476221e8bd88868eaf256c1ab88b30419095e12b875711e537a62ea91c3252613ba654cde9195211ac61f4ded8a2e10ba6f5d5150ba9160e308858329c137a62388ca880c301847bb4de7865a02fc621464b80fe192a6cdcd9b1eed148629092d293af061c4eb4de592720c3a325c0db0c9511ce23994868bb3050c2ec4ddf8d9e44ba5e6c22f17991e063518780880b184c20242778a1609da6bbc0e71aed25fe114897e836f19fc0db42878cde0a1a3e4ca010f912f5e3528bd688f71af423d4ddd8d2650ea3b4c63b0ed111d606984748c8b18cc3224ca99952119c63340cf819e44624cac3611329376e0cf9449020a0092226d45304d211326e9c34b28a52a3633b8a8c9ba303bc24842d79f660b5c8704d93818a364c853410d8da60d24086493f8c0617f422e410d821a0602346c6d9066e24fc3464a9b9fa23f642cd8fbc94fb29f454d8a890a4629ea54dc5210a522a9a53ecaaf14fa14bc54d42d785ae41d26e3d15b256e42fa2bfd2dd0afd296e52d8a2b1675342e685908b21960d7c8114dc58d7a59826d3cda70a5a14c453d4da7954e14ac5444c6998d2369a6e1d67f0a5a14c464f4a57a44a48a40194073855a0aac03949ef94ae27bc5574a5793de295a6e0cf8b205a060c7f94dbda00a3eb40c1905087f73c74802818520a104ce1fd81329b6f536432c4db58c1e18541664da7a88631b26bbd5b929912ebe6d3913e89cf35dc80e43db975e139c1ed4db186a20d3c13982fa8b2b07742ca4d9d81a203747994d6f9ade414a4efc9df059936161ee8d849b17035406b90b288a311448194d759b3a35d25efd2df17be362c7ac424f849e0d3a6d7c6110c2629d26d4c5470911369e2208f429b4b40247d881871e41367e1ee842a9b3b361c0c48d829b37062477e410d82c604326ccc1831fed364e80e835d211936360c38f069b17062477640cf8ca644aa001c0cf000535ce6b9902c9b0f3bf479286531e29360e6c18f7680ef01dc37b4d85932613b26c1cfb50ca63e9a6bfc26f03e134f63fd90c08dbb34f436e4d7ba5f237126bcc33f06a135de7bb81831fd935d682d901c84970afc1254d739e0606147f94d71a4c60d426b7cfaf03123c7a6b5cd6b203135b6a438ab09ad73be40c48f749acb17dc30184289abb0af417c4d4580e235126aac06b00ce13aa6a2c06d09d534fe1af90c884c709c41314d3da5ce3d5c0c28ee09a6f189caaf4d2d8bf24e32695c5f51f8107ae34b888303d531a62e085bb18d127864f089e308d62992558cab12b2109d613282749a330af417d4d0b9a160d6c1b090389a1742941ae901a9a13183c680c6932a6254e22d0c6350b412ece2fc8f8497632ecc2e08bb084a309440094ce58c22) (ReplayFast.packedGroup 6 0x133c32784690b7e39046ef8759047202da057c0e502ba0c3410786691982356c35b85690d9633e424b93c709aa399c45488a702120b4c158885f103e21446a78bc11116472c73085b502220c5c4f680ae841f083c5f5894f186207fc5fd420f841e104425e84db8c22251c3df8d24897b18444a38d1a882312f410784db0bc222a4402885f2c3a30744458d530b6a27b45a9923119061c7420845e1a78e51842d0c69119f9136e35b85690c22508c36f88a910be58745e18cfd092e2ab225ec20f0c22357c34886df1152229c402881f10a233cc35884d506b2082c8e595390b6a0df408d8d49177a5af49d4923118f1083e30885a10d9632ec4ce8999198a1adc34885bb192e1b7c45488a710be218c42884bd127619540e586c3056e083c26d8f468b4743cc87884c31f8d166e0ef87c4861b0574186859b0cd232fc6ac83a50a6248d445a882b096633da2cdc30d02ba166c5f4894f1cfa30ba2cdc15d061a166c298871d12b5166e6618cb90b760d5c79388b510a20d64649429f84020a5c26f829e83d70acc0f5430d82ba0c342cd86690d22270464e8d150a6248d41d288b5105612cc667459b8b42212430886b5139e110429885e126cd110635a8c9f1cde326a186c15d01ca0c344a7844117ca01243349235074a22d441584b317e911064a784410a6248d41d2895f116e168c2da85bb101e07cc2b68bd50e3a09dc2cd4441929e1ad47378be6861b11042d0830d0c221ad44428e6f06ae354464848859cd632da220c6b506ae11042d8c63d128511066478cb50c723542186cd8324690a3635a835716f507b6102830c82bb03940f6828d198e30cc6b3863702ba349c0b6852b07d62e2441b883b101e4a7c4738b550c8645cc103823b0742276c14f415d851a359c50d8cc71ad21c7435e8cff08823214965850b126209dc34582050b620c34b23815c888318dc3098467090e110443b428d851a30b43088c310d62581c453881f10a22fec26a91cb1cc20d64a9c918102220c5c2da8c1f16ca3f9c6ae428d851a23cc4cb8611128e335469288850dcd265e69086690a561a440af48f39982331465186110d621a443718b35114e0ac4a68428d851a19a467c93c7110b229c220c8511f490a36220871d0c6e221414684118a1609dc208955a910b18dc30893db08ce22a43d8c863090f3e5432a4441998233143089607114e21447d28c948823452c8b584c708823f5c0cb8f4c851b184462786e71152218ca43929b0b6a08ec91f8b0283db03940f6871d051a2fa42988c2b185e4e9c45a86b50d9a3b4c5fc84970d2a13544429165056231ba146c71d0d6a0d5c14692c10e1616bc45b88b5116622ec3d887af10a2467c39e8d231a3e3f54597945d19a60d642da85c12cf50a361ab871d051a14c4894428d851a32fa173c64328050a3635a8357244a22dc3d788bb0e7a22cc8cf8fd50dae265c6498b13180e2e0c146841112610a361ab9225116e1ebc45d873d1166467c7ea8b1319264b5461e864304760a341738cb083db1ad42438ba50c2218d4479853103da4d9c34d8bf691e72f9c7ca82a8909321243088635281a23ca5d2cbe51a9a2fd2479cfdd246a2f72424cbe511e6300a243c48706ae1ad442485e1292e2e9a243c71d090e1b5c5d28b42890f1ad41a7910b0a620d5c2434ba7999e327431e8d50974b1284a7548498d6a05b42968848890f2e9424382b3141235445bb4ba58d361a745bb4b898a561fa25bdcd8324492cd6450923b114e1b2c24d960a8eb7126c0b6852b1d161fa2168c8510d2e183c2e082d10eb52c6608d92a08f7f5874aa09606893f59cc7bd449d8b761abc2b486d10d2e0c6c1598827163259bc448849d093e467c3df833505b208e411b873281cb3cb40724b198d2e5442209c615054652120afd30502bd0cc61988ef682bf05b484a86df114248ec0b684f709ea17c4337841281cb057c0728c76934f5c64a7d9230923f026c7918f1d0de23c1243fc399123d17a6097941281cb21fc07283290d6a2c644d38c0b1a0645e459a85e90c522dec38388b32496336c3ef934b194a0f9447f4b7ba7f626fe1f788fe8bd3340c24d86b518c2283c1f487a9269617a49fd800f2d71269e58c80e5237a059471389a687ff0ffc1fe89be963327e407249bf8732009243fc87f01ca26fc69c8cdb1a6a1fac68149bf81ca21fc15f86350fd626fc83e8d06937f039443f87eb0c6a5384450917b1fba269e6148cc890ff21fc07289f90a2e1c841aa910890ff039411f887f1a72336c69a90071a0521fe07291370a2e098409587211f6246f40b28e4d19c2046c4f547eb857e4e923d5d1031f9a130c88540e597de31dc0728c291992338459340e581ca31da328c87510fe467c3d5839b8e7a3f52072ccdf0d6a30a460687230ca218d41ab922321ce3a4445b88b311761ebc431919f0e7a3f5458c862b0476039494d81e1073503961ab80e483eb17c459240e58d6a058c8ee8631244622dc42f88b30a1e520c36994cf29ee0fcc31481f51c562ea45d38b7b13ba30744af81f3174a16d490f826b04e6039414a41f58d6a488c459919f116e203c66d8c89171233644d3895f122a260c4df83a5042217c411b844903ea1faa621c2b30d460d5c3e8439b9886322466c8467073538ae24b8e2a8ed30e943b449a7934e14c412c95e91912)))) (q (q (ReplayFast.packedGroup 6 0x111443781650a061414251859a888b14c42598379137110de1ab8991161e09641bc801f196a166c92f850511660594b6343a1991e14c41ab837919da0edca8242c180c61434a4186d30c6a0b041d08357088a08d430a82a312d61944a8187e30cb20da4049843708c6068c94783fb2bf21572222c3570da61434a4183a10a6200dcadd88b5116620ac428919f088a18a4965955b07e619fc3438165066608cc30586431f7e520c3578b4913be257a222cb0103fe0de457f43a186ae1ad491288b7116a22cc45d87af10a2467c39e8fd516220d642dd837916190e462e08d0885831434a4186d30d6a0b041ab9225116e22cc45d87af10be467c39e8fd5164258741bc8b1c858318d46488b052c0a0de4151861510e63dec64642398bd25ae20ebcc3f162a2d4465940638472018c22281d7016e05b47f2852b106a20ec3e0882b0f0e4a7c2c48bc309660e841d29173177902de5d1872b1a49018e03182390d6a02dc3358497173a0b041c8466b96ee2e1c2c6c63d036902de031823905661634351866b0e1a1ad41ab80b72b751c362f28c9e8cd71ad40b68e948b1b0acc5748cce8a672ba4643439188de2de211cc0630da2143433482391ac633e45e09507268a125c35884d5056631fc1c88d4e88871794334423984721434af484430a6614c491a8669116a20ac25994eb074a2ee2299cc430471110e11c8b7f0bca23ca11ccc8f171e18f491a8669116a22ec3e0873d0a65018e0318239284611140eb863708862e8c0b68fe507d61d6c0718ade888718dc36882b30b1a05b47f283eb0886038c0ae88e716a51636692831b1f2e329a222cb9519fa33542c68c9487470e243f789088473018c28682392bd20e8c24b844509aa0024a8393450cd62dd48ec8bb68cd71434af482390746046c22284d50a1a00244e544458a1a57a450b8d0504b2002400f9507268a04ac6418d53073a33a21d1d423172a33f418d94eb110a33ca11cc6d1192a2e14662849700120acc35884d5268a3774659406380c608e431a866b139e14c436181ff09aa4e9c2c888b3233e0e8c1a68445078a0b34502856c874717941d146c398862e7a335c5310d6a18d42d88b8924aa22e41ab870e8b6318d46688b8706ae0acc6a087bd0fc214ca2b6cb9f12ea2e62222c6350a22273c298856d15ae2dac2228b9e8adb14c408d856d2a5a4e9a2b6c5310da2316459682350e72202c6878d170c461a946004445a74e4824918423980c618d435a86c3046f273c2b64167986a197c64340b79c5622ca031c6350a1a018c0b3834d08960f1405b83571e4e22dc45a88b311761ebc3e0919f0e7a3f542998ad115a9059e28695e90c6a059c356823729ee4b2caad867f02ca05f41ab89831e4e22dc45a885f10562144298961d171a4584730812f062e379211bc63506ae3c9c45a87c111761cf429988b710be00dcb0e827916e1059e31a80b729ee556c13b816506ae1ad429889832a0a2eea05bc3570b6200de3098357167208dc11c846707ce18d435a8531246a111445b8037100a259405b816705721c32031c50d11e619ac356834d08960f141ab922500c622dc45988bb0bca1ebc8cf873d1faa2b4a335c50d11e6248c356850d0c6a53dcaad816506ae260c9128b770cd62ec4a23492391e61ab431a8357244a22d445d87c10e7a14cc5bb866b16ce22bc5be48f39922310c5c0459b8bfe18242cd964311e5244e0848379169523ce3e283fe914b590c3e2484997462cc44588d128eb721244528b89106e217c47386b12c3a1d6c13c8bbc91cf284408482791abd22966928ba30d2e0c6c13c8d1b110b58749a081ca9093328c4cc8b85198a05b413c849d197506d60b683eb0a5e06d23dfd5030cb2024c1f296e28d972ca41bcd17329d60de45a1456d8c6a2c1c11a960506ae1f8c3d4922323423f521d1c279173502de91a88b710c6203c29886b508ce15b4939844507460a9c98e80b68d8718d436189cf16f21a5c1ab831b04f2226c2dd8c9a8d87370c5938c9e8b37166c1ff46af9226166c12c466d88ce2d1a335c92304b207743e241d7994633140eb8b848ccb4e8464e406396ee322c58280631869193e3528ff48bd3495c91845e1993e22bc64c45bf970e49ac58b41ed862e07b22d8cc4b180e2dca299c3570d5a0acc34b831b0a66260a2c6c6b10eb502be296858c815b02bcaa180ac853340cc78381851fed04061218298815b02bc32480e51026031c21a81170b62120c24088a5015a1c742df851b020a3d348b58f21035658cc008875900b607f43d18e5318be42040808351044e41b22dfc8130906045c06386490902229405683f9294e12d402295e90a9e430c0a781351ca60d4422845b181ca02bc08b8813018e49a4364845907ee146c5e8871d0ab516be49a88948b3b2794a004105818e51240ce8105033d132635a852d075b126c1d644bd8d5e128631985bb12761674145c1f307420a2a082c403020a262a239c0c71ca608ec240940108b207cc7b4446d9a861a2c25184a107be11cc4c54469a2e617a49ee41b58b5e06d4386444980123252221c66b0cca19b42f684f888230e94259430d8d5a16c2107d21b27e505761598b18815f3cb40ae830d015e35846638d671ad207fc67f4109874a18ec35b849b0a560fac5c48837106a203c42f882b0892110c236888b0992) (q (ReplayFast.packedGroup 6 0x7c2788cfd046e204c358816917822dd4744883710be045c2508bbc82d31ac424d816d1d163a2463f8977093a059e08b8c7882030394056810100350426b70834d24650406237801e809f508c0b68b95189e33f41598e8909361ac42f6401f803e042469081090202007c1ab8c07173a013c62b81672d2649ac0eb809b01663c320b3c357180e2e740278c5702ce2cac04d8649020a02242a88f0882cf301c11b8b9c8213040428688030f760fe4a8a82050456090a080c01f199e14341fc88032bd219fc34389b304b2031c32494a70d9212d4b8983d1090604041018bcd0525007e0c7801f009e0814105816702d21a5426a8b3105d20422027c0a50c520fbc288847d11f25b247238dd3009e164a0b4c20b031e007c10281670d6218d41ab8169244616eca23420b803e0814a41820b24d502de201951a806f1ce4689401f831e09dc05b84970d8600dc00f42778a1a200c33c8277049e222213bc50d10061eecb40822bab8a14341a6844b078a58c4b0196b70aae2d320ebcd552671063e0c781d7059e0294b70926b04ee14341fc88030f7657a49a286f70d1619fc251817d0bea1184012831d04565b4213bccd50b7e101462041d7831e075c121c50d1006222433c824e831f063c1028cd50c6a1ad41ab9223116e22cc45d87af233e1cf47ea8b17046f520c105c551020b045c08242058a1a0fe440187bb2bd21a2c33f817d0c925b0c18e80450b5e07b61c296d0831f075c409818e83af335435a85b0831f14341fc87bb2b8a19249349515011215641a696b682d7031c2fd85f90b1637ac2ce416986ae3c9c45b88b311761ebc8cf873d1faa045c594416798b234942028b2c806f16ec1ab942105162aaa00fc01f0d6200dc084c1171a3500de22f81171735007e08b8d16803702b40729489006e007c00d8c2c811f14bc3ef925511720e5200dc0e5015a00dc00f801b2dce2f9200dcbe517ea14c44ac8c030cd21434af48259003624e491a88b5105621448b084b31cc204bc1d28317129e1af4a9d401f806e02b4072801f17d630c45fd8497011e302429592a7106a207c428820b06fa135435883592a7216d498d8c1e811f2fec5f5850d0012541c9a28bd92dee307a00fc037003e126c29686b50c6a3f74459924b254e18d47ee88b3249622d4428882b103e126c2968bdb17ce1a5426a8e6109660d64438820b0ce24aa41e0836d0b7605a4143401f806e0394056808f003e18a491a88b5103e21440848bed180a13542c8864f17fd042691a88b510a2207c45b886310be4b5431486b50c6a1b34a83844b0dd604240c78ff50896541c4a4893102ce0d340b58ae4831f112ca83895d1262059c1a68af102d7077c30a82a317ad0426965867f0d160fcc28895e910a218a4858810918362fc44a6961d1cc224c40f6894e8213556c225817d2596125442885110c1e30744a781090d26170416883592a322d6c1a5964c82134b2c33f827712ba0b9c498401f8d6a18d45ed894517ce2f7449884d52a0e112c00d801f02122f840b3834d15c6077c4968615054616d41898bd682cf4b2c345950708961bac49885750c5224ac0ee8309243e169492d41098c1e17043ee8d00811f03940568037021214c431a9235116e22d44028863011e20ac428816724e6119c1f38613081e45ac8aa80930fca15641b0928f220a0fec09290da82cf25045e58bc917aa07fc730916104b2253c18b812f0d7a0814163410997b625145e38be717ba125c26a850d2bd2476412c8be10036007c31186a5078a548c095834d16b2165408d83971f51023e402850d17da2f2c1f384670cda24245ff40638c2a0a8c0178f7b0b6a044a01bc0ad01ca522405686d301ca018c0eb80370212358c93596e102ce063c04783791fca20ec94f8787106a20ac41b87af02da14ac0b584af16a610445a5416b9906104463c408f892e0b3c36886d313aa5a5462e8d250d6208d41f386210d2a0de468d85690c760e2c04791850f261e0c3eb88210f52216c15b82b9041612bc39789dd06fe05ac399418f8da23ba466a8b23189e1fa41f58379046a188441b838b19e5059e6518b15187e05b495e8e8882130294369816702120024b7f818e821333544de810906f233ca0b3c0a5192a0024b7f926b02cd063e93582cf0da6059c31b81b5046e05b47f283eb031e038c4894237ad2a317411a82a3047106d67748cd51646313c24d967682cf328c64a8c3f13f62c5201bc06303ae00dc0b381b50a621ad436992350cd222d445984d51056492c90887e9074a0de468a41b58c7a06d4667416786ae199201bc1d700c600dc0b382370da614c491a88b7116622ec3d7924b233e1cf43f483571faa2cb40ff86ca846f059c31a923506ae06d445b88b311762c5c3d7919f0735059e31a86b5046d00de052823b0696520c9358e470a9223440b382430c6a14c44e7803718b2135487f42438c6a273c61b83570bc1059e31a8167036a00dc62041d780c6029428694830582075c5058d6304b24d1437b82430f8a17d4b2141d78a1a520c05295e907420024b7f9317268a1bdcb18839d0bea17ec0eb8437046a0a8c11c897d114a096221bcb5316060b3426a91e8874333f44e18b2304b20a8c3e281c703be231467542c180c61434a4195e90da60b0433486ad07420d5c21b863d244622d4459882b233e) (ReplayFast.packedGroup 6 0x1af414a81bd0606496c2e9908906362ec43ae422fa2f227e40d681ab237a0cdc0c981910de21bbc37582a104161af414a81bd0606496c11790db06b64482117c5d304e20a8c4ef883c83d32d849438e6481e3022403e86f122f246f4117808900fa03940eb917913f208ac12e91bd2b8a05943788d6b250e08dc078866904e21ab418d8a09173a2dfc121870681e34a1c50086f1046e09dc07885ab10a607a46b794871b86487c18d8bb084ef1bc4b46855c84bb022403e91790de20a848de8e23011201f40eb917913f208ac8de95c505421bc4975835b046e3a3401893331ade097442982718a5a14c464e425d8546214c6e185bb165225a45864243893620ca094c5d5025108ae072808903ae27e400482c5237a08ac0d681ab0322082c35e8d6308923e6c7748cfd19e60faca12961d24324a62115c08900fa46f48bc86f1045608be3b98e2284570224072807d03ae46f48bc89f92b8a0ce40bb86f100121bbc9758243140208dc1ad8d6b045608bc078966b293e0a7a117c2af03d208bc90f948712ad08ae004822a84874a1c6b58009077e358a11bcf7f2042062477f422b9ac606d422441d78112075c03e42038a5a45aa0ebc20303ad082e18a830f1d1a246201bcb311746317401b8cd4840b37dc85f4203a52246248bc86ef243a23fc1cc81a483fb065422e41b18a1a06c20ebc245243a192495881a584c21cfc0fe82010ba2069203ec0e5011201f40eb810083db026c62e41d7a6da0914130921d0e7e19240fe8201256217544f881a5924249a2080c07d01120914324877b25620b1419e8177125e4874324918913160d541fb827123c5025668e91ca80fb3cb4044807d012a04046b38cc71ad21ac429583eb093646f40b284fb106e20d442f882b2c3a04246b0410180fa0254080808882130b142344101adce32fc31a9271270502b608d80ac812b01f4044810109920afc4fa816526da025429596f124aa22ac1018b3f0b424c8204ac999133a2c54660861f09360a8c42c88a9114222ac45687af10c648ec3c2873d05365a742f885e7113e097491f8659042e02541e59691034a062c0a2836a820301f408081092de2495445593951782245c5e14109970a1a7466286b106364fcc4538851104e16d466081cb290e32ea080c4c900fb022403e89f91942040415f826113ea4db40bd8b2f0212349c4e98d1f246a22dc431802f0b6a24b468885c11a4504265978ca118b6349c68f8951246904064fc810080fb0224084807d13f2328c36c83791a36136c690407d811204244fc807d13f20afc64393c70d361ad44538851193e075c7378c9c80fb4db403e81ec8213042404489f9174633549e3811b114e207c8e58d248213022410289f9246a22cc39b8109278e2e1a084c10924690816b5f823f200e2de464e823f0c2218d4a4588a910c64a6c2204203a7e62d4a0f6c85927e62cb20ebc6b52c32326a0c7d36d011105ae8c4808882cf187c4a3410991661cdc9ca41019742349c6509235116a2144691831b1cc2334a05dc7c5040209ac8d98294815f002462740ad89aa37c204bcc3701362c1a044c01b2a86007e00f801b015a03940c78097021202bc0c78af317b2026c5fd8af3185a0a8c324808903ae30c426a8efd1e36351415740af803603940568097003e063c08481670c920224063843502d602bc5fa8aef1806125c04d852d15b645bc76c883701a2201405d97072cc502be0848167018e19240b580890c6a02bc151809b1e0e3bf41a680a5020105ae35a8bcb17a62b8424d852d0c6a0a8c30a8a0f269621cc1f2922e82d3170416641678a1a0fe4a7784610c9214341fc88032bd2090c12c868b0cfe07b418e410182d6045c0b38104812f039400f8101015a039400d801f031e025c052820502d102be35a8ae7015e2b920b4c0c702d6045c0b4810482cf49a40b383b2812f063c1a680c7102619240448203041614b4782822b0c6a025c5e9422b8a5a4d2c7ee83e507d222d48df8bc917aa20ac3cc42038a1a1eec36495c50ab25ada0c7c18f24d6090c105820318622d949dd8bfa84172d745f693bb1809063e0c78101040754541f2934b0c72045c4a7418f818e204c2368117181230146018bcb129e1c4cb20861309420a8424f410180122fea071cbfb26aa2fd2027c6b50a5a38ba00fc01b2a86040407280ad0036007c0b684f1031e013c10180e321da20dc41a883b0f5e1f043c3929f0b1212bc56f8117020a0294063816b02d349a41d991d702cf01c45b040e3803e080c084849b02da13c4581816918fe082c27c80e30c66059a105c0a507ca49a40b5c481090604140b5943c8407007c315926b040605a4288847d11f25b249938df30ab635141ec9668840705b427890ed106e20d441d885f0f821e1c94f8589178224f408b8105177a06ac31986b708e505a65ba81691905013e08080e5015a006c0c78cf9009e042400f8b230406313a027c81324d6013c00f418f81ca040400481010392039400d80ad0da6063c105862907de144447c96c928a6164cb5791e506e218049ff420b81ca02b400d801f0202063c67e816d09e2082c63f8b4f020a08d4310809b034615648eb82a12dd1082e358820b1d12080c41b885f022e12845a5420b96061854151811718f23decb3984a08407185411a816d1d120fa404d864c831f))) (q (ReplayFast.packedGroup 6 0xc4c071823f124a416491b824d02ee064c0c895611e9e3f6c7d995c10eda4afc0508f2304e653cc16b4313a26e038a187c5192a190b9e74294ce81c700dc08085350e4200dc1a781010a4e442a01bc0e3006d0afe02b8e86845f061c7d442038d5a0c6c15983571a8252620f4ce3d013652720d2c05b00b20c9c50040e3834e07a40d28bc104062e8c07181b516ea1cc41608b84834b07a410181a51a42147c11741b58a3e11c43a341a583d2080c07181a7057e069428f82c70a3e46f40b29575247621041bc8542834b27640da81a5074d06d662e8471034e150c421877f22f246f40da891a857f07a410180e305820cf20f4c2030a6a07a44f586b5057e2e7424d8a0f10822bb42698b8e857f080c0f482bf01c50b0631489be857f4dac45b88630c6a45e48de81651c4e2b5c15186152cae19645b5846b0c5226fc5bc41a5a43a45e40d242b9937e271a0f4c20301c6069c29382c7057e0ae48de81650a4e1ad4160849b270621c431c883503d211da160cc5722f258c448f8b2a8573080c07186290572059466793830c7a26fc64742bf834e149c1638203057e0ae40b28e2706cd0afe9b588b90e76149c0d382c70406038c31482b902ca389c2a1846b137e321a15cd1bd01c508be0d382c719f1080e4fc80e283eb1c8c8e4415d88d6150c42188412496221a08dc9930ea5038e15c811b01c6057429a85151c4230920aec0e30236069c29a86d302ba2d945ca8e3713d61edc5d1415d8392069c19e83ef05ce0d8410140e382360ae40ae80e30625057629381a7062a0b1c0fa834d05822b948e48bf517e222c45fb411b8572069c08d81c92a0e05745e08b951c6e2dd42388545108e2114407881f263e2edc31191c906f60d320aec2b90236069ca838339039214d471084e522c6440c76086f5069a0574117847122a608ec4fb411b8572069ca83830f034e0ae4a83811b0a4e0c6208dc2b92a0e0d5c35a85270e1622cc8cf8a05180e069c08d8af7057e2c7a1bdc23b03c209e45c2888117790de62388c4e81c7149c0d382c706ce11bc07183e917910d9e66782bf18810d86a67833d834e0e9c1638cd519f21cc464a41f582c61b4c29381a703ea533c19e923526d62f9219ec8b51166207c925884b17da5bc45ed41f58d6a0acc2378357180e1c2c8478d41199e22cc3f088730c6a08eca67929b233e0da42998ccd03ea0cba19ccc2d17b211c45fd884b09a60dea18cc2c717920afc5fa411b8a4e069c35a824d05660d5c6a08c070fc221041b4836704320c642a1854101ba135c19c968102350ce64d889ad0f71046e238846b02350c560d386b5062a2d745ad849b09a60cde50789fc862b069c237835726f22e1a189c1a7062611bc5b182bf16ad0c4e5ce82bf16d50c3e293830f09a64de42a083571082261c5b1430f971e0afc5b442e794320b1c5fd4203834e0acc101884b09a6207c422854505bf118c934420399aa080c59142c79096134c4cd42c188de0d5c1608feb180e22cc5618b1685831ad4237835716562c2438542bf8a4e240c9b542b98a6a1c8a08dcc39186a046c61f42b7a1ee454a14fc18720050a4e292846b2c590a1e2358afc84ef134c248425d88d6124a121d0f90a7a40ba11cc4c1097508de6418d25131a35a20aec6d119060574627422f8da219a40ae8cf884571c841aa909e8237046c3518b1a840708d40b683350fb655d20f6cd2716622e8c8d181d7914e207c4258cd4836b07b459841298e42442a078c4bf098e3f22056c60f0afd0256450923b246e0594aba404f8936123a01bc07d01e2013c04480e503ae45e401b8203268a06c404a80ad036a09dc2b682770546046c7d88129217906d60568c99193e2de40e78b910636046c730952905bd02b65c38c8719a2332c34b85310c7a0c6c36294e70b6a025ea438ccc812b2b5c5968b0704ba2c5a01bc0e5011201f40eb80f1009e4d140d89179015a00dc9a78097046e06d4a1196f1106e20d440f87c110a202541158bc32ac62eda115c85f0236472c6a981cf183a0b7c6af8317070d06d667c8cfd172a22c46754097812e2c52056cd251092348201bc037045632cc5c28c3f162a1ce464a409787d6508c5918b5315be14ac056404f81ca01f4288808901e206c40eb9179012e013c1f596a1036a08ac11c96f1106a207c4288095045e320c7b98b74812b0254334423987d62c0c5a796f10c6e19b441b404f811201f40eb80e522f203c40d88511012e08dc0278261025508de6628b852776325204bc097046e090c11c8277134e316412e8b6a84ef19a45ce825d8d5a13549b19180848734844d38c5c846f2cc41218236812f2c1c64e8c87193e025c15184d5282204a485b404f84ba013c6478b7f1872046c985404f8c6a09dc0278b670a5a046c7d94277a6a230d212ecb0f15ea013c58242438c7a2cac57c83e716da48d211ccccf188248c49049234846f2cac56b8af9059a2c5c23386a302360e8a04bcb79160e327404b8c8702360a8c7bb81f11dc908be151923104721ffc119923b21b906d60da8cf88457503c0da849704565bc429588372cee4b546388b75136a4f247ca8c788457279c56f8b03059a046c23383a283d320ac08440f18112462403e80e50112075c8bc86eb0dde1bc44fc822b01e206b40d591bd066e064c0c8822f041607a485c8dc304e2) (q (ReplayFast.packedGroup 6 0x136344856f0aea01340f7404b9c1236ec025404784aa390a00cd4a104ce1d2a005c00b0a9a3a0c02381ed0016006402341c1a8e2142200cc54d1d06153c2a6801903821e84ab541c187ee55aa00cce8303ee0064995956a808f002c2a3854d0381002e000856f0ae2011c2a4800b085a0bdc193909705fe3b5a193c5490a963a0c863956a85ff3ae46c7885d080e11da0c4c189282d0bde00580470a92152c4a9846e8017002c02385491d05002e0058046842f1a2417d8326801715242a5800b218e0efcab5400b8d12002c6bf826f0a220e141aa400b8a92152c2ba800b072a55aa005c5490ae215bc2e98e5b08de152c0059453127e0bdc1c382ff033d002e2a485710ade174c72d800106fa1e742a5800b042d0e1e6bd83b3087e0e8a17bc5710ade174c000837d216a32b210bc5710ade174c000802d06fa19f434386890cee093470d8dcf19ba3b5c85a8e310286085c4f487b8838300041be901526ba03762b78571184611a2035c1c1070d013606e82f8809700047048e791b7e37bc6d084ad0095011e2fb8677008e058c288806b0aa2501437c83b9009a07b62209092809b17dc33b86f902c650142fe867d0e2214d4000837d0d0e15c42b981ed0d1a064c026801f127e299c1db879b09c507b62fe867d0e2207240b194050a6a181434481ed009a49445338a5306ae1f620f6c6050d124944044406b808e058c000837d0d1215bc2fb85710aea01ac2b186f10ba60f040a781ed28e257141f1806d105a0bda0f6c5710ade174c0f68de11d7e3b442618de2878315c42b785d304560f021ccc35714bd01ae286851102c60e64b1880b300d601a43a585630de239741e04047808e117a1dcc56f0ae210e42e98436808f011c22285511d05011e22285510a6a18141dc804705fe35e4137846c8773039c2a88157218e0ee41378438808f14d4023970b08db01f423640478d0e1a242b88573021e011c49f83b71bb111de6348c6a88e7560479a446fab4a505a236c0010ade15c42e98de11cb63afc6e684ad152511863028f3d08c111a62b78571184d1186a13889288bf10b433b82250a3511162b1867d0bfa1c5c38e4441845a50da1fbc2e507ed10e62b785710ba6396cad8866887bb0f742a394aa886f03741c3c6050bee09fc000837d0ade0e1a208c53115050fee17b91a72af10706000837d0cfa1a1c341856f0cee08a417181c084ab00042b78d7d1c4a095473f43f78c0a17dc79e8da281bb00041be85f70aea08a4416400b8016383c06e8e04878339e473f86851b7d0efe0ad80e904de0ee21d9ce172aee372a1d4c2e5006d0e9e6c081630ccd0e8e6ca8d97030636421d0c53500f90e6e171827e8733259c0b1851a872b09cc4bf438b9a520cb21c3d0b519ea0b321c2c65d2e05062670d8dcf030606246ff970b1b1d0a7e78d829f1f550dce1b983508487090c827437f84d6444417d422f9e2e08bc800437b8a0e1bda1bcc66927c239c21b3c5150df90d86b458cf886271ab4a8986c682670c4c8a940c3818604ca19ec53721a90ce63a88450864f4d74417874c863306247d543158a6e0c4e3299166861f27443338e0a8487400c0c28f1a831751040c5824285cf10fca1a42d786c60d5c0eb42c7a8a6067215ccbaf087210fc79f41458bb22cf40a242378892358c23380ae828b407c0a281491ebd08aeac18e0883db39d4704412982c604a20ebcca91a75062e29c8537205105e6272904e825308fc3158d2b1a5a182a080d0ff098a3f2a071cc5708ca3272050c0a108c63864378902f0a6e40aa050d0450de240a201bcf2d006d025670f8752806f00dc08081a7014202545e2818b01c602540508129006e0d3c08081c9034e14d43908bc11d0a40cca678adf05464e7411540e3806e04040508095178a069c5ba80e3006e04040508095178a2dd44c68ba302520d3c49e81a70a6a0fe4b3a8179022e262c93496c307520c4a0c5cb850a4a062a094c0370202069c0508095178a04a40c5d377172904a629a89f913d5038e5c285251145025601b81010142062c04a851f1a4e075c9ca4095806e0404050818b034e0ae49ca88ab0e764d9411b80370202069c0c582b9272a22ac39d854308c61e14094853501c600dc08080a10316069c15c82c702520d5411f8cd5012a4e52094c037020202840c58535069e04a41d3851f061e0d3c0e485350e420b9c0f6423987de0b7a0c5c9f9006e040416b852503164e54453881f109622ac39d80a1034e0d3c64a82390a6a1b24a5383d106271c842d3903284731b5c0e4853517f6533c3648b2308c61c8430f85451d0208e216bc0370202062c9ca88ab0e76069c9b288a7103e212c0508cfc8317028401b8101057214946638a1b0dae07240d3853519fe32f471a884b104a1e1c0c5816528a219e433f884f04920d3c7ae94a31f110ae605080370202069c1638cfe814300dc08080a1057214d44f581a705ae13249bb8b8685af1ad401b810101420ae429a89eb1742126c507884117262bb215cc0370202149c01b89b7025300dc080834f0a6a04a2050c0370202149c05040e389d246740b285fb0c1206340498dec814300dc08085350e3e00dc05083552215028601b81010a4e0c4c0508037020214d428c8e0c81430c4c0718037020214d431682b90c5a100407189bf006e040429a8721034e) (ReplayFast.packedGroup 6 0x293451a831b09aa4dd2124c1010a6a00dc0fb8719011208ae1a3950083ef07dc29a801e83ef00dc988810083df1a541f483890b825a641d841c594d22a8452a8a8b154610142f288af144e28fc0e28a9c8393170447e4159a9f6103a093c3391b3104060ac854d262603b2078c5a301e20402076c3a101da08ac5528a970a162b340ac854d08c62b1431a8daf15921a541248a6109aa0d5c8278f27132a0c4a076c22b02b214d4076850b08fa01f45508a8b154e29ec308869b2a7903b60ac854d08c60e840f780ed0a361b5c09388a122f607245388a930cd248d438284d515062acc881824907f22d041a841c983de049c45388511152218c35a86350cb20a8412481f70c6a250c0e48a5e81db0e840ac8463076e3e54076422b87420ee45668159045611f454b8a87011e2b221dcc3a109e2056428d847d1b4e0ee405f906f1ce50ee654c8ac70dda2a221dbca77158e2b2c3228ac080030004b8940878002021a188c00106210ece000844c874f0004b4d42638002098a13ac00104e90e8e0008418873b00043e441b7800206da1cac00119010e4e00083928717000496243878002213a046c00101190e1600091dc86630004a6741e180020782176c00105d90cb600091ee8513000414442eb80020baa193c00129a50bfe00093fe85f30004a6342f78002108a146c0010c1509563089652845713c428d42259026369a10bc0010db2335a0fbca93051a294a093c6df024e4e4a0f7c6110c3a29c20f6caa10cd21ed456241ebad960e720eac01d00460ff444a41c989aa398418b8bfc838305b4198418988aa49a20b1c5690b7607aa0acd6510ac504fe915891c824f518434d8691152903b65658acd14ee159454c40c387f2030c44a40dd8d3628f205fc6350c7a2a0a058c0091531013e296804e810b149c9784075827e36e2037c50f1a7d01366ed819c80971a7c4d44047847611ea00cc52b172d002e34f89a0800301bc0058019009600041be804d1aca0744023404d8016006402580012b4a3b240268d771b1201d420381d11d6101360058ec900023aec0258dc9095a01340428d89080e3ac407794a52b662a540c38df91d7a34ca042c00b1d923aec0008dc9095a01342b8856f0716012ca0280e72586058c94594a52b6633ec4c68cd080eb002c02591c500020df42b78e7b218e0bbcad98d4718d9012e025806f80321392035c1a71529012e00580190ae215bc025838b1c263aec29c8ec6809756940058ec88033002c00c8a8d00d6154c025406b801600041be8d650ae215bc2e98eb11d8e3b2403584071b1258bc6d5893f087e21742b78571195632bc2dd8cac80d715c42b78c6918d6461c639404d8ade15c4622404b9d7a002c76395bf1d75006600c800b0ae215bc2e98ec901ba305c38e40478ae215bc2e9800b00023aec7648dc9095a037200ccecd0017002c02c801900ae01d4025800a8033002c00c8046809701140208dd8808f011402083ab1bb100660058045008200642a38dd88033002c0228041003215246ec40198016016402e84eb0ac5002e025804700321a2402681631e1e002c0fb83fa8017011c02681631e1e012c00c868907f6011c02681630032002c0ac806b2dde10b428a404d870a3a0c025c0470032002caec804700321104ad2806f00160134378804a809b1c94025d5b103120cb2023c04b008e17dc33b86f9001655ba023c019008e01bc025800b0de2074421c8267286d011e025804d0de2058c0428667008d0136ad2804c810b01bcad2800b1b5a37ec73f800b2b4a01bc6d68dfb2b2a012a037c00b09c901ae00c86030d0e0702025c019001601ac0e8804b08bd01ae025806b008f569400c84730c0a17dc140804680d7006400595a5009a012c2b783f70e3e01ac17791fe80d717f402585f70c0a09fc6b8404d8032002c0588e1b000e3b5476b8ec30a7237ea025c00b00321a1c93d80aa8033012c00c800b01d90066025800b00d601bc0b18085009a002c00c804a810b058c344856f0aea039ca5282f903de396400c832680df01ac005812680d7012c005806f02c61bc404295a500d600041be85f70aea099c4168216810b1bc40b194f30cce524421c406f809619f42fe806f2b4a021438b95fa810b505c0358dcf1b1e061c0ea8dfe80df068c005867d0bfa15bc2b8867729e607b4ad287250e22396c21c81c90cd2535426886391dae34c4a6d82250b723432025c00b010a012c05f82f7045609540b18f0f00de37540b1806f0ade15c40fb8dfd1b5a0e2c73f41278e4a3a0a05fc00106fa17f43018571212e049c8388dad085a0f5419680bf19b2379c22b84e3074a32220c4ced51c3614e4761404b810a15bc2ba94190312569434482fd0ae20bfc3b9866728a639740258e591486291452485b91cfd012e116920500950bfe005816303da1c94058418980160214137866705fe1d9c0c442ffa12e0bfa042c6050bee569417b8085050201360268046810b569417b8085009a058c12ac255070b002c3924085ab4a021434482f705f23964193c74d1cfd021617b95a504aa002c042804d02c61c92042c2f72b4a1a2417e80851cba564a042c08508c10bfe6d680e485ef095400586f10e3e002c9ea4255ab4a002c05883a712a6505a058c0b11daa3ae429d8e1a83ef058c86941ed80160e9a076c0ed20d5))))) (q (q (q (ReplayFast.packedGroup 6 0x48648c2887707ca1fe2048c0371491020e31a8615054608d4b02896b10e61efa034c219043a195a030c32d0121007631a8357037e48fa006c0831f8a1114030901d003a02cc03080b51e6601a400681611b25007600e80e48107020c85f8061203a00740738121216e14e4072412180c24074034815503d5039e07380b51e66065c7f68061203a060c0a190bf00d206a46c985390a76054c85b800d2165039e030901d0286044405a8f33217e065c7f6878b0ec652cc07390b72e1214e485e84bf215a58e4200842502463bf2073c0b51e66065c7f68061203a1d8ca5990bf00d200740aa800d216614ec61440b580c202d40cf80e700c20c046c940e7816a0a52030c061217d01c601b8ac680c301c485b80611f8a007426390ad07a6526a038c061088101a600e806900da06bc03840b3835a42ca038c071062e364a038c06d00d201c48468919045208c483d9061218206cc073901d024204940a880b3215a04bc20090bd084a42ac69e836d071a1fd43d38748825f42cc118812504524184034807100da246483d820900d251b47f6812f027a050c0418fc4825f036c015803b0e6a1d5414882e681674234073901d02a242cc06d8231024204941149061005601a4038806d123241ec01d8209025e1d043cb83cf2c72430483090ab03a6093405943cfa11a08a41188121217a43041e784250ff50f3e8468231024204941149061005601a4038806d123241ec01d80e7203a054485980db041204bc3a087972bee0b3c01b8e33035b14ec85f412f803a04f40a5812e82a30484038801d295242f2097cfc5184242da092d0c1003a0f2c1e390b32b0e42aa090d08d01ce049409090be824b40746cd8e57024a427a090d08d01ce407477e80d304524184015806900e201b448c907b007608c48608209025e048485b412f82960f3429c8e32824301c4036801d09dd039e00e826680c300740ca8f3302a206bc07e8f7703223fb407b90bf003a039c0778efd00c242cc0908c1109e242f4200851481fb03f4a644121832a3ccc6ce807f087e02e66eb80b88107053c7bb401da17a007485b854b0a8e42cc0978fc5029e3ddc0908f33032e139c29a901d01b6050c0d4878b257e0f3c3c787ed217e113404180df035a10d49898da6889b04bc7e2801d216e152c2a390b3029e3ddc0908f33032e139c29a901d01b6050c0d4878b257e0554b2785cc879f151c859854b203a04bc7e2804103aa173c28583970b9906b6b1795ff0802589c8554121a03a42fc0d681211fd90bce044807d276e00da090c12f1f8a04846c941ad8286060c325401d825e3f1402084d10202153c85f84bf215a053c0978fc503223fb485983c9217e054426885351eee00a40a380f7035a3bf4073819505e63ccc6ce843f286a1ca43ac84010eca1d140598209003a0f3cb84811e835b00a40978fc503223fb485f90b302a2362c0c381ad032a0bcc799843f286a58d43ac90ab0e8a08241e7401d9eee00740148147211a427c13988310e8904be097844d217a1154859854725ea040222bcc130351115622a90b7089a42fc80e84c7215a429c1ae908d02c236ca22ac44d08c655a2226d0bd0a96111685f84c3216d0b9eb178f3283d7036c06690b3001a3cca090c301032e0a5200ec0e71eee11147f680f7217a42fca79854f0a9642cc85b8037028e0b3c00e812109861d847e28755032a3ccc6ce82e6803b5c24aff8425003a07ac0594445a17a42fca79854b032242dc220c4c31f8910ee21d8f2888733c8c77a85391e3510de5398c4b085b0d5c46b4423a7c234e220ec1010abd10661f481e504665a8a0dfc405037d10561948088880f0d1c01b43b9a40e2422120c61505461ebc4318240847b184c48e4227847a01f207cc52923aa49540ae835f12dd020635892650d9e1a5424b924b103a020427983b9056617ac4414081892e492c40e84f509e6472c04080f90ef257020dfc6350c2a08d44b582a310de227c1b2865906d208541e5814908e906f60df81bd044e317a1fec2cf006d017e348805e87f704042ae43f78a461d5a19bc523066d0f8e2b486b71cd2222a1e0c5670b82219a1dfc46b0a410ee628f8e2c81c7038c238846b186d0ede0ab8d5c81db1bc43d280ed0e3d0ec65278a731472380453b43138d6a3f74296849b1f85013e929804e85a70fac02742498d6a1ac45654241913e071c5eb423d806e0e3c00f41f7848208f20f7c41d082a0a320e2c117018e392a082cac7152634d45504019874a0062080c1012912011e02381010a22143436981f7154e2a845348a8b020a295455185e506ae101451f81c50696289a0b1c5b5290e2a7a082c50d151614445348aa1058a0cec5138497154613548ec8a9d0c460a8c1899553223e413c85b835d250e4362023c10129120b4c12481010a22011c0b1810514e219a452e86ad06ae14b45d6410582021434288824902c6197c539808f020a29920b1ca930cbe299a023c2d30492040456580b1153212642888a7714c62b1c36781ef157247241d88a4d069a011c26a86b102c62b021d8ca990da60b3cb4b8ac70d2a13541748ac106732d0c08b8fe322e50b4e08082d306271bc48c442d38492040428882d314ee299c539852d26050b4e9db86cf06261ad432f86691526291c24d8adb09aa20d476082d286274a445658ac71532) (q (ReplayFast.packedGroup 6 0x91c072872300d608c49359553278602142918979116e22cc45c88bb0f5e218c8cf873b0e7a0a540d383f702ba150c11c8bda852b2894469801d14a508c603587010e460a541189507010908c635687010e46039431a8979116a1f044288231006e28f441385b50b822a3c352921f27be071c9e08a52852b01ac35687010e4603941268615054600342ea8de9250e47e4705850f010a148c0a98463141a0c6c1a1406b8e021c8c072806b164249ac14a406b8c6a0afc5fb83572c0a1f8403596d2857f18a4aa98294848f00bc12396e1052a00bc2888247268a5b8431482ff0546020c01b82cb057e2d6a17fc02f048e5b8417f87b304610bfe01782472dc20afc1a14247805e144412382bf065a0bfca418343806e28f2196c5110a6a18a4041808914a50bfe51282e78a6a022215fc2bf059e0a5215fc2bf059e00dc18d869711360b0e2dd85b5084d0afe1678357006e294a123c5110c522ccc12382bf058600dc165c5110c522ccc51e869706361ab431a91791b6a53942e08a8e858714443148b3305290afe15185110c522ccc01b91791449091e28886291666215c12382b9854608c2123c511048e22dc1a193730109091e288862916660f1431a88570462218c1208233048e0a5601b8a94848f185431a8f7b006e4a6c5484231806e2892017c02f189a091c5e493110461091e7968246805f08c47968c4f005e2f2426487eb01090a4601b89ee848f00bc627412f8c6a04ba017c247005e16d41489487188d0a46123802f189616ec624402f989621443568357104e2da462586ad0e02312491282a9116e3134431802f15ee0966a41926b03ee1c8a123cc4b0d5a0d5c45a925f2446311c31e81171869052e34986ad06ae0acc18d82031c02545c6a0829502961f8444781cd06ca209c06c85c70f7108c601b8a6682a3045c676408584b2007c6698ccf0c220ae45f68635010a22a4450886322f61ba41ab8b1724be08ec94d8ccc810b08c400fccd1000b3cb404282b9000a0d340a880e505722fb466a8085162e007cb708c41080a333a0a8ccd5003e0ae45f6809786ae466200fc0050de22a2c00f8291199d007e15c81a7003d0216002834b048d001615c8bed012e021466983c51996001458b9483170e334418d8f2d19aa0d5c4358cce800b3344667808519a60b0c3148c410546054466a82b917da08d404b83c519961a4c46288b12c4a071c5c38897000a0c5c0e582be8587025c0428cd3078a332c37f8cd1014a22c45c34151810a334c04b82b917da333c20281511881025e668809704b33cb466a409785722fb41ab8259116622e439b873b27e6334c04b80e51186149c25c42598d5a096491140978a22310415c8bed0d5a22d44288ccf03ee101404b88270b7d0ae615c8cd3010b334479686db19aa021403e8a8a857f53d466642b9a622091a14ac2b306ae1f5496d40858a6a1c0438f8a8b0a2e069c82a94a301090a4666a863513461ab438e829117da0d5c1019223170e22dc45988bb29061ebc431919f0e7a007458b4291812e0eec8bc8b87162e0c6c20940978b6a16ec04b42598c7218f46668117190d091e01b8a8a8463334c9f98cd0845337d480d80d51de508261a38815239207de2a685510a92074a0f5c1e70725075698a933123050046008841c83a700441fd40ed802203b20dfc01103ed06960088988808f00440234101802204020cbc01103a9030e00880c2830700444b0413d8022394a039c01100e5041e008824681e3004412c40bd802224e202ec0111269016e008893080b300444964057802202f2022c0111251010e00882c280830044493403f8022114a012c01110f1006e0088920802f0044012401584ce52842ed4011808604f401f804500ae11640088041002a267c01b801b032e0eac00881a501c9005602b8045007e0f6c00b8015002e282c072818300b1005e02b8045007e14c402d805d01ca005c1d5810680bb004401b813d007e011402b84590082006e29a801b06ee0d1c078405b807e011402b8531002200dc09e845900b214d4988801a80b3016402e80e509da016a0d2c2bf034e069202dc057008a00fc020846b00b610ea0c1c535007e011402b8459032e14944cf40438022010c01b4057827a004402c8057037e00dc29a8089276e15341dd413d830604f20dfc1af2891049e0939108835b151c88441a5808a01048218fbb098a41320cbc52701c9060e1d0801082a718d46db41518c52020a021c04300821aec731412fac0a21cc017405b901a450200bc4d31365005600489c280232394a24805b118e015c02c81af02a223dc1ab801111e2005c00a82cb0302143436988e91e4e0f7c0d288b710062d0c42f88cd2c3a237a02dd44900b2015c0d7801111e2010c01f805b052a0abc097855125210546008948911e104be00888f107760692008c15102ca0044463817f11b22394308812f11ee010c39f88cd0a5e241446a4011825e23dc02c805700b6017400887d282a304bc47b88e50c6a016402b8043007e010402d805d237a231c1ab830b00220a5418b89ba827b0afca24412f91ca23a4348838311be16ec3e788bf0c66010c01f86472b420a8473b41258c6e5992091c6b916bd048615c862e81cf284c0cd40b58c5a0bfa059c4a1243221dc06380b31ef608cc41c40b38ad218cc2dd84a110b6) (ReplayFast.packedGroup 6 0xf34178809911f601e4013884d17e61ce42b394bd00aa1ddc40c80bd08f2194c585823502e5019601b8a348097012c59d84f1145638a2025c619039e012c0328c1481e702d401b8a9914ee28d40e7927111f5030607580c1016a1a842b386cf07d2017424c877d071223f43fe92890216213442a923b10465aa42c38b4500f2045425f84c106de1e4415982b511ea5bea060c05d018203ae01b8a7681834a2442a88231a3a161a05ed23b2d520fa4367843d02e608d492c40b5806e2932054c4990712161c0a384b080cb08d4159838909c22c2c032884d06b628a2053c499046a0acc9a483348147287418d8a308117314c46e406fa62201b600f80371525007e8bc801e80af0d245d5867b0675007e02b801f00da05742009524803f015c01b948901ca007c54a84b702b901ae200815c80af015c02e8057006e18d40358a95147a184c15c86ad06361a5c16194e480af015c00f805b059a33ac0358ce70d5a0d1c151861500de039404581650776100454781f72c75022e9fb81f7071d01be291847102a5016e1a3820903e9015e02b805b01ca01bc02e80a5068e391c6278b231532092c04d8f0303ee3c1a037c05b048d01b638c822a80bb00dc54c405b80ae016c67e8b2311624c445ca405b82ba007c02d84b71641016e30782a326220574200805b02b2584c45889c880b715dca7a8c2280af007c32f806a80a71a5434b869317150136730933115b501162e08826802f0174288836d080208e407580171c8e112c1e280370685005e037805d06da1004075862b0da60d2400b80450306014c201970f011a015c0e98da71a8a481402684df1a15015e02e848508c608ec200823901d601bc00b8045030618ac369806b06da18d46d382490e0e22dc431827900ae1a9402d405380ba100411c80eb00de005c0228183069214441b686350da6369c1248707116a01b4029806b0116028c13983a324160c2c5248aa3156a297c24c898481471004075805d00de08e41b68045002e060c6d3824900da014c0e9862b0da61444045828d07e20fd405e8d45240a1584375842b1b3e55ec27580a702aa21fc087867f0739022e13494b880a71b4c029823b0a22100436981ef20a23eb4802916b226a3c742a9808b095a457a036c5112822157c2ae86eb0da6014c2428511080218ac1c3806b025a04ac35e806d0042015c30482652cc242c202bc463051a07bc1f2955f06162ac454287691579014e13482f6808b17fc00b834900de0174288862b008a15840e9842f207e1bac6aa827307b2351402b8403021a3714abd4045808a01742428601002e01bc1b68401047218d407580371b4e092438388b710c6118c315805704f20674155805b01821a9469b81e300a609fa022c05d090a118c3008017069201bc1b68401047218d407586d3080602d401b8da704921c1c45b886304f2016c3528d37083e011202dc5d31562415c2ef835f224d0116288862b0bfe10c41a480370806180429a8401049a1b4c85886a52cb608a413f8e4503c6011409c8135033e039c17c80f32242050454d81310eda1dac95f8789014606a4779401780ba144431583f32a0e1404af486eb0d16128c0df80172162016c053c1dd061257cc0fd966080df0174288836d014e0fcca8391450a0215640c8868b0cfe01bc05481ab0415029e02e851106da100411c80eb014e391c1e281f3068701ac6d3867b0c6a1b341248707116e22d4459924b061629245518a85156a12641f5898506ea13ec9e680c886170c2c51d808f147d0c2e31a8707116a21442d441f380ba060e1b68036814f01741b68037014d02ee51f831b1545029e02e840104720d2407580a7269e03246d3895a814f10040758da700ba1bac288836d080208e431a80eb224202eca4380a7156245a205dc3490dd616d4aac8279222605042e988b72cb6217c40881f314d60c2a053d33f243e078c0c1405d86ee100411c80eb22f2029c02e8a7d0c6a444c459924b06ae0d0a053c40101d60ddc02e8a7d0e4644a202ec50f07e60e0c8a280bb2bd2017200bc0a704e61f1400b417d86be003205dc673166d01760be805d017a02ea1a1ca5514a24b84529423981d608e412c803684730d0c1a48a630da20d2c52682b304722a621a1ca8915322b2c1a180e50e4645d4a938aa6868702c4919423995961a545448279158231ec1f140eb8da60cc401a40af81ca134c075403584b245e405783170c5600dc53b8a4f0c6a0d5c11d864903c229a406393bf054214b401a40afad020d0c29a872324d602bc3158367069200dc11c84d907610e0e9f38baa86870d0c07243778e4649ac01b434386860db401b8a3886db49ac0fb9482868745e4057834307fa29ca1a1c3fd149e179401740af94ee0d0c6338037015e49aa1a1ca77006e0d2c15e8d5d005e4c940888c710d3e31d441188990afa320a196d483006d0bfe0f288210b0d0b2e34f85f3096102b631b80ac82b30fa4238815913550afe5e785e516dd0a5635688b50936261211cc43717a9020640b8080837314d40dc851f1a410576035815d006e08e2123d48901c90576035802f02ba08e67968a9882bb05740528239068e391c39192630c0247c211cc15d05ce4262118c67f27650576052934f24d603940d3931316460a8c00685d51bd247e4710904e80d700bc31487010c6a))) (q (ReplayFast.packedGroup 6 0xcc0318a23116a1f0442888270b6a170453f86a52986071c9e08a5127be07dc72a409f88ce100404f89e0810f119c543840113c2021c04fc06501334c4c544408788ce2a1c20089e106da01ee02d8a22806b006c92e8a788037228439b917b0101004e03188b710c618d43808649018e01ec043823b2c82500415082ad0402004ca8a801b06ae00d46d782df0cb100d619888130e423a4a00dca5514c234d452940138c6a17e430383e507de006c1d3813700264d2c52a40138d6a018c4598737233e00cc31a8357006a03940d0801302ca14b44468983154a0db451f40139e72004c785403580c622dc43186350e02595c5348035041a29d2043c07b006618d45138a1f0a5a021c1f2934a810f0d5c01980c70c923a3c79c92690026021c785407b8d6a045c03188b710be00cc1fc831d2bd201ec51684a1146101ee36494a707a2031c3249641070a04f41ee94ab03560402031c0330c6a022c1ab8099018e01ec50f806326e608ecb20921914aa0a8443b81e10d92183490a407b811618d404c91130e06192436c918904c201ec90e4099811648d41ab8098811718d4404408181021b6404586492312098490e86b500f70694131807a8117020493b870113f2369a040c85b00c700cc31a86b526e648d49118357143e294452a811704760fe428981408097314ca4388dc806700cc02d89f9237a05947138aa28067018c45b88b30f5e217c431919f009600cc2da805b290e297c045801c80c71ad402d86350732488a025c6350fce1f84431917b2c0a488423186b526e648d40258a510d922952019c615054600cc439917b246a1854151803310e645ec43b9219025e0934031808101332944122900726e629ea040c635022e444c381807b129e21ec145859e80f718d439f921d0442174402540638c2a0a8c35a8a5680b7016c097807a80b716d46b680810b7616d43568615054618d490f81c700b6026491188b70f5e218c12d823500c5016e04085b5243e16ec1268701048a016c8de948702ca401c0de8a9f05a62a02040c0810b7616d404c805f013b521c55f4099a90e0502040c5bb0b6a1ab431a9487157e306434888a10b0a45ec231804a80f718541518033055221cc8bd93a700f629844fc852d154901ee30a82a3006621cc8bd93a70d5a21dc428882724321b4c03d8a370672253c250853114a101ee988861505461ab4019887322f64e9c4fc887710a2209c2968a3e80f3521c53740658e3202c2005cab900162a9a02ed3f3114e214402e8ab90afa2b1a02ec4d90d6201749f988a710a2460452680a50d2209ec2da881f0db627b41a8806514ee18947fa8a9880cb26344fc8aa680bb1b6c29a871f09ca440a02ac69706ae0c6c44d404b8e021c1c8de89f902ee369c32480c7034a1172023c54f008d00ae4488081111d002e0058055005602d48c48349006e2b1c56095651469002e00580550c5200ac4df82450da6190c14683f129d500ae015804a80ab00ac025805d00aa019430b8079006e2a2203cc3eb237a059415d4065806e2b3202ac217001500ae01b805d0aee279c0058a4d158e183c0158acd0dbe22a496a886300aa019451a80792c22071c316860f06520d3c11d881304fa2a24150810280f32b1c2e08aca80cb183c36f88a90f5e240202aca4d00ba159c159857713ce002c563802b0c1e13c456686df114e1b9435588a90f5e145c02a862d120228d202ac00b0aee01744f3860f0dbe228491d8aaf23aa2a241f788ab0e76293424c84f100aa1a641be842908c633942f3829109e501561f78aaf0aee16d42db8ac10c8216b44f789332de646da015c02b002e28d2015c2232aca16d4227400b80ba002c015804b806e298a015c0eb07120fa402580b5047e015441b883524aa207c45580650b6600ac5664055809608fc86780ea80570d2431596a28017030405a800b0af6015440d802b189e29dc032c499168900ae02a881b0ffe0304005857b016a07342bc802b0566012c12686a107d2017424c93eb168a02a4258840901ae0f3447a8741257e579c04e807b2121015602e80b500aa48ec27882b30d42159c36784990f2243b48bf86b71b4e045c5604055a37248ec6278a770e3617c483b400b801617c402a923b00ca313c83b8a7680cb015400585e3016a0acc350805d0ace1b3c24c838917e61e4426082ca80ab02d4426805527620172005c00b09320172005c0b505661a842b386cf00ca002c3c84065816a213402a93b1153258543ed871a80ab1ef41598c4f12c629da005c0b523721c6c53b80b523721c6c54c8bf30982002a025c0c1016a1a842bb85670d9e03cc2558499009625ec4bb8b0317b2186c0e782b3046a175c032809925e6315412f821b00f2015404f81190e9e0b7446087a30f861ef40b792d50f2216041c0872d014e15aa04cc2b3039e126435087ad0f82261416c86bf190501e62eb82350566073c30d84990d421d1439a874f0f3e01e408a809904be1eb43d487f7130a46e419a8171014e16040dd83810e4d029e2cc81f88133175c02a809e80f308d415981cf0c361a84460894b02e2027a032c499079a0f1c165405580f20fb4053404b8aee03cc25580c1016a012c29a80650e72026447a80548133086c10e8d4b14c5015627088551046161c08a86a1015218641f48389100e102424c81cf0016) (q (ReplayFast.packedGroup 6 0xf40ca814f1b8100f601680df033600dc02081af294a0eda016c03d00a23f7c01680371ae60b947f7835d1ff10146028802c807b00b401e805182ae038402081ae807b087c01e814f0059010629a8038807b3b9c0c28fb8807300dc01e9397011100b636e819501c236940168d57045e00e47a9402d9b4a1b740ca802d01c2061c6ab822f00723b9a01ec03701120eecb5a8372805b1b740708eeb1eae06547db803d005a08ba01ec111012600e62618a06805b355c6d2402993e6145a008c02d0f5600b47e680111f2204ec272853500a240cc0538457007a43d400880511b32114401483d3007209b40748041018241b201cc051177e40ca014c0512066029c0168fcd00223e4409d8029007201ec79b80b9024e43ec03f910b0e8a10fc14e40b989ca014481980a70a6a00b47e680111f2204ec0148039017238ca03dc4e500f602e603f81ad21f501fe27280512066029c29a802d1f9a00447c8813b077a0f0c87a90ef06e2115c028801108a251d4884407b89ca014481980a70a6a00b47e680111f2204ec01480391c661144a29818f006d00f60168fcd098e442a008c011007a01460289108807b00b43d54011a066442c00885350a7614e487d800722050046008910b02b600b47e68db3098e43d2016c07b2066442c016853b0a7202f487d402d8172440c79d80b92206032c87d90f5077a00f403d9033014e0bcc0aa8e8509d6593c1f090ef221a00b403f8e330292050c8628f91060a0bb203fc21d042201fa065c0b9017b440c0aa8f2a817301ec268801180220392053c0d3017a3c1a03fc0a7218901ee0c88ff70172440c88581951e6e03f47c8910900f6032c87d80ef01a201fc6c680370842199c05293d30a3901fe7c880f72206051c03f811f0ec21ddc06640d1a862106c1eb40cb8a6e039203dd1090a9e14d47fb8f9101ee440c0a38f3721f60f24068843f286a1ca43ac875f08021d9440c8479019600dc08f807b286203aeb1c845881970b3c9cb8089023902e605c854b221102e609b8191032a02e4a648f90817352447fb80f71e6e01fc8858f071b1a032c07285250a3e02e2066c1750a3e0392060c215218902f674280db01b2033487d909f1e6e58bca29862d082e0a22053c30120fd027632e82ae806b029c796807b0c6e00d430980bd159a2b2403188b710c619542da85bb013902f603d8035017a03040758063116e22cc431873705c2095492e85b5151e27b40438a3c81d7018c459873724ba016c51240c1817a030454a40bd9e5a2a64796807b0c6e00d4309925d017a22a43d88c7a8183006c92e40bd8c2604fc92e40a79e5a027e025807b006a029c565809f01ca0a1c54a409f813e2a5205ac0331461027e05a83c5156a159c56586cd07ce18dc3098389013e1034049803300c628c445b862b10c6219432c82332201027e04f87fe816b2b2c28681f715462a548e487df07722ad2053c04b00f600d420080a701d602f405a850d03ee456c8e481030a5e5bdc54e40bd81d60f1405e81010066018c3b780c082031b4c1f38613019200cc03188b7100a218c20782e124e6024c16682a1025102f61e280bd175600cc1ab8e39059902f605280bc81d701948e48100814f012c0fa80e500f6029c54784dd1571029e8f99689153220fc439404b814e012c3759312814f012c03d8035014e1a94075810195725bdc54c40eb8d4a02940198063017a22dc064886306920b8416640bd86ae38e454785e51485029e02586a50d1e01ec31b80350c262ad454a8acb0712018c14288b70f622af2025c07b006a100402586f50de203ac05e850d02022a8c0538acb0a5e456a05ec0eb00961bc403d803508021224072931315961b3475b80bc81d7012c37a840101d6042c080cda9287a0402085c04b01d61bc4a44850d006a369c8ad4103810a14bc54c40eb806a100424480ea817b018c29480bd116d03ce0198a2481d7039426c84e5056d029e3789312809701ec31b8035080200c4244804b1e5a03ac39186f7268a18ac55c8a3508b60a8c1be80a681d71c043919158809700c47968acb0e4600cc37b862b146100c603d80350062012c56580652625012e1f386370c26018c45b88630caa16d4a439459157900c603d8637006a184c01880eb0e02018c45b88b510be218c3e092730caa0a9415385b50b76172c02580f304b2040ca438a4482071ab434b831b0566080c2f2898303320b6a079c063116e218c0198487145903ae1f386370c26019437b93450c5603ac9898a3481d71b4411a83c126262ae2018c07b006a00c403280eb2626298a075c0650dee17d49a2834701d603cc93e8ab881e722c438a8a4c81d71bdc31585f50e2a28d2018c6370c2600cc03188b710c649cc32a82a10b6a16ec0758a1f006228b2075ce550225030652c8e55059902f61f386370c262014407886310ca103c9778251024902d62448da9008d029e2008bb503e242ca04cca2700662a9a03dca851e5a2a2403d8f2d01322a1c54486ad00c6096445a8a3b10a2029c18d880114f102663098a8501323cb454440998d2218d435682a90066018c04384cd0b82288c45b8a3b14a229fc1a2823f0d4d00d623380350802278405a8467006a026205ac00914f1027e8bd8062810f006ca45403588ce00d42338a8508ce2a1c20089e1010e28ec04f80a78d5a) (ReplayFast.packedGroup 6 0x1ea443989730fae0072013c35701221bbc01886690c6a07dc0598113046a25ac0979605080a020c3f180270f5225cc636836906ca4bcc2e185c50292034caea4113808200c405986691b6a0d5c35a8a570b6a521c4ef40b386520104018866905460b9c51840a38b1a02d2048c0310cd2010405a853502d50106018866903ee3cb4a41862b002e028c0208433006e012e01a8a728083028c79680310cd2005c0fb948301220d24020806314e6297c459804b06ae467c7c787ba814707dca41803701460d2479680310cd2005c53980130095028e79680310cd2005c31581f7078a01040318aa3156a2a545398419116d01060fb832c806302cc0fb803101460f140209483248e00dc52e8ab311c623840a540b3825a028e0208031026e028c8c48aee814704dc020890b120e07dc01883c5059a1ab4369835702962b7415e80a50dfe183408a833911da462c911404183ee00c4020835721c501060fb803100822eaca419247006e0322020c1f700620f1409b86ad0d9a1b4c1668db50b8201040528e470dfe17d415e83bb135e2b8443b833905c2253c0598ae2808300c48c480a2806300c41b6813703ee1bbc599804105ce287a020c03103ee1bbc599836d026e14d40208089145d010601881f70dde2ccc17383571e4e22dc42f803103ee1bbc599836d026e1b4c19c8013145a58745114031806e00c4020812d0bca2a4c161805480835824018c0370dd604dc0fb803114ba39545174031806e1bac0fb8f2d0082028c00b8a4f002600c2051c1370d5a2b3c0898827112e223c42f917b0276253c08b80a2827712f4051d23515c5010601b86eb026e1ab436681f71caa27e450e80a300c6289c34b88b50a5a126c42892410082072c2da82cd145a4c6c164921e822716d42dd8112826f04f409d8535026e022452e4137827e1b4c19c813d027614d409b8089157504de1ab813d0276497c459919f10de05940a181370a6a022420841378c92031cb1f81a10ab204dc0d281fc82870d5c0fb9120827f04f409d81f7049a00dc1a680d111c6297447083c502962aca09ec13b027e4c448de8165006e04f47ca8aba827f165c09d824d262204fc2da8143006e037a0a1d1bd02ca4c4490f803713f206f45418aa104e238ea09fd1bd02ca04f6356803701a227e44138c7d154104ee09d8535011200ca09dd311006e00ca09ccb2b02d22cb209ac1f7001904c637086e30cc2198c2f1832b066904b61b680d082573cb46b14129958e28bc6288a82824f18042fa839b0501047e0b0865a815706dc055411da8160c648204119861e2f7a08ac5b5290e4a02087c6790d4a4bfc005410dadae2112046c4010a2a0232085c5c10d264a5c6ee839111220ac40e3881d094a0bf2083ce0301c9040e292851f14f5018632480608203145c70580e481fb08b44b840fb86ae287a07bc351002103d6563803514ed03a686c833d21c1037e55895ad0cd10376292851f1939034601b8056819b0afc63640cb880e022205cc22513dd02a635a83ac80af02a451f8057147602845268091011e28f202bc0b914720fbc0508a4d015228fc02b80e50a46126c35a8a0f108228f4269853f08c63a5c26986b50a46470418988290bce21b205cc0a9147e028452683e9269618e405c405780ae02440548a3f0142293429687b51496144451c8a3d07d22b6c34a84d5106a37c441580f522c1015e0508a4d148e032c51b80cd149600cc02b8a1c819b037452380a1149a006e00d946081970ca452380a100262932054c09101821a440508a4d0d5a28f452386350c2202a49ad40c19496030452383f9014229340199515143903060608a39006a291a060c0c1149602845268a470066005c50e40c1814229345238a3b0a621ad4308863d147a1a6c9b340a7869e0042050ca3d0122291c98987010012039426980a1014e53d452240bd89b205e2054cd35147e27e405440b9822e2912054c357146d029e34a848d05d2225c50e8863131e28e405381ff1475029e36a8330814316d452680910b76291493385c1148628f4671931b2a864d5a046c03700ef023403b85350df60d1c044408da632520c04680a1144200cc9898a7681434c4c04686fb29060d1c16793450142018c01988b714620b3449b8a2481432ae4b4b8a63159600e454c82350546589407d408da9061bec1a393190da629c4517808d26262a841f48a5d158e0d5c50183391575023637d8347014a1bdc52e9483145e4c6453895e92dca2b1c6288a831006128c0834077814a1bdc2fa93192906039438a808d00ee016e5398a711442016c53b408d81ca4d14a419319011a501408d94a1073e2ed203bd31900ee14d4046ce0b1b0a269203bc077014a1bdc37d8347263214d408d912522b200b43f882d6805b064c0164077814a01da03fc69f015101860468060808f151c023407b80a62602028c719046d01063fb82d0807b02844e84039ad4e2b2a016c02d28a600f41378041032a014401c8e1506be394201cc02d2c5e0104b079453007a00dc0ca94830c5a053c6de80390a6a3cb44e3871f07662692028c02d0082514c01e8037032a09bc55482e509510106016819b00823f3c89080390a6a0142020c0c7033600b4b17960f28a600f401b936d290609bc06f8041035e52940ab8db10d024ecc4e38e3e80a35244261911a807b)))) (q (q (ReplayFast.packedGroup 6 0xb3c01b801d09b2460c700888f22f6018c52e401d80020b3c01b8a992816298c15986d106361a5c12484e5092e50a200bc00101c9002e0a585c100a9000e5498035005d00060019313000100261a6801080030024000800b002e19a2005c001003e002c01b80468003007c000800b0012010c01b8057000648cc9a78629003a01ec2f280c9069226fc018400980120102021c00b003e0004278801d00da010a004c00b003e000400e804d0012010e01b805714a62a3c54a88cf11a6052c14a80628013007c026801d00f6002c021804500ae002452f835705661f4452f4009803e015c00080090015010e026800b003e0074066803700ae293c4648a731196010c0a5404d803a007c0058349009a011402b8a2114da29cc18d94e70d5a01e42da94b6809b007c01b800109e201bc005801f003a015c02680091569013600f8057000213c403783e90692002c29a86190712013441b883524aa492c96a8805103e1e0445c9197251210249f5807f010222f451883cb0b92035c04792b2809b0004278806f15b6002e00f800109e2007401b800a8087129c0314031808602fc18d8031144622c454140318a5e1b142da8030808f02d43344045803e00da020c0030021007e00f80030a6a032c008401f803e0db400e804100870b340198ab28083007c1b6800300ee011cb70801d0da601042fc86f524d2585c0228043145d010600180412dc21b4caa9804301f628bc51088af0169010e0198a5d06ae0ce406f85d32255007e0018077008e5b841b68001003a007c55c8a3514ee2a6434f838909322b1c02282a3018e49a409a87f10086554c531823503ca0bfc4108111096202742689338803f0144026836d0002007400f8af317f6307c616809b039230c2028c04d00065b849db8bd8809b14d420a4045806a009a020c0f3152500c6a4380de8003000c00080312a0e06c4286888900ee093c01b810f14ee027c5634031800214d40188089154d00c6000801f006e2a9a000c01d000600040d8801f006e2a7400181b1006e28fc94886b5154602ec51394e702c652da00fc003276d000600186db006218f40208037003e143444480c1009a093c07886f300022a142f28a78803f010401b801f147d0106018863900061b4c03b850d05ce0ce454f40318062000c02080770a1a14d40448aa28063000c02080770a1a0214b70836d00620d5c00e85350d5a488c45b88b5116622ec96a88050f5e207c8cf873d0d2a0d5c0228139046a0cbc337832300a234344e68aa118ae0e242e4809b11b63144258944b081501467ea8098808b01140448098808b34349448c56808300c41ab801d006e01443569223116a21440208a3f153a01145504041806e000c36d804080a300dc00180512a0e14344448a730cd2093c04f867925fd014601b8aa28083030416a8aea806300c4020804d806e000c28688890192093a020c03714a900c600e800300ee0db4b70850d15ce2f2c0428bff18060a8cb628c04803b007401880030c46554c173403180064d1400e80310c46554c1b680470a2201040e287f323ad010652e812914e100c6001801d06da4d140238511004e027c06384592c72010498d401d806e000c8e4803106924d142888057003a00bc53b8a4f0bca29ca00ec01d00064d1402385110d4a027c06384592c720c1c020c3d5038900c600e8003268a011c2888037004e027c0de80c701d6482a013ca770066288200ec071003a00dc52e8a930886015a00fcaa3010a179452a401d800647241a493450a1a01bc038851101a219a401b805b1542002618d804c8007000c03282e70006019420381f707763cb40018009004e01ac0fb83c5003a33ac5ca8053003e170445896ad164618ac11f84330506112402881c70159009e001812a803b000c0048f2d19f9000e0188003012219a429a80cb0065000e0018091008200c45788347006e28c2001c091008200c4334863503ee0d5c013801d00d2020c03a87e30d6a489445b88b51166203c42f882b233e0ccc19781650cde1eec82f8b11169214c444583a5122a132c32984470006133a03ac0830062010403481f70cd20244013801d0dde1b4c11985f103c22c4403a83f3051a190c5928b4880eb00c4020806901060244377823303c207dc3348027003a2c0458882a106ae0ca403a80f1244a22dc4598863233e08f42da921f03be00dc4b64083806201040348669054207dc0488027003a0d5c59680831602184c1f49503046601d491288b32496467c0e080b4810700c43348091008207dc013801d1026028c58840758d6653345a44069806207dc3348091004e0074020808300d20d5c79685350d6a4894459919f066605941138a3080d31004488890d0aee0d5c31a85350bc6022c3f0887306d20d9432b8659029201a41e580db03b21d0cb4886b324be2c843e688b510560e9448a8531180e125c03a84ce810707dc01886690122009c00e857706ae1bbc0208535010608cc059808ba2f6022a059cb010c26244448683570c6a1f84439836906ca195c32c814900d20f2c06d8c6303b21d140f0925f0f1a2cb445981a92496467c0e04083806219a40fb8091004e00740208b010c260d5c31a87e30e12540c1b4887307d2068c32b8659165a16d423195e90aba0e5c98d401d86ae1bbc31a82352c0a101404182410fc6) (q (ReplayFast.packedGroup 6 0x4594004802d06f2010471080f904ed007e0008019003e000caa1872300ee031c3ba8514805b0004200802c8033000400b8267000a2d84a50801f023637442aa81d10802550c00e872300ee106c072801922ca4d34016c15d06f1005e00084e5002d00a629c831880330014001800114b60a8c0dc4017803e0004796872300ee0064002800301ca14544e88667083610e40168669002e381c08e8360802f0004796872301ca00a400f807713a2000c37a80170da603fca38818100c2019a016cf2d0006005c01680ff029e039a016c0010e460064072801f00ee27440018515083600b40d39040805b00043918003003202340ae40298052005c00f8003007900a6001801f014a0004391802915f5005e0168017000203940188043000a175400f80a50da65784175868101fa17440c54031803e0064002867505ea5c0a00bc017005a00140008019006200d43788de9023100d6000801f00321b4c03b86dd0dde1c8c323839480633cb400f82e5005a010c00280010e4657844e885d104423b2a016c02d1e5a0072016c005058e00bc00f801917be0a6417280c480574c4400fc03700310076000801e803300c4016801d00320004072820529e6529479180ef21be03848ad8f4f13c6095a00ec047003a00040728005000619a45518a310c2a0a8caa18a85024a21d4925802a80630004072800313de550c081401d808e007402b8231063d00b6016802f80024262016c0310e2a0004016800313de00d40174043800a1fca01ac001000a17548fc905906ba430c06390e121a60c040c48458805f000400285d523f20394678802f13a100c600080050baa47e400186470c8619243f9828f19e20ed41ed819d14f62a2454181651c4d00b60218001000600b47968aa301ca13644f7911c805b3cb4023802c805f00140008de8805b0004072851f22510066894817d20b100163158003000a00b401a8019008a2a8c00e80a1069600bc0184045800200b40028003008a00d40d18001005a0394002801d14e606d43344019800200d40d1802d01ca000c124804d0096006402b801d1596126c98a833724aa134c037839912dd012e0168005000600040258aa2809b00b40018001000a012c53940359e5a00b40018001006a0594002804b005a000c5518acb0bde0d5c8bc8a5e806b00b4002804d0696015c00e963f0069013600080e5000a000c28a84e51c21012e00e80459482015a020c00309a6021201ec0b7063d0016002802d806e00667968258800b0004016801d00ae02bc369825926da0064002803d00820cc453c40418002126c36786b1003a015c1a580e5275a042c97e403da9060d2c11d93c4800b0004358801d00ae0d2c07280030da629540028aa10da2125c08582bd0d7607ac54e40198002007402b80a501ca18ac0018019000a2a842c78293021a2a7200cc5250d62097424d92a700322a4c41a8abb0c7e048a016c003154600b4542800101ca2a5405783bf0cd100b60169543159500b6369802d06622a12016c0032dce2a8a015d1d51529002600083630006000407181d707ee041a001c003000200b43808723002e149c01584e504ee4592001c001005a1c0439180170a4e000c935803709ca02bc8b24003805a005c91a88b90e7600f44878009005646940d38002807b00240168701002e149c02d8e3d15d90026000802d0e021c8c314850f07e64f0c1bd817f001100b600080e5005a3cb401580f5213600b47968ac70c5200042878c65080208e41a6872300ed00d602586688063191cb22402f86960004a50807322220eda016cf2d005e09340d38037014a00ac00084e51c4200b43e3902b280a43fc780809b0a4a30fa016ce210002139401781a7006e00ac0169473049a30fc04d8d2f280a3cc401e402d8002388427281a7006200b43788179034e00042728e21006200b43788037005e00ac36994a1012a00d41da92a5168500d612694050002099ca5083db032606544ff8157053d00b601580012bd2412ca508095005a0ebc0904031800251cc01b402f806e00ac000802f0a1e520c2728e21162a14948af402f806e00ac0008031187e2c0c641802f0696502c272852521fd00c601580370062388400084e5034e00d40208b15057a40aca5080452d964ebca198196808b3254659839f15b1010671081a708ca00ac00084e50a4a413404a9150806b1bc41a591650a4a2c52018d4831646122c58a402b80620104068850f0002039401581a3006a1bc41a584e513a24a5400681a706be02bc88f40358082000401880d1014a143c01a926b008a1be2023c0010e45011636480c7252a162a015c045008e0104aa1802b01da000427280af205500ae0228047000200aa023c0410a1e0fe40008046808b0104000850f07f20114023c11b24d1011600095430e465a0402080e50a1e010c4e8904f0cce07a477a404380021392020c03101a201dc01ac0012a861c8a018c2cf07f2545400089f9069a550c01b80e5003a02bc2728acb0a4e43fa015c0af02f1007e391800c803b3cb4167801d00020a4400082cf006e039400f86ad003a13648c18e01111e45ec40b877127ca4a340158a7b14a22a0424d810880570b3c01b800101ca007c00e8117153e05040ea82c114dd007e00e82cf006e00040728aa706362a6412488010a3e00aa00ec9f9002e) (ReplayFast.packedGroup 6 0x538445488630c220004036824d006e0af405282cf1c0e2f7c9e88007003a3464192802304c6006c00b800913a200a421c8463209e3d8c8078147004e404c01d81c3036618cc2de8654804f0c04181847f0715002608f92bb0011008e18b94e1115a1cf431881270542160c29d836a803b001400c800f00da4c4c072800117be4f44003801f29c222a44318611006e0b3c171826b003609d431884e513a20514014843908c6413c812865504320f3436083210f96255450a8868800f13fc009400180020594088800500324c4c072801f29c222ac3c28be28003001400c931301ca000423180071c16007400f842129c210e412188ab1c921cec0c285430a4e3882010d4f300ed004e2728082801f002c030400d800a00341ad80ce8003274400089a4801335d40024003800a000c79680090042011c31a8063116e218c009802700fa003c32b40138042008c03380031e5a011c009823f00a60fac02740278042008c03380031e5a011c00986d92dce0cc4029402393f2000a010c0031e5a0914010807302ca05fc04c8091004e02e40158a35167e2a62010c00313f2000c9b680572916228491d8087048a494c0018f2d154e1b6401640098042008c0018f2d0db24e944fa816500124db402b948b010e2284553923b005b024453b80b9066213dc1f58a888013000c01089f502f605949d28261004616d479680190012026404880270172016401c802b8d6a00cc44e8a248047000c16280031e5a011c009823f24a205940bf8e2700cd00861628002803f069c00f8019008a149c82c401f8032069c29a80bc802f035406c8ef4802700cc032401187920f348ae4005800a14d40154005800a005c00980111525004e01695430026004404a8c8f02ce2c7a002c01309e2005caa1808b005a00440018bf502be05b4330800509e9005e00b80e5002613c40dc80a90059005e0088cf88027004c0088084802700440098f2d19f1004e4fc80110cd200b45fa8357041e004491a925f02a2323a008c011005a00ac34d80131e5a005c69086e1114245ec8dc81b910c1005e016802b1e5a004c0dc801106521a6c0af805c802700ac0508011002600b4015869b0dc222ac39d84d3158e069c9bb85450a4a118c3648cc0802700b4015869b19de1b82008c017002200b4015869b0026300caa186e117ca5a7c4504013802200bc0b2926c8023004401581b90a6a004a008c02d00561a6c29a86e1114245ec03780110dae01244fc8c2d251a535419c8207022e190ca7580310042008c00f402f805e005e024802d005614d434d80170dc222848bd89f9185a4a34a6a8117246a2f92017c02f005a00ac34d86e1114248ecaba402f805a00ac0178aa1034e4dda017c02b037200acaa180dc805700b4796807b020a27e4015402d808600b4aa18040805b0144017803d005a0222017c02f009a05fc01a404d8936010caa1804100a21ad403d8535034e020419b4043805e05940218f2d008214c40268e3b00690136026817f005d013601e8051011214d400b802d008100be0178f2d008100be8de803d005e01a4028802d885a00b2017c53500f60142014c4390052381a00dc0190019004e037804b22d5002e29a807a800b480c09840039e5a006c015800b002601548b981170032000c9ab93850009004e015804700360d5c92f88b5105601ac00980530a620e94259805a802700ac023801300a1002e023835700d600bc005805524be16e445a885100bd002e0358071008e0134017800b00ae01d404d806680eb01c4023804d005e002c02b82bd0d261ab41ab852d27ca534445a405f86b2016a015c01b012e00ac1ab805f00fe2a0c00d8097061a00ae03f80970d22006c046801100564c4c54482bd049201d445488a710be2144563961d2c32027203fc09700fe02349898691158e5184454885f022e12f4560408d9e5a023a03fc08d0036025c1ab805f00fe192411d838503c229c43138a930e0a2aca04bcf2d159619a403188b30e6e1b9c54a405d814214d400d806f012e0172046cf2d000a006c036808d011e0d5c0fb90e2811b01b40464061802e023200dca5d013e018452f86910035028629a8016813f3cb4531409d9cda2b02001c0190005026e36b8338812b4db401b40098012004203acacb008e30649728a3515722b2c35880471532135403a805713da16d472f4075953201d4167801100562b2c023823f0d52015c18d8a991cc22244803923724961cdc5538165138902461f48e4f0535023e058806e811b01bc008405d808e01745654001abf20002045c0dd10fa340a000c0010155020e000810081030004211407f800207b203ec0011b5d01ee000807c80f300040ed4077800236c203ac001068101ce000833e80e30004475406f80021c82036c00106a101ae0008ac880d3000469c406780022a92032c001146501860008a6080b7000454b405580022afa029c001150d01460008ac4809b0004477404b8002145a023c001159901160008d688087000465f40418002359a01ec001185500d60008d1e806300041a9402f80022ada016c00119ed00ae000834e803f1b5c11d83ff04c60a5a00ec0010a3900660009650802f00049ea400980020d52002c00101ed000e0538001805600bc989801f0002005ca50949b01ca0064133800516c2000c00e89c722b6))) (q (ReplayFast.packedGroup 3 0x4cc7a2915d029a004412986c12ba500260038001006e02941938037000e0c44072800104ce52840028019001e01b415e80210012005c17d807904d6079c2ee8c3b2942275c6e880c30095005ea50949b05c60094a528bb3024e03bc070804b08ba13f4952829f07b609da004c037057a003c0008021294200640368da50322064c8f68025024e4efa003cc0f01c9000600c80e50002069c70e400181ca000400280192626003c0368037057a007ca7088ab0f0a001c049826f04e601dc00d81a7006e0064007806d049a0b3c0c681650012404c180819a8013403ca0d87950f3e084a003c00f01ca00649898005003e) (q (ReplayFast.packedGroup 2 0x3c0368037057a00441bf8037057a003c0008011004201b400486bd002a5284a4d80e5000e006400b82e3001a046c1988dd0801b003407440179a32529409380e1277d0046002800100121af400a94a1293603941338019001e00dc16782ef0752055c0e881af23f200fc0748dc71b0e038400d8831062a) (ReplayFast.packedGroup 1 0xc0058001000a00644fc8012800b00140008f2d006e003c1a286d90032528413389f916c20ce490e8015138e37446e340018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39603 : (runProg 6 (evenMask 217) (s39603,get4 s39603 0) p39603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h87 h91 h96 h106 h111 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u107 := (R u43 Z2189 43)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39603 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R Z7388 u46 46),(R u1 Z9 1)⟩,⟨(R u91 (R u87 Z954 87) 91),Z4708,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1924,Z5561,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z6294,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3833,(R (R Z7629 u46 46) u64 64),(R u1 Z193 1)⟩,⟨Z1126,(R Z4854 u78 78),Z1126,Z1126⟩,⟨Z2061,(R Z5705 u124 124),Z2061,Z2061⟩,⟨(R u121 Z2938 121),(R (R Z6565 u30 30) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4166,(R Z7761 u30 30),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R Z5135 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2342 u111 111),Z5817,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3211,(R Z6843 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R Z650 u78 78),Z4522,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1720,(R Z5370 u124 124),Z1720,Z1720⟩,⟨Z2585,Z5998,Z2585,Z2585⟩,⟨Z3454,Z7126,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R Z7440 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R Z4756 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,(R Z5577 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z6354,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z251,Z3873,(R Z7655 u95 95),Z251⟩,⟨Z1182,(R (R Z4879 u78 78) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5730,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z6626 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z464,Z4266,(R (R (R Z7791 u46 46) u95 95) u111 111),Z464⟩,⟨(R Z1418 u27 27),(R (R Z5154 u106 106) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2403,(R Z5834 u120 120),Z2403,Z2403⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z6880 u46 46) u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4558 u106 106),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1765,Z5395,Z1765,Z1765⟩,⟨Z2636,(R Z6062 u30 30),Z2636,Z2636⟩,⟨Z3500,(R Z7151 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R Z7467 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4792 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,(R Z5664 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2844 117),(R Z6453 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z3986 u78 78),(R Z7687 u64 64),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1270 121),(R Z4897 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2195 43),(R Z5749 u120 120),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3072,(R Z6685 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z555 4),Z4376,(R Z7820 u111 111),(R u4 Z555 4)⟩,⟨Z1498,(R Z5180 u124 124),Z1498,Z1498⟩,⟨(R (R Z2477 u46 46) u64 64),Z5852,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3351,(R Z7021 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R Z4587 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z5414 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,Z6138,Z2677,Z2677⟩,⟨Z3566,Z7233,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3794,(R Z7511 u64 64),(R u68 Z165 68)⟩,⟨(R Z1102 u30 30),(R Z4824 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2029 u111 111),(R Z5689 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2917 57),Z6513,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4033 u78 78) u120 120),(R (R Z7731 u64 64) u111 111),(R u68 Z365 68)⟩,⟨Z1316,Z5103,Z1316,Z1316⟩,⟨Z2259,(R Z5773 u106 106),Z2259,Z2259⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6744 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4418,(R Z7844 u46 46),(R u68 Z592 68)⟩,⟨(R u32 Z1623 32),Z5335,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2504 u111 111),Z5868,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3412,(R Z7078 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z901,Z4672,Z901,Z901⟩,⟨(R u68 Z1864 68),Z5536,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R Z6222 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3614,(R Z7306 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3680,(R (R Z7394 u46 46) u64 64),(R u1 Z17 1)⟩,⟨Z970,(R Z4718 u120 120),Z970,Z970⟩,⟨(R Z1945 u46 46),Z5565,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),(R Z6310 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3840,(R Z7639 u46 46),(R u65 Z208 65)⟩,⟨(R u87 Z1158 87),(R Z4858 u78 78),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2077 u120 120),(R Z5710 u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2943 121),(R Z6578 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4174 u120 120),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z428 65)⟩,⟨(R u91 Z1387 91),Z5141,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2347 u111 111),Z5822,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3233 u64 64),(R (R Z6852 u46 46) u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z663,Z4532,Z663,Z663⟩,⟨Z1729,(R Z5375 u106 106),Z1729,Z1729⟩,⟨Z2602,(R Z6014 u46 46),Z2602,Z2602⟩,⟨Z3469,(R Z7132 u30 30),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,(R Z7447 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4761 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,(R (R Z5581 u120 120) u124 124),Z1971,Z1971⟩,⟨(R u117 Z2787 117),Z6374,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z270,Z3877,(R Z7663 u46 46),Z270⟩,⟨(R Z1205 u23 23),(R (R Z4885 u78 78) u120 120),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2140,Z5737,Z2140,Z2140⟩,⟨(R u121 Z2981 121),(R Z6642 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4282,(R (R (R Z7795 u64 64) u95 95) u111 111),(R Z490 u106 106)⟩,⟨Z1447,Z5167,Z1447,Z1447⟩,⟨Z2409,Z5838,Z2409,Z2409⟩,⟨Z3318,(R Z6914 u111 111),Z3318,Z3318⟩⟩,⟨⟨(R Z780 u15 15),(R Z4566 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1792,(R Z5399 u120 120),Z1792,Z1792⟩,⟨Z2648,Z6082,Z2648,Z2648⟩,⟨Z3527,(R Z7163 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3762,(R Z7478 u64 64),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),(R (R Z4796 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,(R (R Z5668 u106 106) u120 120),Z2003,Z2003⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6462,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z334,(R Z4001 u78 78),(R (R Z7701 u46 46) u95 95),Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4901 u78 78) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u43 Z2210 43),(R Z5761 u106 106),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3078 u64 64),(R Z6694 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4384 u106 106),(R Z7828 u46 46),(R u4 Z563 4)⟩,⟨Z1535,(R Z5184 u124 124),Z1535,Z1535⟩,⟨Z2492,Z5856,Z2492,Z2492⟩,⟨Z3357,(R Z7030 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z871,Z4630,Z871,Z871⟩,⟨(R u4 Z1836 4),(R Z5522 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2681,(R Z6154 u46 46),Z2681,Z2681⟩,⟨Z3581,(R Z7252 u30 30),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R Z7521 u64 64),(R u68 Z169 68)⟩,⟨Z1110,(R Z4841 u78 78),Z1110,Z1110⟩,⟨Z2036,Z5693,Z2036,Z2036⟩,⟨(R u57 Z2922 57),(R Z6518 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4040 u78 78) u124 124),(R Z7743 u30 30),(R u68 Z372 68)⟩,⟨Z1328,Z5108,Z1328,Z1328⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R Z5777 u106 106),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨Z3196,(R Z6769 u30 30),Z3196,Z3196⟩⟩,⟨⟨Z606,Z4482,(R (R Z7849 u46 46) u111 111),Z606⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5353 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5872 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,(R Z7086 u95 95),Z3420,Z3420⟩⟩,⟨⟨Z911,(R Z4679 u120 120),Z911,Z911⟩,⟨(R u53 Z1879 53),Z5540,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z6242,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3618,Z7338,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R Z7419 u46 46),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z4725 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1949 u46 46),(R Z5569 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2755 53),Z6330,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z225,Z3859,(R Z7644 u30 30),Z225⟩,⟨(R u87 Z1167 87),(R (R Z4863 u78 78) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2081 u120 120),(R (R Z5714 u106 106) u124 124),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2947 57),(R (R Z6598 u64 64) u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4179 u124 124),(R (R Z7775 u64 64) u95 95),Z440⟩,⟨(R u91 Z1391 91),(R Z5145 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,Z5826,Z2388,Z2388⟩,⟨(R Z3258 u111 111),(R Z6860 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4540 u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1741,(R (R Z5379 u106 106) u124 124),Z1741,Z1741⟩,⟨Z2609,Z6030,Z2609,Z2609⟩,⟨Z3477,(R (R Z7136 u30 30) u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R Z7451 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4765 u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,(R Z5585 u124 124),Z1975,Z1975⟩,⟨Z2806,(R Z6398 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z279 u78 78),Z3881,(R Z7674 u46 46),(R Z279 u78 78)⟩,⟨Z1235,(R Z4889 u78 78),Z1235,Z1235⟩,⟨(R Z2157 u46 46),Z5741,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u43 Z3002 43) 57),(R Z6658 u46 46),(R u57 (R u43 Z3002 43) 57),(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4302 u124 124),Z7810,(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1470 u30 30),Z5171,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u43 Z2418 43),(R Z5843 u120 120),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3323,(R Z6972 u30 30),Z3323,Z3323⟩⟩,⟨⟨Z811,(R (R Z4575 u106 106) u120 120),Z811,Z811⟩,⟨Z1814,Z5403,Z1814,Z1814⟩,⟨Z2663,(R Z6098 u64 64),Z2663,Z2663⟩,⟨Z3533,(R (R Z7169 u46 46) u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3778,(R (R Z7483 u46 46) u111 111),(R u4 Z155 4)⟩,⟨Z1079,(R Z4815 u78 78),Z1079,Z1079⟩,⟨Z2010,Z5680,Z2010,Z2010⟩,⟨Z2872,(R Z6480 u46 46),Z2872,Z2872⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4010 u78 78) u106 106),(R Z7711 u64 64),(R u4 Z341 4)⟩,⟨Z1290,Z5076,Z1290,Z1290⟩,⟨Z2242,(R (R Z5765 u106 106) u124 124),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6702 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4404,(R Z7834 u111 111),(R u68 Z577 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5190 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2496,(R Z5860 u124 124),Z2496,Z2496⟩,⟨Z3376,(R Z7036 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z885,Z4642,Z885,Z885⟩,⟨(R u68 Z1851 68),Z5527,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2696,Z6174,Z2696,Z2696⟩,⟨Z3589,(R Z7275 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3823,(R Z7542 u46 46),(R u68 Z173 68)⟩,⟨Z1117,(R (R Z4845 u78 78) u120 120),Z1117,Z1117⟩,⟨Z2044,Z5697,Z2044,Z2044⟩,⟨(R u57 Z2929 57),(R Z6530 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4044 u78 78),(R Z7749 u30 30),(R u68 Z379 68)⟩,⟨Z1332,(R Z5112 u124 124),Z1332,Z1332⟩,⟨Z2295,(R Z5781 u106 106),Z2295,Z2295⟩,⟨Z3200,(R Z6789 u46 46),Z3200,Z3200⟩⟩,⟨⟨Z619,(R Z4502 u124 124),Z619,Z619⟩,⟨(R u65 Z1689 65),Z5358,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5966,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,(R Z7108 u30 30),Z3427,Z3427⟩⟩,⟨⟨Z916,Z4690,Z916,Z916⟩,⟨(R u117 Z1903 117),(R Z5545 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z6262,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,(R (R Z7353 u30 30) u95 95),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7430 u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4730,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,(R Z5573 u120 120),Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z6342,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z244,Z3863,(R (R Z7648 u30 30) u46 46),Z244⟩,⟨(R u87 Z1178 87),(R (R Z4867 u78 78) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u57 Z2089 57),Z5726,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),Z6610,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z456,Z4186,(R (R Z7786 u64 64) u95 95),Z456⟩,⟨(R u32 Z1406 32),(R Z5150 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2398 u78 78),Z5830,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3293,(R Z6875 u111 111),Z3293,Z3293⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4549,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1761,Z5391,Z1761,Z1761⟩,⟨Z2622,Z6046,Z2622,Z2622⟩,⟨Z3491,Z7147,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,(R (R Z7458 u95 95) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4787 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1982,(R Z5659 u120 120),Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z6430,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3885,(R (R Z7682 u46 46) u111 111),(R Z303 u15 15)⟩,⟨(R u57 Z1254 57),(R Z4893 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2162 u46 46),Z5745,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3036 121),(R Z6670 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,Z4310,(R (R Z7814 u46 46) u64 64),Z546⟩,⟨Z1481,Z5176,Z1481,Z1481⟩,⟨Z2461,(R Z5848 u120 120),Z2461,Z2461⟩,⟨Z3333,(R (R Z7006 u95 95) u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4580 u106 106) u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1818,(R Z5408 u120 120),Z1818,Z1818⟩,⟨Z2668,Z6118,Z2668,Z2668⟩,⟨Z3550,(R Z7198 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3784,(R (R Z7487 u64 64) u111 111),(R u68 Z161 68)⟩,⟨(R Z1097 u30 30),(R Z4820 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2025 u111 111),(R Z5684 u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2883 u64 64),(R Z6494 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4020 u78 78),(R Z7726 u64 64),(R u4 Z351 4)⟩,⟨(R Z1310 u30 30),Z5081,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u43 Z2248 43),(R Z5769 u106 106),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6728 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4408 u120 120),(R (R Z7839 u46 46) u64 64),(R u68 Z586 68)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u27 27),Z5329,(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z1579 u15 15) u23 23) u27 27)⟩,⟨Z2500,(R Z5864 u120 120),Z2500,Z2500⟩,⟨Z3385,(R Z7067 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z894,Z4648,Z894,Z894⟩,⟨(R u68 Z1859 68),Z5531,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),Z6206,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3595,(R Z7290 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3829,(R Z7574 u46 46),(R u1 Z180 1)⟩,⟨Z1122,(R (R Z4849 u78 78) u106 106),Z1122,Z1122⟩,⟨Z2055,Z5701,Z2055,Z2055⟩,⟨(R u121 Z2933 121),(R Z6550 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4126,(R (R Z7756 u30 30) u111 111),(R u1 Z398 1)⟩,⟨Z1337,Z5130,Z1337,Z1337⟩,⟨(R Z2320 u46 46),(R (R Z5785 u106 106) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3206,(R Z6825 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z638 79),Z4510,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1700 65),Z5365,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2573,Z5982,Z2573,Z2573⟩,⟨Z3443,(R Z7118 u30 30),Z3443,Z3443⟩⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R Z4695 u120 120),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u117 Z1911 117),(R Z5549 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2740 117),(R Z6278 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3642,(R (R Z7366 u46 46) u95 95),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R Z7391 u64 64),(R u1 Z12 1)⟩,⟨(R u87 Z956 87),(R (R Z4710 u120 120) u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1925,(R Z5562 u120 120),Z1925,Z1925⟩,⟨(R u117 Z2747 117),Z6298,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3835,(R (R Z7631 u64 64) u111 111),(R u65 Z202 65)⟩,⟨Z1127,(R (R Z4855 u78 78) u120 120),Z1127,Z1127⟩,⟨Z2065,(R Z5706 u124 124),Z2065,Z2065⟩,⟨(R u121 Z2939 121),(R (R Z6566 u30 30) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4168,(R (R Z7762 u30 30) u64 64),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),Z5137,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2344 u111 111),(R Z5819 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3230,(R (R Z6844 u30 30) u46 46),Z3230,Z3230⟩⟩,⟨⟨Z653,Z4524,Z653,Z653⟩,⟨Z1723,Z5371,Z1723,Z1723⟩,⟨Z2599,Z6002,Z2599,Z2599⟩,⟨Z3455,(R Z7127 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R Z7441 u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R Z4757 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,(R Z5578 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2784 117),Z6358,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z254,Z3874,(R (R Z7656 u46 46) u95 95),Z254⟩,⟨(R u32 Z1197 32),(R (R Z4880 u78 78) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2128 121),Z5731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2956 57),Z6630,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z469,Z4272,(R (R Z7792 u46 46) u95 95),Z469⟩,⟨(R u91 Z1422 91),(R Z5156 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2404,(R Z5835 u124 124),Z2404,Z2404⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z6882 u64 64) u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z758,(R Z4559 u106 106),Z758,Z758⟩,⟨(R u43 Z1776 43),Z5396,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨Z2639,Z6070,Z2639,Z2639⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,(R Z7471 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4793 u78 78),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1998,(R Z5665 u106 106),Z1998,Z1998⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6454 u30 30),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z3988 u78 78),(R (R Z7693 u30 30) u46 46),(R u79 Z322 79)⟩,⟨(R u121 Z1271 121),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2196 43),(R Z5750 u124 124),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R Z3073 u64 64),(R Z6686 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4378,(R Z7822 u64 64),(R u4 Z557 4)⟩,⟨(R Z1499 u95 95),Z5181,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5853 u120 120),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3352,(R Z7023 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R Z4588 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R Z5416 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,Z6142,Z2678,Z2678⟩,⟨Z3568,(R Z7234 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3799,(R Z7512 u30 30),(R u68 Z166 68)⟩,⟨Z1104,(R Z4825 u78 78),Z1104,Z1104⟩,⟨Z2030,(R Z5690 u124 124),Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z6514,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4035 u78 78) u120 120),(R (R (R Z7737 u30 30) u46 46) u95 95),(R u68 Z366 68)⟩,⟨Z1325,Z5104,Z1325,Z1325⟩,⟨Z2268,(R Z5774 u106 106),Z2268,Z2268⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6745 u111 111),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z595,Z4419,(R (R Z7845 u46 46) u64 64),Z595⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z5336 u120 120),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R Z2505 u111 111),(R (R Z5869 u120 120) u124 124),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3413,(R Z7081 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z903,Z4674,Z903,Z903⟩,⟨Z1865,Z5537,Z1865,Z1865⟩,⟨(R u53 Z2725 53),Z6226,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3615,(R Z7316 u46 46),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R (R Z7396 u64 64) u111 111),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4720 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1946 u46 46),Z5566,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2752 117),Z6318,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3841,(R Z7640 u111 111),(R u65 Z212 65)⟩,⟨(R u87 Z1161 87),(R (R Z4860 u78 78) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2078,(R Z5711 u106 106),Z2078,Z2078⟩,⟨(R u121 Z2944 121),(R (R Z6586 u46 46) u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4175 u120 120),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u65 Z430 65)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5142,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2376,Z5823,Z2376,Z2376⟩,⟨(R Z3234 u64 64),(R (R Z6853 u95 95) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4534,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1734,(R Z5376 u106 106),Z1734,Z1734⟩,⟨Z2606,(R Z6018 u111 111),Z2606,Z2606⟩,⟨Z3470,(R (R Z7133 u30 30) u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R Z7448 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4762 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,(R Z5582 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2788 117),Z6382,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3878,(R Z7666 u64 64),(R Z275 u78 78)⟩,⟨(R u87 Z1209 87),(R (R Z4886 u78 78) u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2145,Z5738,Z2145,Z2145⟩,⟨Z2999,Z6646,Z2999,Z2999⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4290,(R (R Z7796 u64 64) u95 95),(R (R Z491 u78 78) u106 106)⟩,⟨Z1458,(R Z5168 u120 120),Z1458,Z1458⟩,⟨(R u43 Z2412 43),(R Z5839 u120 120),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3319,(R Z6916 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z791 79),(R Z4570 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1797,(R Z5400 u124 124),Z1797,Z1797⟩,⟨Z2649,(R Z6086 u46 46),Z2649,Z2649⟩,⟨Z3528,(R Z7166 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,(R Z7479 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4797 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,(R (R Z5669 u106 106) u124 124),Z2004,Z2004⟩,⟨Z2865,Z6470,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z335 4),(R Z4003 u78 78),(R (R Z7702 u95 95) u111 111),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R Z4902 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2212 43),(R Z5762 u106 106),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6697 u46 46) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4398,(R (R Z7829 u46 46) u64 64),(R u4 Z564 4)⟩,⟨Z1544,Z5186,Z1544,Z1544⟩,⟨Z2493,(R (R Z5857 u120 120) u124 124),Z2493,Z2493⟩,⟨Z3359,(R (R Z7031 u46 46) u111 111),Z3359,Z3359⟩⟩,⟨⟨Z877,(R Z4634 u120 120),Z877,Z877⟩,⟨(R u4 Z1837 4),Z5524,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2683,(R Z6158 u111 111),Z2683,Z2683⟩,⟨Z3585,(R (R Z7254 u30 30) u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3806,(R (R Z7522 u30 30) u95 95),(R u68 Z170 68)⟩,⟨Z1113,(R Z4842 u78 78),Z1113,Z1113⟩,⟨Z2038,(R Z5694 u120 120),Z2038,Z2038⟩,⟨(R u57 Z2926 57),(R Z6519 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4041 u78 78),(R (R Z7744 u30 30) u46 46),(R u68 Z373 68)⟩,⟨Z1329,Z5109,Z1329,Z1329⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z5778 u106 106),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3197,(R Z6775 u46 46),Z3197,Z3197⟩⟩,⟨⟨Z607,Z4490,(R (R (R Z7850 u46 46) u64 64) u111 111),Z607⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5355,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5954,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3422,(R Z7091 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z913,(R Z4682 u124 124),Z913,Z913⟩,⟨(R u53 Z1885 53),Z5541,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),Z6246,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3619,(R Z7339 u46 46),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7422 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R Z4726 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1950 u46 46),Z5570,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2756 53),(R Z6334 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z228,Z3860,(R Z7645 u30 30),Z228⟩,⟨(R u87 Z1174 87),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2082 u120 120),(R Z5715 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2948 57),(R (R Z6600 u64 64) u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z447,(R Z4180 u124 124),(R Z7777 u95 95),Z447⟩,⟨(R (R u91 Z1392 91) u95 95),Z5146,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2395 u106 106),Z5827,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3259 u95 95),(R Z6862 u64 64),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4542 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1744,(R Z5380 u106 106),Z1744,Z1744⟩,⟨Z2610,Z6034,Z2610,Z2610⟩,⟨Z3481,(R (R Z7141 u46 46) u95 95),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,(R (R Z7452 u30 30) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4766 u78 78),Z1023,Z1023⟩,⟨Z1976,Z5586,Z1976,Z1976⟩,⟨(R u53 Z2807 53),Z6402,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3882,(R Z7677 u64 64),(R Z280 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z4890 u78 78) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),Z5742,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3010 57),(R Z6662 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4303 u124 124),(R Z7811 u64 64),(R u91 Z522 91)⟩,⟨(R Z1471 u30 30),Z5172,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2425 u15 15),(R Z5844 u124 124),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3325,(R Z6981 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4576 u106 106) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),(R Z5404 u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2665,(R Z6100 u64 64),Z2665,Z2665⟩,⟨Z3534,(R (R Z7171 u64 64) u111 111),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,(R Z7484 u46 46),(R u4 Z157 4)⟩,⟨Z1082,(R (R Z4816 u78 78) u106 106),Z1082,Z1082⟩,⟨Z2013,Z5681,Z2013,Z2013⟩,⟨Z2878,Z6486,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4011 u78 78) u106 106),(R Z7719 u46 46),(R u4 Z345 4)⟩,⟨Z1291,Z5077,Z1291,Z1291⟩,⟨(R u43 Z2243 43),(R Z5766 u106 106),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6705 u64 64) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4405 u120 120),(R Z7836 u64 64),(R u68 Z580 68)⟩,⟨(R Z1551 u78 78),(R Z5191 u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2497,(R Z5861 u124 124),Z2497,Z2497⟩,⟨Z3380,(R Z7049 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z887,Z4644,Z887,Z887⟩,⟨(R u68 Z1853 68),(R Z5528 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6178,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3591,(R Z7280 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3826,(R Z7562 u46 46),(R u68 Z174 68)⟩,⟨Z1119,(R (R Z4846 u78 78) u124 124),Z1119,Z1119⟩,⟨Z2046,(R Z5698 u120 120),Z2046,Z2046⟩,⟨(R u121 Z2930 121),(R Z6538 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,(R Z4046 u78 78),(R (R Z7751 u30 30) u111 111),Z387⟩,⟨Z1334,Z5114,Z1334,Z1334⟩,⟨(R Z2316 u46 46),(R Z5782 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3202,(R Z6790 u111 111),Z3202,Z3202⟩⟩,⟨⟨(R Z620 u15 15),(R Z4503 u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1692 65),(R Z5360 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5970,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3428,Z7111,Z3428,Z3428⟩⟩,⟨⟨Z917,Z4692,Z917,Z917⟩,⟨(R u117 Z1905 117),(R Z5546 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z6266,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3637,(R (R Z7358 u30 30) u46 46),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R Z7431 u111 111),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4732,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,(R Z5574 u124 124),Z1961,Z1961⟩,⟨(R u53 Z2760 53),(R Z6346 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z248,Z3864,(R (R Z7649 u30 30) u111 111),Z248⟩,⟨(R (R u87 Z1179 87) u95 95),(R Z4876 u78 78),(R (R u87 Z1179 87) u95 95),(R (R u87 Z1179 87) u95 95)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5727,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2952 57),(R Z6614 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z459,Z4187,(R (R Z7787 u46 46) u95 95),Z459⟩,⟨(R u32 Z1407 32),(R Z5151 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5831,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z6877 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4550,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R Z1762 u106 106),Z5392,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,Z6050,Z2623,Z2623⟩,⟨Z3493,(R Z7148 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,(R (R Z7460 u64 64) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4788 u78 78),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1984,(R Z5660 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R Z6434 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3886,(R Z7683 u46 46),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1256 u27 27),(R (R Z4894 u78 78) u120 120),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u43 Z2190 43),Z5746,(R u43 Z2190 43),(R u43 Z2190 43)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6674 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4311,(R (R Z7816 u64 64) u111 111),(R u4 Z548 4)⟩,⟨(R Z1495 u95 95),Z5177,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2463,(R Z5849 u120 120),Z2463,Z2463⟩,⟨Z3337,(R (R Z7008 u64 64) u95 95),Z3337,Z3337⟩⟩,⟨⟨Z833,(R Z4582 u106 106),Z833,Z833⟩,⟨(R u4 Z1822 4),(R Z5409 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z6122,Z2671,Z2671⟩,⟨Z3555,(R Z7199 u111 111),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R Z7488 u64 64),(R u68 Z162 68)⟩,⟨(R Z1098 u30 30),(R Z4821 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2026,Z5685,Z2026,Z2026⟩,⟨(R Z2884 u64 64),Z6502,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4026 u78 78),(R (R Z7727 u46 46) u111 111),(R u4 Z352 4)⟩,⟨(R Z1311 u30 30),Z5082,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u43 Z2252 43),(R (R Z5770 u106 106) u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3158,Z6737,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z587 68),(R Z4410 u124 124),(R (R Z7841 u64 64) u111 111),(R u68 Z587 68)⟩,⟨(R u32 Z1611 32),(R Z5330 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2501 u111 111),(R Z5865 u120 120),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3386,Z7071,Z3386,Z3386⟩⟩,⟨⟨Z895,(R Z4662 u124 124),Z895,Z895⟩,⟨(R u68 Z1860 68),(R Z5532 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6210,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3596,(R (R Z7291 u64 64) u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3830,(R Z7577 u64 64),(R u1 Z181 1)⟩,⟨Z1123,(R Z4851 u78 78),Z1123,Z1123⟩,⟨Z2056,(R (R Z5702 u120 120) u124 124),Z2056,Z2056⟩,⟨(R u121 Z2934 121),(R (R Z6554 u30 30) u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4134,(R (R Z7758 u30 30) u64 64),(R u1 Z402 1)⟩,⟨Z1338,Z5131,Z1338,Z1338⟩,⟨Z2321,(R (R Z5786 u106 106) u124 124),Z2321,Z2321⟩,⟨Z3207,(R Z6826 u111 111),Z3207,Z3207⟩⟩,⟨⟨(R u79 Z639 79),Z4511,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u65 Z1703 65),Z5366,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z5986,Z2576,Z2576⟩,⟨Z3446,(R Z7119 u95 95),Z3446,Z3446⟩⟩,⟨⟨(R u91 Z945 91),(R Z4698 u124 124),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1913 117),(R Z5550 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),(R Z6282 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3644,(R Z7373 u46 46),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R (R Z7392 u46 46) u111 111),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R (R Z4712 u120 120) u124 124),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1928,(R Z5563 u124 124),Z1928,Z1928⟩,⟨(R u117 Z2748 117),Z6302,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3837,(R Z7633 u30 30),(R u65 Z206 65)⟩,⟨Z1128,(R (R Z4856 u78 78) u124 124),Z1128,Z1128⟩,⟨Z2067,Z5707,Z2067,Z2067⟩,⟨(R u121 Z2940 121),(R (R Z6568 u30 30) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4170,(R (R (R Z7763 u30 30) u46 46) u111 111),(R u65 Z424 65)⟩,⟨(R u91 Z1377 91),(R Z5138 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2345 u111 111),(R Z5820 u124 124),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3231,(R (R Z6845 u30 30) u111 111),Z3231,Z3231⟩⟩,⟨⟨Z654,Z4526,Z654,Z654⟩,⟨Z1724,Z5372,Z1724,Z1724⟩,⟨Z2600,Z6006,Z2600,Z2600⟩,⟨Z3456,(R Z7129 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7443 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R (R Z4758 u78 78) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,Z5579,Z1968,Z1968⟩,⟨(R u117 Z2785 117),(R Z6362 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z258,Z3875,(R (R Z7657 u95 95) u111 111),Z258⟩,⟨(R u32 Z1200 32),(R Z4881 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5734 u120 120),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2977 121),Z6634,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4274 u106 106),(R (R (R Z7793 u46 46) u64 64) u95 95),(R Z487 u78 78)⟩,⟨(R u91 Z1423 91),Z5165,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u43 Z2406 43),(R Z5836 u124 124),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z6883 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4562 u106 106),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u43 Z1782 43),Z5397,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2646,Z6074,Z2646,Z2646⟩,⟨Z3503,(R Z7159 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3760,(R Z7475 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4794 u78 78),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2001,(R Z5666 u106 106),Z2001,Z2001⟩,⟨(R u117 Z2846 117),(R Z6455 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u87 Z323 87),(R Z3994 u78 78),(R (R Z7696 u30 30) u64 64),(R u87 Z323 87)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4899 u78 78) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u43 Z2198 43),(R Z5751 u124 124),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R Z3074 u64 64),(R Z6688 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4380,(R Z7824 u111 111),(R u4 Z560 4)⟩,⟨Z1531,Z5182,Z1531,Z1531⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5854 u124 124),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3353,(R Z7026 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z859,Z4626,Z859,Z859⟩,⟨(R u4 Z1833 4),Z5417,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2679,Z6146,Z2679,Z2679⟩,⟨Z3569,(R Z7237 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3800,(R Z7513 u95 95),(R u68 Z167 68)⟩,⟨Z1107,(R Z4838 u78 78),Z1107,Z1107⟩,⟨Z2032,Z5691,Z2032,Z2032⟩,⟨(R u57 Z2920 57),Z6515,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4036 u78 78) u120 120),(R (R (R Z7738 u30 30) u95 95) u111 111),(R u68 Z367 68)⟩,⟨Z1326,(R Z5105 u106 106),Z1326,Z1326⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R Z5775 u106 106) u120 120),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6747 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z599,Z4420,(R (R Z7847 u64 64) u111 111),Z599⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5339,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2507,(R (R Z5870 u120 120) u124 124),Z2507,Z2507⟩,⟨Z3415,Z7084,Z3415,Z3415⟩⟩,⟨⟨Z905,Z4676,Z905,Z905⟩,⟨Z1871,(R Z5538 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6234,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3616,(R Z7328 u46 46),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7397 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R Z4722 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1947,Z5567,Z1947,Z1947⟩,⟨Z2753,Z6322,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),Z3854,(R Z7642 u64 64),(R u65 Z218 65)⟩,⟨(R u87 Z1162 87),(R (R Z4861 u78 78) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2079 u120 120),(R Z5712 u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2945 121),(R (R Z6590 u95 95) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4177 u124 124),(R (R Z7768 u30 30) u64 64),(R u65 Z431 65)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5143,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2377,(R Z5824 u120 120),Z2377,Z2377⟩,⟨(R Z3235 u64 64),(R (R Z6855 u64 64) u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4536,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1735,(R Z5377 u106 106),Z1735,Z1735⟩,⟨Z2607,Z6022,Z2607,Z2607⟩,⟨Z3471,(R (R Z7134 u30 30) u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R (R Z7449 u30 30) u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4763 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R Z5583 u120 120),Z1973,Z1973⟩,⟨(R u117 Z2789 117),(R Z6386 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3879,(R Z7672 u64 64),(R Z276 u78 78)⟩,⟨(R u87 Z1211 87),(R Z4887 u78 78),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2151,(R Z5739 u120 120),Z2151,Z2151⟩,⟨(R u57 Z3000 57),(R Z6650 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4294,Z7797,(R (R Z492 u78 78) u106 106)⟩,⟨Z1464,(R Z5169 u124 124),Z1464,Z1464⟩,⟨(R u43 Z2413 43),(R Z5840 u124 124),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3321,(R Z6958 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4573 u106 106) u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1803,Z5401,Z1803,Z1803⟩,⟨Z2660,(R Z6090 u111 111),Z2660,Z2660⟩,⟨Z3530,(R (R Z7167 u46 46) u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,(R Z7480 u111 111),(R u4 Z153 4)⟩,⟨Z1076,(R Z4798 u78 78),Z1076,Z1076⟩,⟨Z2007,(R Z5670 u106 106),Z2007,Z2007⟩,⟨Z2869,Z6474,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z339 4),(R Z4008 u78 78),(R (R Z7704 u64 64) u95 95),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z4903 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2213 43),(R Z5763 u106 106),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6698 u46 46) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4400,(R (R Z7831 u64 64) u111 111),(R u4 Z566 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5187 u120 120) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2494,(R Z5858 u120 120),Z2494,Z2494⟩,⟨Z3373,(R (R Z7033 u46 46) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z879,(R Z4635 u120 120),Z879,Z879⟩,⟨(R u4 Z1838 4),Z5525,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2690,Z6162,Z2690,Z2690⟩,⟨Z3586,(R (R Z7256 u30 30) u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3808,(R (R Z7530 u30 30) u64 64),(R u68 Z171 68)⟩,⟨Z1114,(R Z4843 u78 78),Z1114,Z1114⟩,⟨Z2040,(R Z5695 u124 124),Z2040,Z2040⟩,⟨(R u57 Z2927 57),Z6526,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4042 u78 78),(R Z7746 u30 30),(R u68 Z377 68)⟩,⟨Z1330,Z5110,Z1330,Z1330⟩,⟨(R (R Z2293 u107 107) u124 124),(R (R Z5779 u106 106) u120 120),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3198,(R Z6778 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z609,Z4494,(R (R Z7852 u64 64) u111 111),Z609⟩,⟨(R u1 Z1663 1),Z5356,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5958,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3424,(R Z7094 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z914,(R Z4683 u124 124),Z914,Z914⟩,⟨(R u53 Z1891 53),(R Z5543 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),Z6250,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,(R Z7342 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7424 u30 30),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4727 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1951,Z5571,Z1951,Z1951⟩,⟨(R u53 Z2757 53),(R Z6336 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z242,Z3861,(R Z7646 u30 30),Z242⟩,⟨(R (R u87 Z1176 87) u95 95),(R (R (R Z4865 u78 78) u106 106) u124 124),(R (R u87 Z1176 87) u95 95),(R (R u87 Z1176 87) u95 95)⟩,⟨Z2083,(R Z5716 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2949 57),Z6602,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z450,Z4182,(R (R Z7779 u95 95) u111 111),Z450⟩,⟨(R (R u91 Z1393 91) u95 95),Z5147,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5828 u120 120),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3261 u95 95) u111 111),(R Z6873 u64 64),(R (R Z3261 u95 95) u111 111),(R (R Z3261 u95 95) u111 111)⟩⟩,⟨⟨(R u79 Z736 79),Z4546,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1750,(R Z5381 u106 106),Z1750,Z1750⟩,⟨Z2611,Z6038,Z2611,Z2611⟩,⟨Z3488,(R (R Z7142 u95 95) u111 111),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,(R Z7456 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4767 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1977,(R Z5653 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2808 53),Z6418,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,Z3883,(R Z7678 u46 46),Z281⟩,⟨(R u57 Z1244 57),(R (R Z4891 u78 78) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2160,(R Z5743 u120 120),Z2160,Z2160⟩,⟨(R u57 (R u43 Z3011 43) 57),Z6666,(R u57 (R u43 Z3011 43) 57),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4306,(R (R Z7812 u46 46) u111 111),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1472 u30 30),(R Z5174 u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,Z5846,Z2454,Z2454⟩,⟨Z3327,(R Z6991 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4578 u106 106) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),(R Z5405 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2666,Z6110,Z2666,Z2666⟩,⟨Z3546,(R Z7172 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3782,(R (R Z7485 u46 46) u64 64),(R u4 Z158 4)⟩,⟨Z1088,(R Z4818 u78 78),Z1088,Z1088⟩,⟨Z2016,Z5682,Z2016,Z2016⟩,⟨(R Z2880 u64 64),(R Z6490 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4012 u78 78) u106 106),(R Z7722 u64 64),(R u4 Z346 4)⟩,⟨Z1296,(R Z5078 u106 106),Z1296,Z1296⟩,⟨(R u43 Z2245 43),(R Z5767 u106 106),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6706 u64 64) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4406 u120 120),(R (R Z7837 u46 46) u111 111),(R u68 Z581 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5192,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2498,Z5862,Z2498,Z2498⟩,⟨Z3382,(R Z7058 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z888,Z4645,Z888,Z888⟩,⟨(R u68 Z1854 68),(R Z5529 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6194 u30 30),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3593,(R Z7288 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z175,Z3827,(R (R Z7565 u64 64) u111 111),Z175⟩,⟨Z1120,(R Z4847 u78 78),Z1120,Z1120⟩,⟨Z2052,(R Z5699 u124 124),Z2052,Z2052⟩,⟨(R u121 Z2931 121),(R Z6542 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4047 u78 78),(R (R Z7753 u30 30) u64 64),(R u1 Z389 1)⟩,⟨Z1335,Z5127,Z1335,Z1335⟩,⟨(R Z2318 u46 46),(R (R (R Z5783 u106 106) u120 120) u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3204,(R Z6792 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R Z621 u15 15),Z4506,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1694 65),Z5362,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5974,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3430,(R Z7114 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z4693 u120 120),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u117 Z1907 117),(R (R Z5547 u106 106) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z6270,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3639,(R Z7360 u30 30),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R Z7433 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z4752 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,Z5575,Z1962,Z1962⟩,⟨(R u53 Z2761 53),(R Z6348 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z249,Z3866,(R Z7650 u30 30),Z249⟩,⟨(R (R u87 Z1180 87) u95 95),(R Z4877 u78 78),(R (R u87 Z1180 87) u95 95),(R (R u87 Z1180 87) u95 95)⟩,⟨(R u57 Z2100 57),(R Z5728 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2953 57),(R Z6618 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z461,Z4188,(R (R Z7788 u95 95) u111 111),Z461⟩,⟨(R u32 Z1412 32),(R Z5152 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5832 u120 120) u124 124),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z6878 u46 46) u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4551,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R Z1763 u106 106),(R Z5393 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2634,Z6054,Z2634,Z2634⟩,⟨Z3495,(R Z7149 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3753,(R Z7464 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4789 u78 78) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1985,Z5661,Z1985,Z1985⟩,⟨(R u53 Z2820 53),Z6442,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z3979 u78 78),(R (R Z7684 u46 46) u64 64),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4895 u78 78) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u43 Z2191 43),(R (R Z5747 u120 120) u124 124),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6678 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4312,Z7818,(R u4 Z551 4)⟩,⟨(R Z1496 u95 95),Z5178,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2472,(R Z5850 u124 124),Z2472,Z2472⟩,⟨Z3339,(R Z7015 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),(R Z4585 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z5411,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,Z6126,Z2672,Z2672⟩,⟨Z3563,(R Z7224 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R Z7502 u30 30),(R u68 Z163 68)⟩,⟨(R Z1100 u30 30),(R (R Z4822 u78 78) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2027 u111 111),Z5686,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2885 u64 64),Z6506,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4031 u78 78),(R Z7728 u46 46),(R u4 Z353 4)⟩,⟨(R Z1313 u30 30),(R Z5084 u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2254,(R (R Z5771 u106 106) u124 124),Z2254,Z2254⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6738 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4412 u124 124),(R Z7842 u64 64),(R u68 Z589 68)⟩,⟨(R u32 Z1612 32),Z5332,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2502 u111 111),(R Z5866 u124 124),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3388,(R Z7072 u30 30),Z3388,Z3388⟩⟩,⟨⟨Z897,(R Z4664 u124 124),Z897,Z897⟩,⟨(R u68 Z1862 68),Z5534,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6214,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3610,(R Z7297 u30 30),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3831,(R (R Z7588 u30 30) u95 95),(R u1 Z182 1)⟩,⟨Z1124,(R Z4852 u78 78),Z1124,Z1124⟩,⟨Z2058,(R Z5703 u120 120),Z2058,Z2058⟩,⟨(R u121 Z2936 121),(R Z6561 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4146,(R (R Z7759 u30 30) u46 46),(R u65 Z415 65)⟩,⟨Z1339,Z5132,Z1339,Z1339⟩,⟨Z2328,(R (R Z5787 u106 106) u124 124),Z2328,Z2328⟩,⟨Z3208,(R Z6828 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z640 79),Z4512,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1712,Z5367,Z1712,Z1712⟩,⟨Z2581,(R Z5990 u30 30),Z2581,Z2581⟩,⟨Z3451,Z7123,Z3451,Z3451⟩⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z4706,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨(R u117 Z1914 117),Z5559,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6286,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3651,(R Z7376 u64 64),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R Z7393 u46 46),(R u1 Z15 1)⟩,⟨(R u91 (R u87 Z961 87) 91),(R Z4714 u120 120),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1937,Z5564,Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z6306,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3839,Z7638,(R u65 Z207 65)⟩,⟨(R u87 Z1156 87),(R Z4857 u78 78),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2071,(R Z5709 u106 106),Z2071,Z2071⟩,⟨(R u121 Z2942 121),(R Z6570 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4173 u120 120),(R (R Z7764 u30 30) u46 46),(R u65 Z427 65)⟩,⟨(R u91 Z1381 91),Z5140,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2346,Z5821,Z2346,Z2346⟩,⟨(R Z3232 u64 64),(R (R Z6847 u30 30) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z657,Z4530,Z657,Z657⟩,⟨Z1726,(R Z5374 u106 106),Z1726,Z1726⟩,⟨Z2601,Z6010,Z2601,Z2601⟩,⟨Z3458,(R Z7130 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R Z7445 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4760 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,Z5580,Z1969,Z1969⟩,⟨(R u117 Z2786 117),Z6370,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z264,Z3876,(R (R Z7659 u64 64) u95 95),Z264⟩,⟨(R u32 Z1202 32),(R Z4882 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2138,(R Z5735 u124 124),Z2138,Z2138⟩,⟨(R u121 Z2979 121),(R Z6638 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4275 u106 106),(R (R Z7794 u95 95) u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5166,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u43 Z2407 43),Z5837,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3317,(R Z6900 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u32 Z774 32),(R Z4564 u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1788,Z5398,Z1788,Z1788⟩,⟨Z2647,Z6078,Z2647,Z2647⟩,⟨Z3505,(R Z7162 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3761,(R Z7476 u111 111),(R u4 Z144 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4795 u78 78) u120 120),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2002,(R Z5667 u106 106),Z2002,Z2002⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6456 u30 30),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z3996 u78 78),(R Z7700 u95 95),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4900 u78 78) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u43 Z2207 43),Z5752,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R Z3075 u64 64),(R (R Z6690 u46 46) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4382 u106 106),(R (R Z7827 u46 46) u111 111),(R u4 Z561 4)⟩,⟨Z1533,(R Z5183 u120 120),Z1533,Z1533⟩,⟨Z2491,Z5855,Z2491,Z2491⟩,⟨Z3355,(R Z7028 u111 111),Z3355,Z3355⟩⟩,⟨⟨Z864,Z4628,Z864,Z864⟩,⟨(R u4 Z1834 4),Z5521,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2680,Z6150,Z2680,Z2680⟩,⟨Z3570,(R Z7250 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R Z7518 u46 46),(R u68 Z168 68)⟩,⟨Z1108,(R (R Z4839 u78 78) u106 106),Z1108,Z1108⟩,⟨Z2033,Z5692,Z2033,Z2033⟩,⟨(R u57 Z2921 57),(R Z6517 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4038 u78 78) u124 124),(R (R (R Z7740 u30 30) u64 64) u95 95),(R u68 Z371 68)⟩,⟨Z1327,Z5107,Z1327,Z1327⟩,⟨(R (R Z2290 u106 106) u107 107),(R (R Z5776 u106 106) u124 124),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6760 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z605,Z4470,(R Z7848 u64 64),Z605⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5352,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5871 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,(R Z7085 u30 30),Z3417,Z3417⟩⟩,⟨⟨Z908,(R Z4678 u120 120),Z908,Z908⟩,⟨(R u53 Z1874 53),(R Z5539 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),Z6238,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3617,(R Z7333 u30 30),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7410 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z4724 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1948 u46 46),(R Z5568 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2754 53),Z6326,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3858,(R (R Z7643 u30 30) u95 95),(R u65 Z219 65)⟩,⟨(R u87 Z1165 87),(R (R Z4862 u78 78) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2080 u120 120),(R (R Z5713 u106 106) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2946,(R (R Z6592 u95 95) u111 111),Z2946,Z2946⟩⟩,⟨⟨Z436,(R Z4178 u124 124),(R (R Z7772 u46 46) u95 95),Z436⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5144 u120 120),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2382,(R Z5825 u124 124),Z2382,Z2382⟩,⟨Z3237,(R Z6859 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4538 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1738,(R (R Z5378 u106 106) u120 120),Z1738,Z1738⟩,⟨Z2608,(R Z6026 u64 64),Z2608,Z2608⟩,⟨Z3472,(R Z7135 u30 30),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,(R (R Z7450 u30 30) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4764 u78 78) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,(R Z5584 u124 124),Z1974,Z1974⟩,⟨(R Z2805 u120 120),Z6394,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z277,Z3880,Z7673,Z277⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4888 u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2152,(R Z5740 u124 124),Z2152,Z2152⟩,⟨(R u57 Z3001 57),Z6654,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z493,(R Z4298 u120 120),(R Z7808 u46 46),Z493⟩,⟨(R Z1469 u30 30),Z5170,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,Z5842,Z2415,Z2415⟩,⟨Z3322,(R Z6970 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4574 u106 106) u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1813 u107 107),Z5402,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2661,Z6094,Z2661,Z2661⟩,⟨Z3531,(R Z7168 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,(R Z7482 u64 64),(R u4 Z154 4)⟩,⟨Z1077,(R Z4814 u78 78),Z1077,Z1077⟩,⟨Z2009,(R Z5671 u106 106),Z2009,Z2009⟩,⟨Z2871,(R Z6478 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4009 u78 78) u106 106),(R Z7708 u46 46),(R u4 Z340 4)⟩,⟨Z1288,Z5074,Z1288,Z1288⟩,⟨(R u43 Z2215 43),(R (R Z5764 u106 106) u120 120),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6700 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4402,(R Z7833 u46 46),(R u68 Z574 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5189 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2495,(R Z5859 u120 120),Z2495,Z2495⟩,⟨Z3375,(R (R Z7035 u64 64) u111 111),Z3375,Z3375⟩⟩,⟨⟨Z882,(R Z4638 u124 124),Z882,Z882⟩,⟨(R u68 Z1848 68),Z5526,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2691,(R Z6166 u64 64),Z2691,Z2691⟩,⟨Z3587,(R (R Z7261 u46 46) u95 95),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3809,(R (R Z7538 u64 64) u95 95),(R u68 Z172 68)⟩,⟨Z1116,(R Z4844 u78 78),Z1116,Z1116⟩,⟨Z2042,Z5696,Z2042,Z2042⟩,⟨(R u57 Z2928 57),(R Z6529 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4043 u78 78),(R (R Z7747 u30 30) u64 64),(R u68 Z378 68)⟩,⟨Z1331,(R Z5111 u120 120),Z1331,Z1331⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5780 u106 106) u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3199,(R Z6783 u30 30),Z3199,Z3199⟩⟩,⟨⟨Z618,(R Z4498 u120 120),Z618,Z618⟩,⟨Z1680,Z5357,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5962,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,Z7107,Z3425,Z3425⟩⟩,⟨⟨Z915,Z4686,Z915,Z915⟩,⟨(R u117 Z1900 117),(R Z5544 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2734 53),(R Z6254 u30 30),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3629,(R Z7349 u46 46),Z3629,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,Z7429,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z4728 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z5572,Z1954,Z1954⟩,⟨(R u53 Z2758 53),(R Z6338 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z243,Z3862,(R Z7647 u30 30),Z243⟩,⟨(R (R u87 Z1177 87) u95 95),(R (R Z4866 u78 78) u106 106),(R (R u87 Z1177 87) u95 95),(R (R u87 Z1177 87) u95 95)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5725,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z2950 57),Z6606,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z453,Z4185,(R (R Z7783 u46 46) u95 95),Z453⟩,⟨Z1394,(R Z5149 u106 106),Z1394,Z1394⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5829 u124 124),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R (R Z3263 u95 95) u111 111),(R Z6874 u46 46),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨(R u79 Z742 79),Z4548,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1760 u106 106),Z5390,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6042,Z2613,Z2613⟩,⟨Z3489,(R Z7143 u95 95),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R (R Z7457 u46 46) u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4785 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1979,Z5655,Z1979,Z1979⟩,⟨(R u53 Z2809 53),Z6422,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3884,(R Z7681 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1253 57),(R Z4892 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2161 u46 46),(R Z5744 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u43 Z3013 43) 57),(R Z6669 u64 64),(R u57 (R u43 Z3013 43) 57),(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4309,(R Z7813 u46 46),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1479,(R Z5175 u124 124),Z1479,Z1479⟩,⟨Z2459,(R (R Z5847 u120 120) u124 124),Z2459,Z2459⟩,⟨Z3331,(R (R Z7000 u30 30) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4579 u106 106) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1817 u107 107),Z5407,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2667,Z6114,Z2667,Z2667⟩,⟨Z3547,(R Z7184 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3783,(R Z7486 u111 111),(R u68 Z160 68)⟩,⟨Z1095,(R Z4819 u78 78),Z1095,Z1095⟩,⟨(R Z2024 u111 111),(R Z5683 u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2881 u64 64),(R Z6492 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4018 u78 78),(R Z7723 u46 46),(R u4 Z347 4)⟩,⟨Z1302,Z5080,Z1302,Z1302⟩,⟨(R u43 Z2247 43),(R Z5768 u106 106),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4407 u120 120),(R Z7838 u46 46),(R u68 Z583 68)⟩,⟨(R u32 Z1557 32),Z5328,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2499,(R (R Z5863 u120 120) u124 124),Z2499,Z2499⟩,⟨Z3384,(R Z7064 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z890,Z4646,Z890,Z890⟩,⟨(R u68 Z1857 68),Z5530,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2715 u120 120),Z6202,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3594,(R (R Z7289 u46 46) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3828,(R Z7568 u30 30),(R u1 Z176 1)⟩,⟨Z1121,(R Z4848 u78 78),Z1121,Z1121⟩,⟨Z2053,Z5700,Z2053,Z2053⟩,⟨(R u121 Z2932 121),(R Z6546 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4048 u78 78),(R Z7754 u30 30),(R u1 Z392 1)⟩,⟨Z1336,(R Z5128 u106 106),Z1336,Z1336⟩,⟨(R Z2319 u46 46),(R (R Z5784 u106 106) u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3205,(R Z6819 u30 30),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z637 79),Z4509,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1698 65),(R Z5363 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z5978,Z2560,Z2560⟩,⟨Z3441,(R Z7117 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R Z941 u27 27),(R Z4694 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1909 117),(R (R Z5548 u106 106) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),Z6274,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3641,(R (R Z7361 u30 30) u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,Z7439,(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z4754 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z5576,Z1963,Z1963⟩,⟨(R u53 Z2762 53),Z6350,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z250,Z3868,(R (R Z7651 u30 30) u64 64),Z250⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z4878 u78 78),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u57 Z2102 57),(R Z5729 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2954 57),Z6622,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z462,Z4258,(R (R Z7790 u64 64) u95 95),Z462⟩,⟨(R u32 Z1413 32),(R (R Z5153 u106 106) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u43 Z2402 43),(R Z5833 u120 120),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6879 u46 46),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4552,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R Z1764 u106 106),(R Z5394 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2635,Z6058,Z2635,Z2635⟩,⟨Z3498,Z7150,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R Z7465 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4791 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1986,Z5662,Z1986,Z1986⟩,⟨(R u117 Z2843 117),Z6450,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z3980 u78 78),(R (R Z7686 u64 64) u111 111),(R u79 Z316 79)⟩,⟨(R u121 Z1268 121),(R Z4896 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2194 43),(R Z5748 u120 120),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3061,Z6682,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z554 4),Z4374,(R Z7819 u46 46),(R u4 Z554 4)⟩,⟨(R Z1497 u95 95),(R Z5179 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5851 u124 124),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3341,(R Z7018 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),(R Z4586 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),(R (R Z5412 u120 120) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2673,(R Z6130 u30 30),Z2673,Z2673⟩,⟨Z3564,(R Z7228 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,(R Z7508 u46 46),(R u68 Z164 68)⟩,⟨(R Z1101 u30 30),(R (R Z4823 u78 78) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2028 u111 111),Z5687,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2914 57),Z6510,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4032 u78 78),(R (R Z7729 u46 46) u64 64),(R u68 Z361 68)⟩,⟨(R Z1314 u30 30),Z5087,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2256,(R Z5772 u106 106),Z2256,Z2256⟩,⟨(R (R Z3180 u30 30) u64 64),Z6743,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4414,(R (R Z7843 u46 46) u111 111),(R u68 Z590 68)⟩,⟨(R u32 Z1614 32),Z5333,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2503 u111 111),(R Z5867 u124 124),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3390,Z7077,Z3390,Z3390⟩⟩,⟨⟨Z899,Z4670,Z899,Z899⟩,⟨(R u68 Z1863 68),Z5535,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R Z6218 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,(R Z7303 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3832,(R (R Z7596 u30 30) u64 64),(R u1 Z186 1)⟩,⟨Z1125,(R Z4853 u78 78),Z1125,Z1125⟩,⟨Z2060,(R Z5704 u120 120),Z2060,Z2060⟩,⟨(R u121 Z2937 121),(R Z6562 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4150 u106 106),(R (R Z7760 u30 30) u111 111),(R u65 Z418 65)⟩,⟨Z1340,Z5133,Z1340,Z1340⟩,⟨Z2330,(R Z5788 u106 106),Z2330,Z2330⟩,⟨Z3209,(R Z6835 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z641 79),(R Z4514 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1717,(R Z5369 u120 120),Z1717,Z1717⟩,⟨Z2582,(R Z5994 u95 95),Z2582,Z2582⟩,⟨Z3452,(R Z7124 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R u91 Z952 91),Z4707,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1917 117),Z5560,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),(R Z6290 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3671,(R Z7387 u64 64),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39603 ok39603)
