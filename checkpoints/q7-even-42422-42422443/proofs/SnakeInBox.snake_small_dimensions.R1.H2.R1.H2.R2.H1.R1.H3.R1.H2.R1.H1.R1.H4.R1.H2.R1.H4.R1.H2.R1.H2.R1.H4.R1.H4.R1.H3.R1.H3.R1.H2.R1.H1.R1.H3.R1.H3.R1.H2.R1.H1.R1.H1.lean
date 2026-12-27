import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35932 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211609) (lf 7674701301061115166742) (lf 155653)) (node (lf 3825541157) (lf 1144009971320061998) (lf 999917877149237308) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 124803965206540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859755) (lf 828739304229896204) (lf 1859755) (lf 1859755))) (node (node (lf 1646725) (lf 3441023) (lf 122059078811674) (lf 1646725)) (node (lf 61026184060967) (lf 622646) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 138003608682518) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056371) (lf 999887087736193038) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 14227767303) (lf 999917875270189088) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 9371972912422530613306) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 124806381764656) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980484285) (lf 720657306387431444) (lf 16980484285) (lf 16980484285))) (node (node (lf 1220749) (lf 125351037239303) (lf 1153035864956862502) (lf 1220749)) (node (lf 139100906021045) (lf 1026940568519524428) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 5534662810227242549260) (lf 843875) (lf 843875)) (node (lf 3260711) (lf 936830093333495828) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3375461) (lf 1153035863883120662) (lf 1138823)) (node (lf 3154468875) (lf 9298194936729743179822) (lf 140750239891518) (lf 3154468875)) (node (lf 13490512069) (lf 1022398488803180558) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 7969930265536739541004) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 11677319175) (lf 7231862355198526914592) (lf 13624254603)) (node (lf 105015105904807) (lf 981902372551442486) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912791167120) (lf 1022407286104293408) (lf 114912791167120) (lf 114912791167120)) (node (lf 16980549861) (lf 999895883829346318) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981044251920580612) (lf 15301640199) (lf 7674674287159932289060) (lf 10182981044251920580612)) (node (lf 9002857884217955877012) (lf 125358150811726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1022424880169648188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 7305631310497920057364) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6509830169) (lf 1144052852877934716) (lf 7674692308155511570480) (lf 6509830169)) (node (lf 69823216672815) (lf 8412697195586731589710) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099008066820260004) (lf 7305577262904345001996) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408183) (lf 122055857225750) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155205) (lf 3391851) (lf 828752495148040218) (lf 1155205)) (node (lf 33538393350181) (lf 138550545711156) (lf 1153035867104346182) (lf 33538393350181)) (node (lf 981897982089117834) (lf 140752723230734) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 999880490666328078) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 1026919677798285319) (lf 999895885037305888) (lf 5301985295)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 1022413883442593828) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 7674728318260832927758) (lf 17114783959) (lf 17114783959))) (node (node (lf 117657945956486) (lf 116557292929100) (lf 1153035864822644772) (lf 117657945956486)) (node (lf 11511025036863824265240) (lf 126458199326806) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 1022431477373730878) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 747678908983590932) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044227608580) (lf 125355869110316) (lf 1153040263674527792) (lf 88255274414894044227608580)) (node (lf 14161633475) (lf 1144030862041153620) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 747674506507796492) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 6789140491931134230550) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598023) (lf 3506547) (lf 936849882931986458) (lf 598023)) (node (lf 130304812916909) (lf 8412697181293080428596) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 137998642249748) (lf 114912858300559) (lf 114912858300559)) (node (lf 974947) (lf 738668406630465550) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 12483338298) (lf 999903581618815008) (lf 3288473613)) (node (lf 3959857203) (lf 9298086856935755857978) (lf 3959857203) (lf 3959857203)) (node (lf 14295916741) (lf 1022431475763118118) (lf 14295916741) (lf 14295916741)) (node (lf 1040507) (lf 140747018665998) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 116557293158484) (lf 1153022670817132582) (lf 14563877015)) (node (lf 103916399648939) (lf 15301738596) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072795) (lf 972891875365814352) (lf 2072795) (lf 2072795)) (node (lf 3293461) (lf 7010609506107596963860) (lf 3293461) (lf 3293461))) (node (node (lf 88859811084653856798556166) (lf 102266258800686) (lf 1153035866164822072) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 8486529214475047567450) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909387) (lf 1153009474932572172) (lf 909387) (lf 909387)) (node (lf 3490125) (lf 7305703369191469744150) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286727) (lf 3359067) (lf 7305793441184017317910) (lf 286727)) (node (lf 7046897705) (lf 8486430111093989425198) (lf 140750105673788) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 1022413881831981068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023323630321834) (lf 999902480764993548) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1384601) (lf 1089543) (lf 140751447654426) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 14630469686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434573) (lf 124805575901210) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 7674584203072756809742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570207763) (lf 14362001415) (lf 140752387833888) (lf 5570207763)) (node (lf 103915996995749) (lf 14362001484) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881991) (lf 1022420481854636088) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529086) (lf 891794094777647124) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813719) (lf 7516979207) (lf 140752387883046) (lf 2214813719)) (node (lf 12685058221) (lf 125351037239372) (lf 12685058221) (lf 12685058221)) (node (lf 1892579) (lf 7010402336126691033100) (lf 1892579) (lf 1892579)) (node (lf 3359023) (lf 1153040261795479572) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3506533) (lf 122055857864726) (lf 1204363)) (node (lf 11611234467) (lf 7600896326860307644468) (lf 7969930296323065118788) (lf 11611234467)) (node (lf 14564270277) (lf 1022407284896333838) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 999917873928011788) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1026916381478387758) (lf 1153011675298037792) (lf 1155085)) (node (lf 131403384938639) (lf 1035947767908483126) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027391120) (lf 846764697520144416) (lf 14027391120) (lf 14027391120)) (node (lf 16443416757) (lf 7231952417295469838350) (lf 16443416757) (lf 16443416757))) (node (node (lf 12147925139) (lf 917509) (lf 999902482375606308) (lf 12147925139)) (node (lf 34638441930775) (lf 139651802185806) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 1022431477239513148) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249059068) (lf 720657311219318804) (lf 17249059068) (lf 17249059068))) (node (node (lf 2617548835) (lf 7600869300864496861228) (lf 1153024870511509552) (lf 2617548835)) (node (lf 12819316910) (lf 113257214640206) (lf 12819316910) (lf 12819316910)) (node (lf 1892455) (lf 675616911664529420) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 6493974572352735019030) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1105927) (lf 3539307) (lf 122056796831770) (lf 1105927)) (node (lf 59926403915789) (lf 1026919677798481972) (lf 140752388145222) (lf 59926403915789)) (node (lf 12248998395249496195084) (lf 1022407285298987028) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040714415) (lf 5903633721598635327502) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198697611) (lf 1144013269854748677) (lf 7231952427191074488352) (lf 113811198697611)) (node (lf 11216124826914795094032) (lf 12483166266) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 1022424878559035428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577667257) (lf 7674737325460087685134) (lf 16577667257) (lf 16577667257))) (node (node (lf 2214797335) (lf 7516815367) (lf 140748495061028) (lf 2214797335)) (node (lf 12416622745) (lf 14630518874) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 124807321288766) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7010555462912068419604) (lf 3260685) (lf 3260685))) (node (node (lf 125905692598437) (lf 139649520484396) (lf 999902483717783608) (lf 125905692598437)) (node (lf 55530505183301) (lf 8412697199984778100822) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 122055186137100) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227973) (lf 7674584207470803320854) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598033) (lf 3187075) (lf 855787287454646298) (lf 598033)) (node (lf 130303739076749) (lf 1144013269855109172) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945487) (lf 1022408384944848918) (lf 122609573945487) (lf 122609573945487)) (node (lf 811059) (lf 891790796242763790) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 102261024309253) (lf 7674728328156437577760) (lf 5436219409)) (node (lf 12148170899) (lf 9298113878533520130106) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 124805710676006) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089211) (lf 6124994653782087483412) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 117656804655190) (lf 7231979452087373643814) (lf 12416458905)) (node (lf 1126003273486450858) (lf 138553901154406) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202699612375) (lf 124808529248336) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277079) (lf 1153024868632461332) (lf 3277079) (lf 3277079))) (node (node (lf 127005338427555) (lf 113261375242286) (lf 7231979464182001549372) (lf 127005338427555)) (node (lf 56630687948871) (lf 1135032458745249888) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 999889286625263628) (lf 614443) (lf 614443)) (node (lf 3457359) (lf 792716004769005590) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548875) (lf 3490139) (lf 882787997316579350) (lf 548875)) (node (lf 11879653541) (lf 8412670156396781273134) (lf 1153030369009254462) (lf 11879653541)) (node (lf 5973286983) (lf 1022421578413490188) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 999903580276637708) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 11543830572) (lf 14899019802) (lf 1138699)) (node (lf 97318524510375) (lf 917558) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434513) (lf 124807186710554) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566517) (lf 7010510423617259749390) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 14630469639) (lf 6789194542823244169252) (lf 12013707411)) (node (lf 101716973625493) (lf 15435874380) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1022431476971077688) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953183) (lf 140747420680212) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 4228128791) (lf 1035953267681312868) (lf 7305739412282139934768) (lf 4228128791)) (node (lf 1564735) (lf 139646433230924) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 639588119879991308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506479) (lf 720658405899059222) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3506535) (lf 828750296124751898) (lf 1597587)) (node (lf 12550791339) (lf 113261777895476) (lf 999917877686108228) (lf 12550791339)) (node (lf 5302231115) (lf 846754801915494414) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 5534689832924518449166) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 12080021509) (lf 747685506053357600) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 139646433230902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933395) (lf 1022425977802244128) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 1153022669206519822) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295670933) (lf 16912449541) (lf 999903581887250468) (lf 14295670933)) (node (lf 93696104730989123407855654) (lf 125358553464916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332377) (lf 124809469460540) (lf 53332287332377) (lf 53332287332377)) (node (lf 3416479) (lf 7305649324896429572116) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 102266124582956) (lf 882802290967740464) (lf 11476983971)) (node (lf 1597507) (lf 1026933972255146062) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 6789077436038792790028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359035) (lf 7231844335302459260950) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3441009) (lf 855780690384781338) (lf 581639)) (node (lf 103915728511147) (lf 8486430114392524308532) (lf 1153040265822011472) (lf 103915728511147)) (node (lf 1695823) (lf 846758100450377748) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 7010438366023221690382) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 927837190414786694) (lf 117656670355510) (lf 828750299346173984) (lf 927837190414786694)) (node (lf 797232803100295312) (lf 981886979388571706) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972254741) (lf 140752723410980) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248755897) (lf 7969930266636251168782) (lf 17248755897) (lf 17248755897))) (node (node (lf 3825410069) (lf 139646433067013) (lf 7305703377987562766374) (lf 3825410069)) (node (lf 33539064422427) (lf 138553095848026) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696388194831515674) (lf 124809469526084) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 792714905257377812) (lf 3211535) (lf 3211535))) (node (node (lf 8412490009117514285188) (lf 9298086849239174463532) (lf 999903583229427768) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 117655261151318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960348811304) (lf 6493974566855176880140) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3162439) (lf 6789149499130388987926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 882809985133166618) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 9371981916323250487348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439694991) (lf 1022420479572934678) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007267) (lf 140747018027022) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 622599) (lf 7969885240535582031904) (lf 14026940559)) (node (lf 1482805) (lf 8412679170193105797178) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 1022420481317765168) (lf 14295802005) (lf 14295802005)) (node (lf 1711436586065756268) (lf 7010438369321756573716) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6107127827) (lf 1135024762902249558) (lf 1153025969352065062) (lf 6107127827)) (node (lf 68723570860085) (lf 139654889193596) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610177982670) (lf 124809469689944) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277089) (lf 7674728321559367811092) (lf 3277089) (lf 3277089))) (node (node (lf 1035923583082487942) (lf 11677728814) (lf 7674728343549600366652) (lf 1035923583082487942)) (node (lf 98531217821735768226848774) (lf 1035953266137808996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056429) (lf 7010555458514021908492) (lf 2056429) (lf 2056429)) (node (lf 3424597) (lf 999900282412793878) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 891795196571336726) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1035923578652721198) (lf 999917877283455038) (lf 3154485291)) (node (lf 7047028805) (lf 1022435872064864268) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 1153029266142167052) (lf 7315693613) (lf 7315693613))) (node (node (lf 5033271307) (lf 94566926254124) (lf 6493992592248802672672) (lf 5033271307)) (node (lf 97318524477583) (lf 139646433067062) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192777) (lf 124809065988122) (lf 62128917192777) (lf 62128917192777)) (node (lf 2072821) (lf 6936768483318561112078) (lf 2072821) (lf 2072821))) (node (node (lf 945853788350218387) (lf 786439) (lf 7674638258362913259556) (lf 945853788350218387)) (node (lf 6936804533563976614036) (lf 116562057658446) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 138001058168888) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358756543) (lf 6789122476433113088020) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4228079631) (lf 126452897808486) (lf 1153022671488221232) (lf 4228079631)) (node (lf 4228341807) (lf 1144040757645852748) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 6051198665889813790732) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 846759197344481302) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106501) (lf 3260777) (lf 122056528363546) (lf 106501)) (node (lf 1417261) (lf 12080382004) (lf 140752388128836) (lf 1417261)) (node (lf 14698537163) (lf 936826794463068174) (lf 14698537163) (lf 14698537163)) (node (lf 8523735119) (lf 6789068429939049660430) (lf 8523735119) (lf 8523735119))) (node (node (lf 11611021453) (lf 98965106819124) (lf 7010555469509138186272) (lf 11611021453)) (node (lf 1450033) (lf 12482871354) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 138003608764448) (lf 14698586323) (lf 14698586323)) (node (lf 2089207) (lf 7674701296663068655630) (lf 2089207) (lf 2089207))) (node (node (lf 84023517546404981246148614) (lf 17046683653) (lf 7969885242734605287460) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (node (lf 12691792317210304249880) (lf 140752723607612) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178761) (lf 6494001592850987663380) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 116559775957036) (lf 999913478297354288) (lf 55528894341157)) (node (lf 13624713411) (lf 8412679184486756958292) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846502) (lf 999881590043754508) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506491) (lf 999887088273063958) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3359091) (lf 122057602236442) (lf 1630343)) (node (lf 103915728511141) (lf 954862084565925940) (lf 122060287049816) (lf 103915728511141)) (node (lf 12322920481182758551566) (lf 1022431474555158548) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974965) (lf 999881590177972238) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 125353251864630) (lf 999902482107170848) (lf 2214731791)) (node (lf 97318457376912) (lf 1144016568389828666) (lf 97318457376912) (lf 97318457376912)) (node (lf 12544308434414017740820) (lf 1022421580158320678) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135256306548920) (lf 999917874062229518) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 5973155865) (lf 981901276059746388) (lf 1153018272770555942) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 917600) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14698569931) (lf 1022435875957178438) (lf 14698569931) (lf 14698569931)) (node (lf 3178773) (lf 7674674278363839266836) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 7600869301964008489006) (lf 999907981276004408) (lf 1368103)) (node (lf 125908377182403) (lf 9371972927815693402198) (lf 125908377182403) (lf 125908377182403)) (node (lf 893003) (lf 7674566187574735667212) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 6789194535126662774806) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646727) (lf 3539325) (lf 140750239547418) (lf 1646727)) (node (lf 26941189349415) (lf 927843783054671926) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 1022431474689376278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 6789122473134578204686) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 13825064967) (lf 7969930276531855818784) (lf 11879587985)) (node (lf 31339638464533) (lf 102262098362426) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1022431476434206768) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 7969669061156398088212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1319061) (lf 119855693824090) (lf 999907980068044838) (lf 1319061)) (node (lf 11658900734477227950124) (lf 113257214492748) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 53332287299617) (lf 17181925598) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260709) (lf 1153029266679037972) (lf 3260709) (lf 3260709))) (node (node (lf 3288670247) (lf 138550143057966) (lf 7969930291925018607676) (lf 3288670247)) (node (lf 118211393151171) (lf 124807724097604) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056431) (lf 999895883695128588) (lf 2056431) (lf 2056431)) (node (lf 3424599) (lf 7674692293861860409366) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 999903580947726358) (lf 286725)) (node (lf 7046766629) (lf 7822347324439237607470) (lf 972880880585080892) (lf 7046766629)) (node (lf 8486430125394151096454) (lf 1022405085738827788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056395) (lf 1153022669072302092) (lf 2056395) (lf 2056395))) (node (node (lf 1253521) (lf 3473791) (lf 972891874627551258) (lf 1253521)) (node (lf 34637904994319) (lf 13825065014) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 124804636934166) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 720654012684435470) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 14228185172) (lf 972865487422292000) (lf 1543675923)) (node (lf 103916265447603) (lf 1144016568390123578) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110882003) (lf 140752723509296) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445872513900345131196) (lf 792714901499101204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1548437) (lf 126450683084805) (lf 999917875672842278) (lf 1548437)) (node (lf 12685107373) (lf 1035947767908483148) (lf 12685107373) (lf 12685107373)) (node (lf 811075) (lf 5903597691702104670220) (lf 811075) (lf 811075)) (node (lf 3309863) (lf 1153035863748902932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3391845) (lf 999917874599100438) (lf 1204359)) (node (lf 3959775267) (lf 954862082686631988) (lf 999907982081310788) (lf 3959775267)) (node (lf 14027399367) (lf 1022399588314824718) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 999913475881435148) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 11678048302) (lf 7674584212968361459744) (lf 11476787339)) (node (lf 96218744414351) (lf 1026938369496236086) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912791167120) (lf 1022408385615937568) (lf 114912791167120) (lf 114912791167120)) (node (lf 16980549813) (lf 792711606722494478) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840614172431630340) (lf 15301927012) (lf 828752498369429540) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 126457662455886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 891816086956720188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 7674566191972782178324) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6509830161) (lf 95669054717996) (lf 7969840213335401267248) (lf 6509830161)) (node (lf 8523341879) (lf 981897975981359182) (lf 8523341879) (lf 8523341879)) (node (lf 1062975421309026468) (lf 7674512144379207122956) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424567) (lf 82470351618070) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3441003) (lf 846766893925957658) (lf 1220741)) (node (lf 26941055082509) (lf 139650057355316) (lf 999917877820325958) (lf 26941055082509)) (node (lf 44535388921869) (lf 140754333843470) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 666610817155891214) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 1026919680147488820) (lf 792721502327144480) (lf 81605370723237347941498886)) (node (lf 62125695672337) (lf 12483035194) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1022418281489170468) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 999906878945787918) (lf 16577781975) (lf 16577781975))) (node (node (lf 117657878806662) (lf 119855827861580) (lf 999917875538624548) (lf 117657878806662)) (node (lf 1405154423445192728) (lf 14362214486) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14564368585) (lf 1022435875420307518) (lf 14564368585) (lf 14564368585)) (node (lf 3326217) (lf 1153012774004375572) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499043) (lf 126455380754476) (lf 140752387964976) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 9371972926716181774420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498665) (lf 792710503452590092) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 6936714444521079078934) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204805) (lf 3539315) (lf 122058139172890) (lf 204805)) (node (lf 130304007577741) (lf 981883682330198068) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609573945543) (lf 140752723279892) (lf 122609573945543) (lf 122609573945543)) (node (lf 974931) (lf 792711602964217870) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 12482723847) (lf 855771897110446112) (lf 5435957261)) (node (lf 3959873587) (lf 7896161328929044070458) (lf 3959873587) (lf 3959873587)) (node (lf 14564368581) (lf 1022435873809694758) (lf 14564368581) (lf 14564368581)) (node (lf 1007707) (lf 675621309711040532) (lf 1007707) (lf 1007707))) (node (node (lf 10805780629) (lf 1135023663390621780) (lf 999902482509824038) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 138553766936676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2072789) (lf 1022435876628267088) (lf 2072789) (lf 2072789)) (node (lf 3326229) (lf 7674692292762348781588) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120682653817520134) (lf 8043618181331607306286) (lf 999917876880801848) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 1026940569324912730) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 909355) (lf 7231862344203410636812) (lf 909355) (lf 909355)) (node (lf 3359055) (lf 7674638250666331865110) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 7674728322658879438870) (lf 548871)) (node (lf 11342766245) (lf 927837188266770478) (lf 7674728344649111994430) (lf 11342766245)) (node (lf 1646665) (lf 1022418279878557708) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1153024868095590412) (lf 1941613) (lf 1941613))) (node (node (lf 1646745) (lf 11543085061) (lf 122060286918682) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 786486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523155985) (lf 124805710135322) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 7969732108252646506510) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 14362402902) (lf 140748226625568) (lf 1812127763)) (node (lf 99517816152213) (lf 14630469708) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 1022421581366280248) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884832141374) (lf 936830091722440724) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214813711) (lf 138546787385349) (lf 140748629278758) (lf 2214813711)) (node (lf 16980091061) (lf 126450683084876) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 7231763265011608305676) (lf 1859779) (lf 1859779)) (node (lf 3408175) (lf 122055723646996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3408231) (lf 140752387751958) (lf 1335435)) (node (lf 12550774955) (lf 837768494254080052) (lf 999913479639531588) (lf 12550774955)) (node (lf 14564335817) (lf 1022408384407977998) (lf 14564335817) (lf 14564335817)) (node (lf 7584211047) (lf 972854492306014220) (lf 7584211047) (lf 7584211047))) (node (node (lf 42334217707533) (lf 1035923580867362862) (lf 6789149504627947126816) (lf 42334217707533)) (node (lf 131404458745999) (lf 1144034160575987766) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1022420480244023328) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7674674275065304383502) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 1089648) (lf 846766896878944292) (lf 117110136283283)) (node (lf 31339772698647) (lf 117661971955796) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 972880880249536572) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 1153009475469443092) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 810742497369554988) (lf 999903582692556848) (lf 11208532131)) (node (lf 139650796044462) (lf 1135020364117311566) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273252903) (lf 5903633720499123699724) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227961) (lf 6789122477532624715798) (lf 3227961) (lf 3227961)))) (node (node (node (lf 122887) (lf 3285391) (lf 122056931065882) (lf 122887)) (node (lf 90673421238059478307651620) (lf 98963563315252) (lf 140750776762438) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 1022408384810631188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856913489) (lf 6124994650483552600078) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 783705509597364358) (lf 1089590) (lf 7674674284960909033504) (lf 783705509597364358)) (node (lf 11216124826914660876304) (lf 138550948364346) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1744981) (lf 1022431475628900388) (lf 1744981) (lf 1744981)) (node (lf 17248985305) (lf 7969885230639977381902) (lf 17248985305) (lf 17248985305))) (node (node (lf 3825410071) (lf 9060614220) (lf 6789194543922755797030) (lf 3825410071)) (node (lf 101716906541208) (lf 125358956118106) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547387064394) (lf 1022425980218163268) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293453) (lf 7231916391796985692180) (lf 3293453) (lf 3293453))) (node (node (lf 125906229469349) (lf 94564443062316) (lf 846777891995222072) (lf 125906229469349)) (node (lf 55531042086981) (lf 9371927891819419615318) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227497) (lf 140746883809292) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260741) (lf 999889287296352278) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335897) (lf 3219847) (lf 936852081955274778) (lf 335897)) (node (lf 6936768500368374268044) (lf 1026919678603984948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 1022413882503069718) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 936826793187557390) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 1144016568389681159) (lf 999906880153747488) (lf 9731956877)) (node (lf 12550824099) (lf 9371900854828492554298) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 140752723427366) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 6493929535256949604372) (lf 2056411) (lf 2056411))) (node (node (lf 14563942553) (lf 117656670568534) (lf 7674701309857208188966) (lf 14563942553)) (node (lf 1126004372998078634) (lf 139653412798566) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 140202699612367) (lf 140751447810128) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522847) (lf 7674701299961603538964) (lf 3522847) (lf 3522847))) (node (node (lf 783718705347707014) (lf 116559910174766) (lf 7674701321951836094524) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 1144039658134208608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133264657432618) (lf 999890386136907788) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490127) (lf 1153018271696814102) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 7674737329858134196246) (lf 286739)) (node (lf 12416524453) (lf 8486457132691753697326) (lf 7969930293024530235454) (lf 12416524453)) (node (lf 7047028807) (lf 1022424876948422668) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 855760901994168332) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 94566926090284) (lf 17181687834) (lf 1006739467)) (node (lf 105015240155307) (lf 16912449590) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843418185) (lf 124807723647002) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852564565) (lf 7674593210272011567118) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161191059) (lf 14630838362) (lf 6936768495413189017636) (lf 14161191059)) (node (lf 134702591025317) (lf 917580) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1130517868027969592) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953151) (lf 6051252713483388846100) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4228128783) (lf 125353251962980) (lf 7674674293757002055728) (lf 4228128783)) (node (lf 34638576148527) (lf 125351842578508) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 1152999579327774732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522863) (lf 738672804676976662) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597603) (lf 3539303) (lf 846764694902669338) (lf 1597603)) (node (lf 11745452171) (lf 116560312827956) (lf 972885278631592004) (lf 11745452171)) (node (lf 6107537483) (lf 1022420479036063758) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 666610811921399822) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797121270329483268) (lf 12080685108) (lf 1153012774809681952) (lf 9887797121270329483268)) (node (lf 8781505959783715651726) (lf 125351842578486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 1022431475360464928) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 7674692289463813898254) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230218758660702340) (lf 16912523388) (lf 7674728330355460833316) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 126458065109076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 103361073143868) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 7600896322462261133356) (lf 1153029268558086192) (lf 12013854883)) (node (lf 4765294659) (lf 9371972923417646891086) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 7010438364923710062604) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 7305631311597431685142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3457393) (lf 882802288551657498) (lf 1171591)) (node (lf 97318390292621) (lf 927840486801653812) (lf 122059750178896) (lf 97318390292621)) (node (lf 44535523106831) (lf 1022420479438716948) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 7231799294908138962958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 927837190347636870) (lf 119855693643830) (lf 1153022670414479392) (lf 927837190347636870)) (node (lf 97318457409704) (lf 102261024456762) (lf 97318457409704) (lf 97318457409704)) (node (lf 64327135043605) (lf 1022413883576811558) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999134936) (lf 999913476015652878) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 5972893717) (lf 139646433067015) (lf 7674638259462424887334) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 139652607492186) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 124807723941956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 1153018271562596372) (lf 3244303) (lf 3244303))) (node (node (lf 8412526037914533249156) (lf 7896161321232462676012) (lf 855785091249979448) (lf 8412526037914533249156)) (node (lf 97926681115943860034904068) (lf 1144031961552781398) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282160193960214593576) (lf 6789122472035066576908) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211591) (lf 7305658333195195957270) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187975) (lf 3441021) (lf 936853181466918938) (lf 1187975)) (node (lf 8707709974640019669132) (lf 1135006070466281524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439662223) (lf 1022421579084578838) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007251) (lf 6051252710184853962766) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1105996) (lf 999907979665391648) (lf 10805715085)) (node (lf 33538930286629) (lf 9298140900131284402234) (lf 33538930286629) (lf 33538930286629)) (node (lf 9002984002601856041108) (lf 1130506872374657072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14020088513050675347516) (lf 7231799298206673846292) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6107389979) (lf 1144031962157006934) (lf 7674728331454972461094) (lf 6107389979)) (node (lf 68723570860077) (lf 981897974504865868) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943790294) (lf 138003609223256) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178789) (lf 7969876226739257507860) (lf 3178789) (lf 3178789))) (node (node (lf 1035923583015338118) (lf 125356003328046) (lf 999906882032795708) (lf 1035923583015338118)) (node (lf 113812943986883) (lf 9371981942711529554020) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941707) (lf 7231916387398939181068) (lf 1941707) (lf 1941707)) (node (lf 3473749) (lf 828744801788035094) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 7969930271034297679894) (lf 1138821)) (node (lf 3959791659) (lf 95665028595758) (lf 1153040264614051902) (lf 3959791659)) (node (lf 5973352521) (lf 124809469067276) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 7674737324360576057356) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812062219) (lf 1026915281966759980) (lf 6789140497428692369440) (lf 1812062219)) (node (lf 105015240155279) (lf 954876376337989686) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192721) (lf 15235530778) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007269) (lf 7010555459613533536270) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 1106016) (lf 999895885305741348) (lf 1220629)) (node (lf 9002857885867424759972) (lf 117661569302606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 855787289937690684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310257855) (lf 6936696429023057936404) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228046863) (lf 138547391594608) (lf 7010609521500759752752) (lf 4228046863)) (node (lf 69823216705583) (lf 139646433361996) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307497435301) (lf 6493920523659648335884) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309873) (lf 855766396733440022) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3309929) (lf 87967909806106) (lf 172037)) (node (lf 33538393350187) (lf 125356405981236) (lf 7969930297422576746566) (lf 33538393350187)) (node (lf 13893197963) (lf 1022431474152505358) (lf 13893197963) (lf 13893197963)) (node (lf 8523735087) (lf 7010429358823966933006) (lf 8523735087) (lf 8523735087))) (node (node (lf 774698310208405636) (lf 954862086109429812) (lf 7231916398394055458848) (lf 774698310208405636)) (node (lf 62125695688749) (lf 113262180548666) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916739) (lf 124805308022816) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 999903580410855438) (lf 2023655) (lf 2023655))) (node (node (lf 83573018345606) (lf 17046741118) (lf 999907979933827108) (lf 83573018345606)) (node (lf 31339772813353) (lf 119861129461846) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764553) (lf 140754334220348) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211529) (lf 6936723450620822208532) (lf 3211529) (lf 3211529))) (node (node (lf 88253503491431971867082756) (lf 117659287601196) (lf 936845486496284720) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 9371909876321398472788) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 675616916899020812) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3522875) (lf 720658410730946582) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139271) (lf 3391859) (lf 96764002959386) (lf 139271)) (node (lf 97318390243469) (lf 9371900851529957670964) (lf 140752388292696) (lf 97318390243469)) (node (lf 12322920481182758518798) (lf 1022435872601735188) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 958563) (lf 675618016410648590) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 126452897726518) (lf 846764697855688736) (lf 3288473615)) (node (lf 97318323159184) (lf 927843784262795322) (lf 97318323159184) (lf 97318323159184)) (node (lf 12544308436063486509076) (lf 1022424878693253158) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140753998905528) (lf 1153040261392826382) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 10268893333) (lf 1026937269984591879) (lf 7674674288259443916838) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 16912449632) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967331868874) (lf 138003609075782) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195157) (lf 7969822183543728963604) (lf 3195157) (lf 3195157))) (node (node (lf 56628540153895) (lf 8412526041208705155118) (lf 1153030368606601272) (lf 56628540153895)) (node (lf 125908377215173) (lf 1026940568519573594) (lf 125908377215173) (lf 125908377215173)) (node (lf 892971) (lf 7969714092754625363980) (lf 892971) (lf 892971)) (node (lf 3375437) (lf 6936768487716607623190) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187973) (lf 3359103) (lf 936856480001851418) (lf 1187973)) (node (lf 26941189349391) (lf 954865381221548086) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 972859989528608790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 7010483402019495477262) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 13825531982) (lf 999913477223612448) (lf 14027071633)) (node (lf 33538661720085) (lf 1135009369001033786) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 936845487771353136) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436585663037500) (lf 999881590580625428) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12684894349) (lf 1135026961791287386) (lf 1153030367398641702) (lf 12684894349)) (node (lf 1423205656064065580) (lf 1144027563506122828) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 193520556769360) (lf 17181728872) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309861) (lf 999907978860085268) (lf 3309861) (lf 3309861))) (node (node (lf 3825541159) (lf 139649654702126) (lf 999913479102660668) (lf 3825541159)) (node (lf 127007486173379) (lf 1022395190134030348) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958091) (lf 792710507210866700) (lf 1958091) (lf 1958091)) (node (lf 3473751) (lf 999902481436082198) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 90119) (lf 3277145) (lf 855766399552307222) (lf 90119)) (node (lf 3825606697) (lf 927837187193028654) (lf 1153040264479834172) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 1022407284762116108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 7010609501709550452748) (lf 2056363) (lf 2056363))) (node (node (lf 1384593) (lf 3506559) (lf 122059749982234) (lf 1384593)) (node (lf 34637770711055) (lf 14227767350) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 140752723296278) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1153009475066789902) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 14362001413) (lf 1153040262600785952) (lf 1812111379)) (node (lf 101716973740197) (lf 13825065036) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 140754334122032) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089087) (lf 828743699054936084) (lf 2089087) (lf 2089087))) (node (node (lf 1548429) (lf 126450683084807) (lf 972868785957175334) (lf 1548429)) (node (lf 139100906021037) (lf 119854284357708) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 6493893502061884063756) (lf 811043) (lf 811043)) (node (lf 3326247) (lf 999917874464882708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3424613) (lf 972859989864153110) (lf 1335431)) (node (lf 3959775243) (lf 98963563135028) (lf 891820485338775620) (lf 3959775243)) (node (lf 14564270279) (lf 124804099424270) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 936825695286984716) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 95666437718062) (lf 999889287967440928) (lf 13624270987)) (node (lf 105015105904783) (lf 119853210615862) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027440272) (lf 1022413883174158368) (lf 14027440272) (lf 14027440272)) (node (lf 16443547861) (lf 1153018271159943182) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981059645083369476) (lf 15435874309) (lf 7010609514903689986084) (lf 10182981059645083369476)) (node (lf 31339772796967) (lf 13825343566) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1022425979681292348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 7969714097152671875092) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1297089471455625232) (lf 98967589650476) (lf 999902483180912688) (lf 1297089471455625232)) (node (lf 8523341871) (lf 9371927887421373104206) (lf 8523341871) (lf 8523341871)) (node (lf 1099004218327990436) (lf 666609717644263436) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473719) (lf 140747554897942) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1351813) (lf 3457387) (lf 855774093314916378) (lf 1351813)) (node (lf 33538393350157) (lf 927840484519936052) (lf 1153040265150922822) (lf 33538393350157)) (node (lf 44535388872717) (lf 1022405086275698708) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 1153002877996924942) (lf 17114718415) (lf 17114718415))) (node (node (lf 96216999387275) (lf 98963563118599) (lf 1153018272367902752) (lf 96216999387275)) (node (lf 11215841098488869093392) (lf 125356808634426) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 846766896543399972) (lf 14698569923) (lf 14698569923)) (node (lf 17249001689) (lf 882783599270068238) (lf 17249001689) (lf 17249001689))) (node (node (lf 1253401) (lf 9060483148) (lf 972867686445547556) (lf 1253401)) (node (lf 1405154423310975000) (lf 138552827412566) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564368537) (lf 124809469476926) (lf 14564368537) (lf 14564368537)) (node (lf 3195149) (lf 6789194534027151147028) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565667) (lf 11543642156) (lf 140749300367408) (lf 125905692565667)) (node (lf 1613893) (lf 9371981933915436531796) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 828739301008424972) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178821) (lf 7010501420816051503126) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204817) (lf 3252619) (lf 101162049536026) (lf 204817)) (node (lf 103915460010125) (lf 1026919677798645812) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 124804636295190) (lf 131405666967751) (lf 131405666967751)) (node (lf 974899) (lf 855761998686928910) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 12483354682) (lf 1153025968949411872) (lf 3288604689)) (node (lf 12550840499) (lf 8412670162993851039802) (lf 12550840499) (lf 12550840499)) (node (lf 16443449557) (lf 122056931565606) (lf 16443449557) (lf 16443449557)) (node (lf 1007675) (lf 5903633724897170210836) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 1144030862645379156) (lf 846767996390572070) (lf 12416393365)) (node (lf 1126004373065261234) (lf 139653278580836) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16913219796) (lf 122059750137936) (lf 16913219796) (lf 16913219796)) (node (lf 3162391) (lf 999902481301864468) (lf 3162391) (lf 3162391))) (node (node (lf 88859811120685952419553286) (lf 837765195719196718) (lf 122058139566136) (lf 88859811120685952419553286)) (node (lf 1026937276696404100) (lf 9371972930014716657754) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 811083) (lf 7674584201973245181964) (lf 811083) (lf 811083)) (node (lf 3408207) (lf 7969786155846221561878) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 7969876227838769135638) (lf 155659)) (node (lf 11879653543) (lf 9298086850338686091310) (lf 999906882167013438) (lf 11879653543)) (node (lf 4899528773) (lf 846753702403866636) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 7231979437793722482700) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646761) (lf 11543814188) (lf 118754235842586) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 15301640246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434569) (lf 124806381305882) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566565) (lf 738668411193950222) (lf 8389566565) (lf 8389566565))) (node (node (lf 82814444134824463330082835) (lf 14630469637) (lf 999890387747520548) (lf 82814444134824463330082835)) (node (lf 103916265447589) (lf 786508) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 1022424879901212728) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884832075838) (lf 122055723008020) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4228128795) (lf 138547525812320) (lf 6936804530807277813808) (lf 4228128795)) (node (lf 16980091053) (lf 7516979276) (lf 16980091053) (lf 16980091053)) (node (lf 1859747) (lf 7674485122781442850828) (lf 1859747) (lf 1859747)) (node (lf 3440943) (lf 140752387735572) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3424615) (lf 140747555536918) (lf 1597579)) (node (lf 11611234443) (lf 9371783757939645825076) (lf 936856481612562500) (lf 11611234443)) (node (lf 972891882211819716) (lf 1022413881966198798) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523751535) (lf 1153040261258608652) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887652990688889487364) (lf 95666438012974) (lf 7305658338692754096160) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 125351037239350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1022421579755667488) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 999900281875922958) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147957909) (lf 917511) (lf 1153024869706203172) (lf 12147957909)) (node (lf 65424767508519) (lf 119860995244116) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 1022435875286089788) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 6789140490831622602772) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 837764092583657516) (lf 1153025970023153712) (lf 11476967587)) (node (lf 17047216314) (lf 1144027563506270286) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563847118798918) (lf 6051207673089068548108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277113) (lf 6936696430122569564182) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3375473) (lf 140748628738074) (lf 188423)) (node (lf 90673421238057828838834188) (lf 1144013269854945332) (lf 999917878491414608) (lf 90673421238057828838834188)) (node (lf 12249124496039062568972) (lf 1022413882368851988) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722695729) (lf 6493929531958414721038) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 927820697673220230) (lf 442375) (lf 7969822190140798730272) (lf 927820697673220230)) (node (lf 97318524526761) (lf 139650460008506) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972369477) (lf 1022435873675477028) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248985273) (lf 891790798524825614) (lf 17248985273) (lf 17248985273))) (node (node (lf 5972893719) (lf 138547391594572) (lf 6936768496512700645414) (lf 5972893719)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 1558312547387064346) (lf 1022431477776384068) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3326221) (lf 7674638249566820237332) (lf 3326221) (lf 3326221))) (node (node (lf 125906229502117) (lf 94565516804140) (lf 1153024871048380472) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 1026938369496318038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807456308923179341512744) (lf 6051252709085342334988) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293509) (lf 738672809240461334) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598041) (lf 3375485) (lf 122058407641114) (lf 598041)) (node (lf 8707709976289488486564) (lf 9298185932829023305780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439695047) (lf 1022418280549646358) (lf 122609439695047) (lf 122609439695047)) (node (lf 111830139851395718072385586) (lf 122055320354830) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 622597) (lf 882793494874718240) (lf 10805715087)) (node (lf 12550824083) (lf 8043744288718243676218) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 1022418282294476848) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056379) (lf 6789077440436839301140) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 117656804786262) (lf 999903582021468198) (lf 14564139161)) (node (lf 1548349) (lf 16912449648) (lf 1548349) (lf 1548349)) (node (lf 140202699579599) (lf 140752723771472) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211553) (lf 999903580813508628) (lf 3211553) (lf 3211553))) (node (node (lf 8486285992611741450374) (lf 117659421818926) (lf 999903583497863228) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 138546787516512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 6789194529629104635916) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 7231952421693516349462) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 7969885235038023893014) (lf 548883)) (node (lf 12416589993) (lf 9371900848231422787630) (lf 999913479236878398) (lf 12416589993)) (node (lf 5436416069) (lf 1022425976460066828) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 7674728317161321299980) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 963864887183458348) (lf 17180721178) (lf 1812045835)) (node (lf 97318524510351) (lf 17046683702) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 124807857881114) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852564533) (lf 999890386271125518) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013723795) (lf 786437) (lf 7010555471708161441828) (lf 12013723795)) (node (lf 134702591025301) (lf 16912449612) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 124809469427768) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358887647) (lf 6125039689778361270292) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1812127759) (lf 125351842578439) (lf 999900284157624368) (lf 1812127759)) (node (lf 4228341815) (lf 1135032458745249868) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280612) (lf 5534689831825006821388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 792716001010728982) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 855771894291628058) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 117659824472116) (lf 1153040265016705092) (lf 12550758563)) (node (lf 6107553867) (lf 1022424877082640398) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 5903624714399380570126) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731940491) (lf 12080021511) (lf 6789194540624220913696) (lf 9731940491)) (node (lf 8781505959783715618958) (lf 138546787516470) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586579) (lf 1022435873407041568) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 1153024868229808142) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 16912449543) (lf 1153029267752779812) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 14227996756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691760790363645214744) (lf 124807187071036) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3547567) (lf 738671709728833556) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 11543347244) (lf 999907980739133488) (lf 8338730055520019054755)) (node (lf 5570601027) (lf 9298194954321929224270) (lf 5570601027) (lf 5570601027)) (node (lf 135805189808295) (lf 7231799293808627335180) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440955) (lf 7674566193072293806102) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3482023) (lf 936845484885409818) (lf 1237127)) (node (lf 103915460059301) (lf 9298086853637220974644) (lf 140752388227152) (lf 103915460059301)) (node (lf 12322920481182758551622) (lf 1022424877485293588) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 111225344864161882050265136) (lf 7305586271203111387150) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1187857) (lf 119855827861558) (lf 7010609512704666730528) (lf 1187857)) (node (lf 797232803100295312) (lf 1026922976333365306) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623812) (lf 846767996055027750) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140753999134904) (lf 936826794798612494) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3825475609) (lf 139647037456460) (lf 999895885439959078) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 15301640288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 140752723673156) (lf 14967070931) (lf 14967070931)) (node (lf 3424531) (lf 6936804515414115024916) (lf 3424531) (lf 3424531))) (node (node (lf 8412526040113556504708) (lf 981879283209945132) (lf 7674728341350577111096) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 8486529212276024311894) (lf 117111478853827) (lf 117111478853827)) (node (lf 909421) (lf 7231844329804901122060) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 7674593214670058078230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 3473789) (lf 122058541875226) (lf 1253511)) (node (lf 8707709976289488437388) (lf 1144013269855240244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532684431) (lf 1022424877619511318) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 6125039686479826386958) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 13825064965) (lf 891800694129475616) (lf 11879456909)) (node (lf 33538930286613) (lf 9371927876426256826426) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1022424879364341808) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756220) (lf 7305586274501646270484) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805747853) (lf 119855827910746) (lf 999906880556400678) (lf 10805747853)) (node (lf 68723570810925) (lf 113256140750924) (lf 68723570810925) (lf 68723570810925)) (node (lf 139652943790286) (lf 124809066119256) (lf 139652943790286) (lf 139652943790286)) (node (lf 3195173) (lf 999906879348441108) (lf 3195173) (lf 3195173))) (node (node (lf 1384489) (lf 126455514972206) (lf 1153029269363392572) (lf 1384489)) (node (lf 118210990497987) (lf 124805308178464) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941675) (lf 7674638245168773726220) (lf 1941675) (lf 1941675)) (node (lf 3490133) (lf 1153022669743390742) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 999913476552523798) (lf 1204357)) (node (lf 3154468899) (lf 9298185929530488422446) (lf 122058542219326) (lf 3154468899)) (node (lf 7047094345) (lf 124803965845516) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 7969885229540465754124) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 94565516541959) (lf 6936714450018637217824) (lf 9597722763)) (node (lf 131404458762415) (lf 116555749425206) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901350691461164236816) (lf 15234564122) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007253) (lf 7674638246268285353998) (lf 2007253) (lf 2007253))) (node (node (lf 46732801122323) (lf 15301640197) (lf 792723701350400036) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 119860592590926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 1022421581634715708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140203773386943) (lf 7010483405318030360596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1288063580033433614) (lf 138547525812336) (lf 7231970450385677025328) (lf 1288063580033433614)) (node (lf 8523341883) (lf 9371900865823608832078) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 6789068428839538032652) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375413) (lf 882787994900316182) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3342697) (lf 140748226035738) (lf 303109)) (node (lf 26941055131661) (lf 126455917625396) (lf 999913479773749318) (lf 26941055131661)) (node (lf 14698504387) (lf 1022435872199081998) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 7231790287708884205582) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 98962489376775) (lf 7674638256163890004000) (lf 1171471)) (node (lf 62125695688745) (lf 116560715481146) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 140752723378208) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 1153025967741452302) (lf 2023639) (lf 2023639))) (node (node (lf 963853893275631750) (lf 17046683655) (lf 7969930278730879074340) (lf 963853893275631750)) (node (lf 31339772813337) (lf 14362083414) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384981) (lf 1022424880303865918) (lf 14564384981) (lf 14564384981)) (node (lf 3227913) (lf 7674593213570546450452) (lf 3227913) (lf 3227913))) (node (node (lf 88255274378863047984037892) (lf 119858310889516) (lf 1153035865627951152) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 981901274516242516) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 720652908340920332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244349) (lf 1153009475603660822) (lf 3244349) (lf 3244349)))) (node (node (node (lf 204807) (lf 3424627) (lf 140749299908634) (lf 204807)) (node (lf 130304007577765) (lf 8412679166894570913844) (lf 140751984722008) (lf 130304007577765)) (node (lf 12322920480632667160590) (lf 124809469132820) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958547) (lf 1153003977508569102) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 138547391594550) (lf 1153024869437767712) (lf 5435957263)) (node (lf 1466419) (lf 8412643141396086767674) (lf 1466419) (lf 1466419)) (node (lf 14564368595) (lf 1022425978204897318) (lf 14564368595) (lf 14564368595)) (node (lf 140753864687800) (lf 122055320993806) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10805780631) (lf 1035944471588290644) (lf 999900283486535718) (lf 10805780631)) (node (lf 105016045559987) (lf 17046683744) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980336853) (lf 124807858159686) (lf 16980336853) (lf 16980336853)) (node (lf 3227925) (lf 828743702276407316) (lf 3227925) (lf 3227925))) (node (node (lf 56628540203047) (lf 11677384750) (lf 999913478834225208) (lf 56628540203047)) (node (lf 954873085387358340) (lf 119854284406874) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909411) (lf 999887087601975308) (lf 909411) (lf 909411)) (node (lf 3440973) (lf 7010555464011580047382) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253509) (lf 3383707) (lf 140750642249754) (lf 1253509)) (node (lf 34637904994343) (lf 981886979388424246) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781587041621250719886) (lf 1022435872735952918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056419) (lf 7231844330904412749838) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 14227767301) (lf 936836690403262496) (lf 14027202705)) (node (lf 93089501971846011145191444) (lf 1144016568389992506) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104419557713788998) (lf 1022435874480783408) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249050813) (lf 675621314945531924) (lf 17249050813) (lf 17249050813))) (node (node (lf 1319053) (lf 1135026961925505114) (lf 999913477626265638) (lf 1319053)) (node (lf 103916399665325) (lf 117655261069388) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556703776) (lf 17181925480) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162407) (lf 7969930269934786052116) (lf 3162407) (lf 3162407))) (node (node (lf 7046766631) (lf 927837185985052718) (lf 936852083566051388) (lf 7046766631)) (node (lf 127008023044291) (lf 1022398488668962828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 1153018271025725452) (lf 1958059) (lf 1958059)) (node (lf 3490135) (lf 846759200297549846) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155655) (lf 3342681) (lf 1153025968278323222) (lf 155655)) (node (lf 7046832169) (lf 8412643134799017001006) (lf 140752388063292) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 1022408384273760268) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1663147) (lf 7674692288364302270476) (lf 1663147) (lf 1663147))) (node (node (lf 1646737) (lf 3539327) (lf 114356189265946) (lf 1646737)) (node (lf 91276186993368266130636814) (lf 14362001462) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750412365) (lf 124805307432986) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 6789140487533087719438) (lf 1728691) (lf 1728691))) (node (node (lf 3422724115) (lf 14362386518) (lf 122056528953376) (lf 3422724115)) (node (lf 101716973740181) (lf 14227767372) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 846777891659677752) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884832141422) (lf 882786895388688404) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 103364831641740) (lf 8926396512) (lf 1153040263003439142) (lf 103364831641740)) (node (lf 16980091067) (lf 1144034160575987788) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 6789041407241773760524) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 972858890352525332) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3457381) (lf 1153040261929697302) (lf 1597575)) (node (lf 11745468587) (lf 102266661453876) (lf 1153030369411907652) (lf 11745468587)) (node (lf 14027399365) (lf 1022405085873045518) (lf 14027399365) (lf 14027399365)) (node (lf 138554371768492) (lf 1153035863212032012) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 909820592747806859) (lf 963865986829303854) (lf 738678306798600224) (lf 909820592747806859)) (node (lf 105015105872015) (lf 1026940568519524406) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912791167120) (lf 1022418281220735008) (lf 114912791167120) (lf 114912791167120)) (node (lf 16443547829) (lf 7010591488410552565774) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182981059645284720644) (lf 15436128358) (lf 7674692301558441803812) (lf 10182981059645284720644)) (node (lf 34638441930791) (lf 138552290541646) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 936852083230507068) (lf 1777753) (lf 1777753)) (node (lf 17249067261) (lf 999887088138846228) (lf 17249067261) (lf 17249067261))) (node (node (lf 10805772432) (lf 810742496027377708) (lf 846773493948710960) (lf 10805772432)) (node (lf 140200551866543) (lf 1026933971449806926) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 1153002877862707212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 6125039690877872898070) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1613957) (lf 3506539) (lf 936838887815544858) (lf 1613957)) (node (lf 33538124849165) (lf 98962489573428) (lf 122059079090246) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 1130491477332590612) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718383) (lf 675618011176157198) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198713999) (lf 98965107114036) (lf 6936804522011184791584) (lf 113811198713999)) (node (lf 91882494582086001678942224) (lf 126456320278586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 1022420480512458788) (lf 14698569875) (lf 14698569875)) (node (lf 17249001657) (lf 1153029266276384782) (lf 17249001657) (lf 17249001657))) (node (node (lf 1677910037) (lf 125353251864652) (lf 1153040262869221412) (lf 1677910037)) (node (lf 12416622761) (lf 139652339056726) (lf 12416622761) (lf 12416622761)) (node (lf 977398781112287384) (lf 138003609010238) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244301) (lf 6936768486617095995412) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 138550008840236) (lf 7674692312553558081592) (lf 99517413531813)) (node (lf 46734412161093) (lf 981902372954128470) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243881) (lf 855760899175301132) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195205) (lf 7231862349700968775702) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335889) (lf 3449251) (lf 140749836845082) (lf 335889)) (node (lf 130304812884133) (lf 98963563479092) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 1022405086409916438) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 882783596853805070) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 102263507484730) (lf 7305793446681575456800) (lf 5436088337)) (node (lf 12148170915) (lf 954865383100809274) (lf 12148170915) (lf 12148170915)) (node (lf 14564368533) (lf 122056931762214) (lf 14564368533) (lf 14564368533)) (node (lf 2072827) (lf 6051207677487115059220) (lf 2072827) (lf 2072827))) (node (node (lf 14563877013) (lf 981902375571374166) (lf 1153024869840420902) (lf 14563877013)) (node (lf 1126004373065261226) (lf 15435956326) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 122610245099727) (lf 124809469624400) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211543) (lf 846758100785922068) (lf 3211543) (lf 3211543))) (node (node (lf 127005338443943) (lf 11677564974) (lf 140749837238328) (lf 127005338443943)) (node (lf 1630279) (lf 125351842578528) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 7969732107153134878732) (lf 811051) (lf 811051)) (node (lf 3440975) (lf 999895884366217238) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286731) (lf 3473755) (lf 999906879482658838) (lf 286731)) (node (lf 12416524455) (lf 7896161322331974303790) (lf 999907981678657598) (lf 12416524455)) (node (lf 5436416071) (lf 1022420478901846028) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 7674701295563557027852) (lf 8389533805) (lf 8389533805))) (node (node (lf 7379454317793767374980) (lf 11543085063) (lf 140751984590874) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 15435874358) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 103360737280026) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566549) (lf 1153011674090078222) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 14630821978) (lf 1153012775078117412) (lf 10134659219)) (node (lf 103916265447573) (lf 15301640268) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 936849884207251512) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902529086) (lf 81370839990292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214780943) (lf 139647037456480) (lf 7231952435987167510576) (lf 2214780943)) (node (lf 1135011022429913260) (lf 138546787385420) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 999877191997177868) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 140747421319188) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3457383) (lf 792721498568917018) (lf 1335443)) (node (lf 11745452195) (lf 12080218164) (lf 1153035866970128452) (lf 11745452195)) (node (lf 1663051) (lf 1022418280012775438) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 140746884448268) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797105876965343236) (lf 98959670804487) (lf 999890387479085088) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 7516979254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1022424878290599968) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 828740403741523982) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295441557) (lf 1106032) (lf 7674701308757696561188) (lf 14295441557)) (node (lf 34638307581975) (lf 14227865684) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 122058407960636) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 7231862348601457147924) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 11543167020) (lf 7674728336952530599984) (lf 12013838499)) (node (lf 17047216302) (lf 8486529207877977800782) (lf 17047216302) (lf 17047216302)) (node (lf 108203214782563847118798886) (lf 6493929530858903093260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309881) (lf 7010483406417541988374) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3408241) (lf 846773490995822618) (lf 319495)) (node (lf 97318390292645) (lf 927840485727911988) (lf 972891875701358672) (lf 97318390292645)) (node (lf 12249124497688531337228) (lf 1022418280415428628) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129454063665) (lf 6789077437138304417806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842263877932630150) (lf 8926101558) (lf 999900283083882528) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 927843783054819386) (lf 97318524526737) (lf 97318524526737)) (node (lf 46734814781461) (lf 124805576458276) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443449529) (lf 1153030365788028942) (lf 16443449529) (lf 16443449529))) (node (node (lf 2214797333) (lf 138547525812300) (lf 7231916401692590342182) (lf 2214797333)) (node (lf 34638710399003) (lf 14630649946) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558312547386998810) (lf 1022435875822960708) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3162383) (lf 999895884231999508) (lf 3162383) (lf 3162383))) (node (node (lf 6641602578041397330052) (lf 927836087681400876) (lf 7674701319752812838968) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 1035945568885276758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 6125039685380314759180) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342661) (lf 6494001593950499291158) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598057) (lf 3391869) (lf 140750105313306) (lf 598057)) (node (lf 8707655931444491223180) (lf 9371972909123995729972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 846759199962005526) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023669) (lf 78072305106958) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 1089612) (lf 1153029267484344352) (lf 11879456911)) (node (lf 837768498751226002) (lf 963872581281824826) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443416773) (lf 846773493613166640) (lf 16443416773) (lf 16443416773)) (node (lf 2072701) (lf 6936651393026784149524) (lf 2072701) (lf 2072701))) (node (node (lf 3959644179) (lf 1135024762768031830) (lf 855775195645329446) (lf 3959644179)) (node (lf 33539064504365) (lf 17046683760) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144036915530088654) (lf 140754334384208) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3244321) (lf 855765300040679444) (lf 3244321) (lf 3244321))) (node (node (lf 1035920284480454790) (lf 119858445107246) (lf 1153025970828460092) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 139646433362016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 6936768482219049484300) (lf 1941731) (lf 1941731)) (node (lf 3375445) (lf 7674674279463350894614) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 999907978994302998) (lf 548899)) (node (lf 1400875) (lf 1026916379263762478) (lf 1153035866567475262) (lf 1400875)) (node (lf 5973286981) (lf 1022431474018287628) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 882782499758440460) (lf 7315693645) (lf 7315693645))) (node (node (lf 2885787659) (lf 981879285692973100) (lf 6125057710773940551712) (lf 2885787659)) (node (lf 105015240155303) (lf 125351037075510) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418129) (lf 124808529051674) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852433461) (lf 1153012773601722382) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161207443) (lf 1089632) (lf 7305703376888051138596) (lf 14161207443)) (node (lf 103915996881045) (lf 17046683724) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 124806918635576) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304358887615) (lf 6493974571253223391252) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228079639) (lf 125353386180708) (lf 828759095439196208) (lf 4228079639)) (node (lf 69823216705591) (lf 1144039658134208588) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598382910851810972958756) (lf 5903624713299868942348) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244337) (lf 828744798566563862) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3211625) (lf 936836688792256538) (lf 1089541)) (node (lf 12550758539) (lf 119858847760436) (lf 122058944872516) (lf 12550758539)) (node (lf 13893198019) (lf 1022425976594284558) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 6493920524759159963662) (lf 7449927727) (lf 7449927727))) (node (node (lf 11610988683) (lf 12080701492) (lf 6936768493214165762080) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 139646433361974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 124809469231136) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 7231979438893234110478) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 16912539772) (lf 7674737337554715590692) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 138552693194836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438467608) (lf 140750105632828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3383707) (lf 1153011674492731412) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 113261241024556) (lf 1153030368069730352) (lf 1351717)) (node (lf 13356277955) (lf 1144027563506401358) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 7674521151578461880332) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473723) (lf 7969714098252183502870) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3539313) (lf 972874282441244698) (lf 1368199)) (node (lf 95119232770189) (lf 8412670159695316156468) (lf 140751447851088) (lf 95119232770189)) (node (lf 100949364581849158054887438) (lf 1022425976996937748) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 7674521152677973508110) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 9060483126) (lf 7674692299359418548256) (lf 1140973581)) (node (lf 97318457409680) (lf 102262098198586) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544182333624451366932) (lf 1022420480646676518) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153056760913395896) (lf 1153035863346249742) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 5972959257) (lf 963886877550231636) (lf 792724800862027814) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 15435874400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070923) (lf 1022431477910601798) (lf 14967070923) (lf 14967070923)) (node (lf 3522835) (lf 7231952420594004721684) (lf 3522835) (lf 3522835))) (node (node (lf 8412526040113757855876) (lf 98967723868206) (lf 882806689014251576) (lf 8412526040113757855876)) (node (lf 125907571876035) (lf 1026938370301657174) (lf 125907571876035) (lf 125907571876035)) (node (lf 893027) (lf 7305631306099873546252) (lf 893027) (lf 893027)) (node (lf 3293511) (lf 999890386807996438) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384583) (lf 3506557) (lf 104460584468506) (lf 1384583)) (node (lf 1433647) (lf 12482723894) (lf 1433647) (lf 1433647)) (node (lf 131406606491791) (lf 1022425977131155478) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 6493974567954688507918) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 13825515598) (lf 1153030366995988512) (lf 14026940557)) (node (lf 64325524332597) (lf 1026922976333529146) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587207) (lf 1022425978875985968) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711436586065690684) (lf 7674521155976508391444) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684894357) (lf 1035947770123173978) (lf 7969885243834116915238) (lf 12684894357)) (node (lf 1423171021246464044) (lf 1026933971449659468) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 139652943757518) (lf 140752723837016) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227941) (lf 882786897804951572) (lf 3227941) (lf 3227941))) (node (node (lf 2751782949) (lf 11677859886) (lf 1153030368875036732) (lf 2751782949)) (node (lf 127007486189767) (lf 138001326563388) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958115) (lf 7969786150348663422988) (lf 1958115) (lf 1958115)) (node (lf 3408215) (lf 7010609507207108591638) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 936831192845123606) (lf 1335429)) (node (lf 3959808043) (lf 9371972905825460846638) (lf 140752388079678) (lf 3959808043)) (node (lf 7047159881) (lf 140752723214348) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 999907978323214348) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 11678031918) (lf 7010501426313609642016) (lf 11476770955)) (node (lf 131403519221903) (lf 1144030862041055286) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027440328) (lf 17181728794) (lf 14027440328) (lf 14027440328)) (node (lf 2007221) (lf 7969786151448175050766) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 15301910628) (lf 1153018272636338212) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 13825212494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 882808887701962812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 7231844334202947633172) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1318945) (lf 139646433361927) (lf 7305757426680649449520) (lf 1318945)) (node (lf 4228309039) (lf 981897974907617358) (lf 4228309039) (lf 4228309039)) (node (lf 1099008066820260036) (lf 7231790286609372577804) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424565) (lf 936831191234068502) (lf 3424565) (lf 3424565)))) (node (node (node (lf 565253) (lf 3359083) (lf 792723697592205338) (lf 565253)) (node (lf 24741897609229) (lf 12080513076) (lf 936857581124190278) (lf 24741897609229)) (node (lf 14698504331) (lf 124804100063246) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 7674512145478718750734) (lf 17114718439) (lf 17114718439))) (node (node (lf 5301739535) (lf 98965106982964) (lf 7969786161343779700768) (lf 5301739535)) (node (lf 62125695688721) (lf 117660227125306) (lf 62125695688721) (lf 62125695688721)) (node (lf 14698602707) (lf 1022408385884373028) (lf 14698602707) (lf 14698602707)) (node (lf 17114783975) (lf 7305793436785970806798) (lf 17114783975) (lf 17114783975))) (node (node (lf 963853893275631750) (lf 17046757502) (lf 936838889426518052) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 125358687682646) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 936853182742134846) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 999890386673778708) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414891845003001860) (lf 11543511084) (lf 999917876343930928) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 116555749523540) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 738667307118837772) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309885) (lf 6493992586751244533782) (lf 3309885) (lf 3309885)))) (node (node (node (lf 335879) (lf 3473779) (lf 891813885987192858) (lf 335879)) (node (lf 103915728511117) (lf 963869283820683316) (lf 17181687912) (lf 103915728511117)) (node (lf 114912858300615) (lf 124804502716436) (lf 114912858300615) (lf 114912858300615)) (node (lf 958515) (lf 720654007852548110) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 138547525812278) (lf 7674701306558673305632) (lf 2214731789)) (node (lf 3691421747) (lf 927843785336537146) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 936839988602601510) (lf 119311307530437) (lf 119311307530437)) (node (lf 1024123) (lf 140752387686414) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 116557158940756) (lf 828753597881057318) (lf 12416393367)) (node (lf 105016045559979) (lf 126459138850916) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794261) (lf 140752723689542) (lf 1794261) (lf 1794261)) (node (lf 3277077) (lf 1153022669609173012) (lf 3277077) (lf 3277077))) (node (node (lf 88858040197222780681601030) (lf 981880382318624814) (lf 936849884542795832) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 1144034160576036954) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007727) (lf 720652913172807692) (lf 1007727) (lf 1007727)) (node (lf 3457357) (lf 7231916392896497319958) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384581) (lf 3408255) (lf 936857579513495578) (lf 1384581)) (node (lf 26941189316623) (lf 1026922976333217846) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 124809469149206) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 7674566188674247294990) (lf 2056403) (lf 2056403))) (node (node (lf 7674638256168252850316) (lf 14228168788) (lf 1153035864554209312) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 9298185936127558189114) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788950) (lf 124809469362224) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980549821) (lf 1153003977911222292) (lf 16980549821) (lf 16980549821))) (node (node (lf 1548449) (lf 1144034161180262490) (lf 936839988938145830) (lf 1548449)) (node (lf 12685107381) (lf 1144031961552699468) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 5460875833932270125068) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 999913476418306068) (lf 3211559) (lf 3211559))) (node (node (lf 3288670245) (lf 95663954690094) (lf 1153035866433257532) (lf 3288670245)) (node (lf 127008023109831) (lf 1022399588180606988) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859787) (lf 7674674273965792755724) (lf 1859787) (lf 1859787)) (node (lf 3178841) (lf 1153024868766679062) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p35932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e2c0dd53b3904a219c43953b1852e07b23b2c8690ec94e560b4939490b721c442d866ca75f4ebc4d8837113494ebe1b98375144d1cfe39f8070a75b4ea409093ab90021d6e435875aa753105c29c53a780e202b49d2d39b0e75200e401886527471dbc0d252dd82c204ea3a2d2dd0e894e8643387a2a73f1a5442ec86710ba19b23a7c8690e9d4e761d682aea7274e4c565539b90d61d129ccc32b25cd4e5e0b5939581f2023a9c9c39715254e4607d808ea71f05b436a538d80e206f49c5c7750e750f9602383e48e7f1cfc090884b0ebd4b8e29c87ed80e24b8c402449d8836055c2bc8539093a200c43287eca7131ba437683ac8eef21943bb5387830a09ba9c2c16d011d4e0e936868f0bb21bc22a9c35726fe154a939c38324e54cde3748647266d4e0637182e302e64a142a6937f8f761f0c409537d8dd21afc31f8720a6f71b941cb881ca52f15f494b8808866f1adc19b537981f2069a9aad3550e411fe643387f88fd7207c3f5537782da08549bac0fd011d4dce3e187baa6e3062c844536f8f4a20be42a882ea5f71b941cb92faa6db1b94171839506a54dae1ff85b68e131b84384866506a54da694d886ca6cf12cc2a553658dca05cc2a7536390e22062991c6ed074e191c304843f087a4c8c1b5536190da1f8e43e87e29be3091c6f8535f8d5a18cc383535d81de0332991c2eb26450cde09b8336a6b70fa42d6531f8e6e4c7a9acd2e300e11eae43287aa9083210443887e48f5f20543d75357896613fa9aac67b06c54d4e3168706908b21142f55351826e40aa9a7c6c10e3d4ca6376868705d60bb4994855a8e631cc4437534d8912195a987c6e30866186c987534b846218229a4c6ed04620e9c32387250cf60daa99fd33f0ff14d1e43e8808a63f1b8c2a7854d0bc24c7a932c6ed087e49949a2470d8dc21c329a2c6ed046e0da243dc6390e192076358870a8e6f1b7c43d887f0e6e1cc4436880b26891cce399881ca5cb01c49728344a68b153c2a685d90cba1bc29a1c62d0e1d148e29484fe85af12ec25e803485a70b5c04282d28a3b148c33c851ca68318ec37086b107421c2299fc86711014cf621d843700694cee37086ad0c661c222d8c5810b614ce62c4864107fe1b0c2de46fb8c361a3c37d5337874e1c8299ac20b0b414cce2c4858d03d920fe39b883f0bd5499e2f5886d10fa20fa408c81124ce1c3a998c73310214a2630d86e1265e1bc44368737101221ec944532f886a18e437086590cba1c1c252854aa65b21c4405532b887e4ca621e8034a64f1c1c252c4a510154c961c2862504d94c8e1768034a6434c0c440531f8cc61c1a98ec58b0b1a00d298dc6af0e0d4c6643a87df90aa1f7a98bc653262b21bc438884ea62749a4426531188661b84987c87f0e62202c43d873710da1bc432e854aa61b18b4985c6e10e114c262c386a10c421682983c1b303e54c1611882b2a5db161c31192ca8f274bb443d47358e6a1e4a3c6c5af0f1a4c0e433882ca603086415d8288a4df49bc2f552ff81ea0b6297ec5eb101e215442252fb85c60d4a97cc5db0bd2195c13d8458a5ef123c14785e908b14bd610f82e306b51c1e3708706a5e7152c22592f1901221f43ed52ef90124bb643e886c8f1f21543c7413d81a60344014808302794bae0f5864303dd4ba60878132a5cf0d0c03892e58f5a4b8e425873ea5c30edc2014323808a082c0d581d286330c6433a8322a5bf1d6c96ec86b0ed9044e08981110d114b6e1728362a5b319ec343851a8a17140c2858688a207440c85a82092185440e102820721a143e696c9103083a43e296cc41f083643f296bc5890b66182296ac1ab03a14b4e34f831ca5a3161c2c583dea59f0834105826ca59b4b34876841521f9439e87390f5081a43b2873c4130832439a236c46d077a1002966c41d083243a2965c6ed0456182284bd097216207dc853509783fa080c84b52c983f2081c85852bf80ae4afa963c29707514b1602b820f011d4b0e1d4864707594b06102833ea57f07bc0198404a57b442c32790fe84bf097c16d52bba1821c6486252b98b121ba435f8688a56f0c4c34d81d2a56b0d2c959c69f06414ac6186834aa55f05d40bd83208eeb21ac3ba52ab84164aaa956c169034d4aae02b81ab03dd4aa607980f91bd94a9e14b8057041a07c23e8c8690fa11be639b886d0df11ee636f87b10f721cdc399886d102215342a7865d0bb21be2952c6e70c421a84381470f8dc21ac41d1870ea547217443387b4a543020c2a3529f8fc217ac3998846a53b12b429484fca4e312fc37592710ab610f4201529b90fa1ec294cd2830af54a5e43e8816894b1cc443f449f893e021c2525295890e10c422552658d0e156a8f4d2650ab538168f48e05088a47aa949c4870af949e62bf86950c3249e2948c2e506414a3e05481b704e54a36294857aa517161c2cf52898dc218e421a87070cc6152a943c4290da54a160b9835aa50749a440b52818dd612fc2b384390ab549fe348861d06ea1bca93ec87f0f6721c43d9527b85c20d4a93cc1b90b3149de243857aa4eb1b84404880b0e6e1cc4436887f0de21754383527384560d9a938c439097e156a937c871108149b637184af0a9549ae1db84210d361a741f0526990fa21ea933c7331109499626284c70069498e21883e908a94986041808905b5) (ReplayFast.packedGroup 6 0x1a6436a53e7886a152a9ecc4d50fe220329dec4330a9d0b2e39d879b05954ec628e851b098604ea9cac3cb0b254e0e10f835aa7031ae49b3c6450e3d13f63fc84fca6b703bc068447b8bf611ea8c3d1870b5649129aac3b708094c8e937882aa6234cc42a5530182aa4b9a97cc72b0e5d4bd61d7921ea4db10cc936479d8d2a1e72979c03927794ade11893228aa71b942a952b18c7a4be2942c6e325e549ee0299412a4e3161c9f35263872a4e028f4c6df270521f637591e88f1b16043c6449d81ce1272438c6b326b521ae374935490d3183c988486784264ada432c05924e1218e372928490c318d4931485f8dd64f6242cc6e524f5215602b93b090a708549ca484b8dc64d9a424c15f069521163189300827b015409e483987264bd240ec6e11039208e10992b084bf03d412f43578dca0d5a2c9c57f0b25047e01d811e8b5b16042d641bd807a06f20dfc03d037d06ee01e81ba879f00fc1e743cd807e0f321e8c03f07a102c601c80b0815b00e405640af807202ba059c039016504e60268138824700ec09140c38096030a0f0c04f03c1078e02781e283bf013c0ef41278076049a1e9c03f07a5070601e81c083cb013c0f2412580760492090c03b02410fb602883ec87df01441f743eb80a20faa1f8c05107e11c2e370870a903f21c4411475790fa1d5a3e5c84b0f951e0642587808ef3212c3bc474990961d223eac84b10711e6642587988f93212c3ea401990ca00623e1c8650f911d76432875c8e831f0c3a047a78f861e9a3b5c7c30ed51ff640f87fc8feb207c3fa47e1903e1f8241ec8551089209642a8852821b219c086479f90ce1e7a3f8c8670fe11f3e43388248f831f043e7483b8f8220f2403c7c1100d1f663e087d8902b205441d47bf902a1efa3cdc8150f351e0e40a87828ef720543bd472d90d61cb23e3c86b0f8d1cae434872a8efb21a43be466d90c619b2423c8610cd9210e42f866c8eaf216433645eb909217aa3aac8470bd51d0e42185ea821b1d5408647418eae0432038c74300e11cee3a080708e731cec038472f8e7201c200cc72f00311cb63968018a8330f2c30b8693089a02a413981b70b311eee3dd87c3282f221c985480b873a05cc1aa866b0dc20d5c2f486650bc64c2c43f88711016154243dc6e110f50d4e372835286b71b941ad43558dca0d521acc6e506b11bc636f86f08def1b7c37b454f8dc6153a2a5c6e30a951536371854c8aa31b8c2a845958afe16522cbc57f0b2d16662bf8598a7ef01649fb53f380a64fca96ec05525b94d76029935ca4e71bb4939534f8dd24d3a983c057260d4bae02b92eaa66b161c99a52e980864ba2970c05925c14c961159324a82b18e498d52db8dda4b6a236c05908d94b5610592d483d7015c0f541ed80ae07b20f7c05703dd07ce02b81f2880b0164202440980b21022201c0590805100602c8400880f016420347238dd21c8a390c6e90e411c7e374871e8e4b1ba439241f180ae07c20e8c04503a10dae376836a8ab71bac2ad41b58b1a06d21e1c58b0785033e02980ce81a7014c06945bd8b1216f209fc055027d050e02a8142828301540a040d180a60342065c0530195033602980cc8177010405d4133808604ca09dc055027516862c385a08b4b161c2d245bb8b1216ea2dcc5890b7116de2c485b6839f01140e741d7808a075a0e9c04503a5075602281d487bf011c1ef43dd808e0f721f1c04707c50f8602383e086c71bb41b143658dda0d921b3c6ed06cd0da63768368a4ff1b7c93f45a38b0e168a2d3c5870b4d1c0e3738702a7f3014c9fc5363808a4d8a999c05726654b4602392d0a4d7011c9354841908217aa395c72b0031504e06580a328230294304540f80e2047c3ad873aa09b4134859818b1d2d50368c5864f2301502e770818b212950265b689f90576271aa03c4050b160efc34454058d1204649fe54038c0208dc11a8689280313042618034a7ff43748ff857924094ff630093fca75b054c01f93aca7fb17fc053931ca7f745348c6832b1fb54fe6078846127e54fde1de8402a7eb19c433b86d2a7e7029406653f180a6015c15853ef8d36161c2d086d504264f7a9f6c69b0da54fae30c81b904954dae2c4936aa7d3016428e53e78b1a18040e9826ea7cb10c42438458a7c73af413f91708dbb1af434e853d0dad1b6e36d866f0db94f860b0815f0dad4f7e36986d527bb05b41a553db8d3a138434453d98d3a12e434453d7a14a3c9c17c90cea6c701dc01281d29ef73dfc72084531ef51be636f86f88b5f160431b86b50b5d21be9b1886e8b5f07742d753d582a24b9a3cec79d05fe0ce436a53d38d1a1854379c6df0de51e8e35b813710ce1e8c19953d18d724cda3c3c8550f0d4f3e8968f6905f247329e6c43524d94f2e1bf93c98086011434f92908deb1b7c37a527b843e49ea9e3c2510c111fa642a87e88f63010c02081868df31be43d853ad89a24eb2282c5050d114f161778688a7871b9410f839306a54a8e951866c8f1b18dc35a81dd0f1a0a323c4c87d0f114f062c88d7aa77f07dc67453a5a74a01c29dec071274a02ca9ddc043008e4ee627985270af525ee2af897a9013202443e88170af520b697884468b3f161c2cf47e7905a219c3f3459f8d36167a9dbc53d0a35209e42a8826a76b0e8c53b473d90ca1cf4038538b80e2)) (q (ReplayFast.packedGroup 6 0x547e30b951eaa931d243af554781060b62aa2c4330899550e9ac954290d70e9c4355543900a14d2aa0c6990da554fe30d86f6aa7b0864145551984620daa56fc22b07060d8a199c13706652b5e56f848715ad54561ce8ac8821b5454a8c9331110a04349b58b6eaa335464a9b553b8c4a1c0aa8cd26d162554565b6810d16de2c4c987936aa7cb1aa434453b98d622a42332c81326624dcc4428664a6d720745484b7d8c821b0c9b54b7983721a542ca481d874620724e6c2df10b919961ce870d0e16178c332835a89630e94258476b86e22162258c63b0e1906764e686f0823b1a3c37a410d96fa2b240b98b79033a2a445be8ac902e60b8c1ca880f101a204c3ef87e90ff24dcc43183550bb6178c2f482250436088c0868563164a15b4a8a410d8dde2b241718929125a2d645898487252a4f94223845501ae02b43a3874b0f7e158c1d9801906f62cd409a811d096204320cecb7d159205cc5bc8a9116da2df4564839505c605cca6a8371147e1b8c407880d10264cc49a387df27421fe43b5937310ee205c41c886313ee085c2ed85e90c8e4ee42b68b432a2a04dc19b819d03b2546405e8719056d4ee659285490ae22d64a9d84b70d5204c45898487088e0f149dc553b8a9215925becb7d2a7654f4592856d1686507c589553da79a54daa9dcb7d0e4e20343fc8b7d152254ec2b685632a2954ee40787e90a9215c436093372a2d2df6382854916fa2db2a9cc487162554de2b18b34aa6b0e6410f8862aa67089c1385531844e0acaa97c2270c1154b606f80b2aa5705cc1ac42ff83720bfa4e6c61b139954a6257854caa4f191c1d38724aa3f0f2c2cc54b5839a0c825becb7d16dd4d5e1bf82e5296a54925bed51f26ad294e525848714a52de65be854f0ada2de2a92c37f29e9547e38c87110dda159434e8b132a3e2d0ca1686910d1a28fc5b0837f05ca4b6c2c393db0bea4a2aa8fcb130c361a74497892b0dda15b425b853d2a3e50bc37b869106da28fca91c2e528064b6aa8fcb5916262c94243843310ea1f7c3f484472a2e0f1411884f303060d9aa66c1312999547610882d8a6af2a44a8e8b43026e1adca8f8b13283e203435c869d0ff24d5ca90c5270da5547e59a951523d21fdaa8ec56d0d822c9499b84351626545c3f2932d0e62152ca8dc65d285d54665a18b13026e1adc9ab85270d721a7436b942f0672197c199551796b22c9458994e313ed54565ac8b3529ba2d0aa89c43326c91e9e0ee83368cdb1e9c33645eb8e6a17aaa88c7970f560d12a87c6f10f261c2aa86d40306d1542e3618688a93f1904a4f55098d4e4a2aa51c69b2945541e2f2854aaa0b186c5c655038d721c8aa80c09d00692966348868f14b153fe31c870ea9fb186c37952638c36510a2ebc5d70de520460b992630a9a178c40854fb839a16824e6c61d139953e636185b8a6df4dbc19854f78b021ad442e54f585ca0d92581c395160553ce39b870aa9e31aa409884f2a9df08dc1b34b7d8a9e153421984b316f92de621a843316f10a2e060863d051553b63de875d023d53ae0a1811506c953a63ab886ca9cf0b8c19b54e5876e13caa71c0c10c7a4f92a70c7fd09fd148e09b86b7095a148aa6fc60704e1537609b86b70a524d5aa6dc1370d6e4d5aa6cc435018218f422c54d785c60d52a6ac7b906a9534e0b0814093cb0e7c1ca89e4a9a3083c0f8486b8c8e08c443554cfa5de153aa66c6a90639532e04184a8a9930b9418e5455a8aa1c92a2cc38328b1099e1338608a98f057409d54b98c7221ec24394b927c953163ad8738a987073431185a6a9831a3ca1792ef24d952fe3248608a97b12b426a54bb84560d8aa5cc1930af952de1728688a96b0da4a59c231075d52c643f87310de152be30a868d0de152b605180d2a95708ac96d54a9846a529e11b82d6a94b070c13654a38d764cd2a50c0f10951527e1ff8478a93b0eec1ee549b8d7e18fc38f5275a4ea152c2ec85e10de21e4c38354998d2e217299fd33f09fd52361f385b6a66b16dc2dd85ed0c864cd4a4681eaa92f1e4c37954958c8616daa49c1af039d52463fa8876a91f189c304548d83561682a45c2e1290b0dc4a425489876e1002a43d42f090e5086a108876a90b1bcc9b48354a907185c2948693095a0f2c26a844729031f7c3f947fd8ffa211aa3fc63f0d7e10942db547d8312401aa3dc13b0052034aa3cd0ff21ee114c742547790ee1bc2a3ac165069551ce2688f8ca8e34cb42a5546f8da61a7c1a5546d8d1e50baa35c529249951a61e687c100e1519e93d847ca8cb1cc43fb546390b621faa30c36d0de5517e9988846a8771884a1d54478796511aa2ec10f0275516e0af813aa8b308ac1b4545786fe0da2a2ac5fd06cd514e9309451842a0d2aa27c435096620ac418932d0fd61ff42a8845d032a1402a26c2b3056a08bc0f7544b8f361ceaa24c73b0f360b229cac6172729511e9ec926ca88b21fc996926ca437401c27c921aa8874bbc37951e9a65a1cc48f45441879614a4256869309a950fe09c943d8eca1cbaa1dc6a1251550e632394378d721c7aa1ac647269d50ce243923ca86313543fa8828a85f186c3784861890e2182a16c61b283e50ae97786f0a85303c406854278fd2203aa12c645269d508e0c5857ca8431ccc2bd541f89665076219854aa83721d43f493e4a827) (q (ReplayFast.packedGroup 6 0xabab29c0f70951512ea2582c4ac9f05b404782152c9d594619182aeac9f084c137564d81ee1282b25c0c9263958ee10981d2abcf329c65082f9188953ee409937306a94b0635394fa8b6701342d98e5c8fdb1fb42994ecf8e761ebc9604c438bda17d41594c418a6a1f2440245b398863104028804f1d9e3a5cb1d85b50b661b4c36a850f2bcd59260d982eeac8f0c8cb1896458c464a2ab1dc04f1d2e01447678c43188259140f7802f036616ccb1f963b027d16ce34e85b2ac8b0144767808d0112591476d850f080a00c409f5645809e3a5c10785270db558e635484f31d1f12dc25e813e8b67014476785b30a2a3b7a4adc7cb100916ceb1c804f1d2e3b84b228edb12b6022c046813f005e043c2d981ee92b7591476d8ee1028658e40288ecf0062043c20285b39c8a0144767804f1d2e16cc337869f24d61a6cb178ec71d1e13442c8895aac8b0144767804f1d2e3b84b1c8161027e043c34f926b0d9e1a6c7228ec71d620c8c74782f90b222302b1cc04f1d2e01447678c43188258e40b0850f084a04fc01895e30b6a1012b21d5e30275590621c847eac7f144c28c8688ac73014476796390a321b4ab1cc04f1d2e014476796390b6a3104621963dabc6050ab1cc04f2c723a5ab1dc08b01124afab1cd63902be1b6ab1cc13f005e1b6cb1bc20f03dd58d6087815b027d58ce2da86d2a5d3056c97456318356073a4edc6910d1a276ab17c3230b710d8e175823506c527f624a848f13f93826704912904864692b16c6c70d9a1a22994c687265158ae3038235046e21f22c9c3cb0b2558a6358930aac4f162436193e5896e4f92b12c6af096649d2931d263283d21c62c08870ac471bc497793e6ac4320249f3561f85be1adc3ab561d8c521c82a11c48f086a18bc30786f110ea21b443b87e9268e1ccc22c94230a9d586e01781eaab77080cadd56198ad21c92b0bc15f0281585643a88250ca14ca62ad843f2651584e25f851aac230ffc361851aa7471cf49d1560f8c4609c2a39c43108a948e691c947324b54d869b086f0ab1b49a49af4795845208b4ac642c7840e03840568795058d583607082c5015a1e569cd8794ac171b0c2db5609904e203a2c9c593088e581e3f08828a50f4a1c1f256058cf21b4ab01d3e72c034cc443b86f6abff15ac24f55fd8c5a184424a8650abf7086c1a954a78d0e5774a538368abf319ec18d481f903e213aafbc16b2beb03ec0d355f385d204a418e55f184ea09c40e1822d006957be34883710de54c4e9898706a9f7188ca7d55238dda548aaf6c68f0de157ae24f84a901e2120aaf4c2f90375579e0af86cf0d92579609f95e3822e045434455e1805e531aacfc1612b3d577e268810302455776175823506d1576e08f833f867e57663d78760ab7f10341d981212b7e0f32aebc5ab03c1575606f8039029e049c3af874926b2001405747858b5607841f887d90f09574e3be81df04ee032aae8c03901c61cbaae7c0df00720134081873eab9b0c44099448182360be426884f3063e295a23dc47b0901572e028804d202d572631f87248f371cec3cd82c6ab8f15e492d55bb809e00f40d495bb03c21df43b9872f0b9206f2ae2c3cd0e9b1f043a6546f88560234045946eab8703f425455478112551aae0c1212b7f1f043b155bd8c9e497aaddc03d0b8a16fc9c655b9811a021425353178c1e4c5aadbc4130e79088604682d8843b10743278289051a087411080dd25f156d62f9860704d956ce0ad945cab63080401e804d02964d62ad7c153020613e409c55ad8a8e1a7435d868889bf137c2748688ab57138c1ee55a9905e210aabcc0eb2af1569e0818120ab4b06bc0e955a3841607aaad0c06d00d201bc0dd877b0ec21d2cacdc11f001a02b2007c06d00d2003c009959aab3f143c09f559d8e8e02b2acdc0ad2a920482accc1050241565e2318515080156563ad8120ab271dec3b05591878e2cc20f1c32b0352078aac7c6230c12095c2d0558d85d200d2ac5c09301855626034806f048a0b12ac3c09d01d60332ac2d30b24fa0d4aac1c21103a54c5e98b86f0aa2f4cf4a8b55818d5204c418e83212aff084c0e8557d81f24ab2abdd3af1482271c1b78acaaaf3027405d5577897e147aabac6a905ae13caab9d3b30b2555c606d80d9217955be07380dd1ced3cbe01d803f007a3cbaab6c2a7075d55ae20d8d68aad3356467185ab1ae9559e3bd873a8ba71cec40a85d2aacb0274065535588424d52ab1c1a90375558612d81d0aab70bec6658ccd194233242bc93acaa97317c17d8ccea6d70a6c07782d094b31ac4a87410daa96157c2b0810d2ab64d5c5b68a592ac221b4934936aaac350bc589555f8e1a4a0e941857caabb186c589555b821a2dbaa59c36929660d92aacc6ed05ca1a7c1b486010d11555e1158366939b12b44e6555582ba0502aa9c0ed01a1554615c80a904e1545e32086089cf7065473d419d8d460e0417287030bea0da2086c19d021a51862b08b4e90d70b7ca7b419daa9615a42b5855f10d61c645b6952524e6067443b873316b22d0c5928b351626121c946486baa96157c2b5951716da2cd458987fb0fee1a3c30d87e90e625184435554f85f2374aaa6c20326b1552e0868b4e833b29640ce5517821a2a44a8b8b4f0abe552aa8bc569169d21ae4359516aa972d6459a85231685) (ReplayFast.packedGroup 6 0x191439256c58ada549aa12c56d28490eee1dd83e2ad7711bc23a8608852b0a5414f8608ad6703dc05080baad5f041417c811ead53020c04584a0ad170584286813ead0b00cc0e953ab807a0534026841f2a9914ce09093ab0a655a0623893f2acff101c2048087005a033ab34c47308014a8604392a0ac9f07dc0d481beac4312dc29e869d09e5575e0518295019d556e2108473291153b614c81ed0056033a9dac03f082e4d629c6c42709e20f726a1cc4b0b56315a165c64f0595330e60b8579183132665aa85bf16ad231e6a185791a811ef664c8579192d1dce30096c486f30de43128671071a1c0c39386012d561a142c3858b0dde158c1f187bd0ee609ccac18cc3062204b4094945904221624955938d02760eb44638d0b19b231cc1958a94a73312bcb10492380e601e425485870b160f8c491890311e6246cb34892ea71b5ac42fb860102760eb468a93fd01de023c205842518ee230c698cd491822342c66c8c73041200e406f8155273134560298073056e0b62661c19f030d323646188c7959a0e5454a48c3873a4ed245fcac311730e5c54547738b0e162c1f187bd0c025aac34186850ce208e405c80b70302096c19087732d6622e498e8119191a22ee10a88489173161c2c583e300f222ec46188c7117e22e4b299668991b19c434283211a2a053c2c3858b07c6015498e8101023e1d7c3bc8cbf191a5aa4b5d9563198d32366468cc29a2b161c2c583e32cf23152646cd17130a080c0e0477384b616242c68c89042a07bc3b94c89ad3a330c68482fb189d1dce646825b2d3a5a2c11c8cbf1912317c62a8c4b189e31242c8804f0352085436881bd05b25adc3b9877504ee1df439c95d701ce315cb278c58991319c434283210cee3224b29808b011a10ac1a586d899135a740cf938d05f6322466181050da2556a3dec6012d5619dc2fb85ff0d061a142c3858d0ce208e4138826d016e0604b59968b0f7a58ec0e993630db2334c646808d01124c74b29854702020464287850d18ba11e4ac3968129da345417a8d30a9db053c08f875f2cfe4d64645c0d918751ef6b4586850ce20bc418e83390da25abc66996b7191a1ef46458cf51926336c0728105009e5a12646c40b2ca64efa645d6b72d161ef4a768c9919163234268804f01ca5a423decc4d1896039402787bca9db0414a7643798c4a0e34300837902fa09c41bc80f90c4a0e3433896c90d0a05e4956831cad9318040be96c584e6560c138569b8c9e32cab25cc4502a632d21bcc38d1956189433887030c025aac2c385890b1a162c11c86ef0ac60f8c657803f2c961d2c9cd87bf2d360604643827304e2300c108958305e20c440948379194e0d3c65688551946013c0fd8cbb08325b1439c814b18ce0154b4493fcad8b035406b82d90536309ab58c6770ce21b62b25c5870b160f8c657964b2d3731142c3858b07c632bc65586850ce2321c0c381052d36328419082fb2d62329c3688cbb2cce5b12b58ccab05f618042c4858d04720544100811f0ebe1de4b5c96b119455a6e62285870b160f8c6578cab04b65acc6528ca3009e07e4b64963b2d36329ab64cc45190e04142c3858b07c632bc342867105e20c743688cbb196a10640a9968501d2036c6598c27093e11a465b564b8c025aac11c8181190e09cc1388c030422560c04a96c7025202b465980d501ae570c24f82d9184e01e4b2556c7888a038c05956c58b22295ab61c17d190d5b0617a8151023d5afe21595c2ad7b209440756bb99ae322c08296a8ad2f046498e53bfad2e354c20a8d68997f32fc9df8cce8027004c0dd56b985f6558a9c6d68b1a6a331c6298d2119ae34a465f9697029e164402781a901ce4e32b5bc157029e316a3dec73d06f71ef41bd56b58ec21efc1bd56b38c0216242c696b1a59e07bab57d68b0b12163469a8cf11a1232446298d21040e0394109963b029e041420c82f1023e1d7c9ac804f03de335ab56c0eb2ac95aae022804104e55aa60a7969d29db53b41bd56a78f5a0d12b52c0df2d47025405655838b0e1634ac156a181d2036c61d569f8656288ab4ed69d18a60bcc624569d85ea0be4663569b85ea59e2b4ccd290af234b265fc20303fa32fab4bc41d083235329c5c1a927155a46b488738ad2b037c0738c16ad271cf439c87472b371d6cacd56918eb6049ab47c4f107c55a360c5818f03263e6ab45c03b007e3152b44c0ef2d0f0a6c16c567f81ce053c01d875f0ec24d643df841d2cfd5a1601d940ead070c44b1d56719ad215e46ba564f80b218042c4858b08461014b29827304e2011410980fd2c9e59c40475681809e012c6154ce9813a033a669ccd31a0207e46744cd3840e07f4669567f86f634d24c0c04f130233a2b2ec4252cb935c665b8d670af235c2b3ecc5b0af23162b3dc0d726b159e65198a3b079628bab3bc40f0e7158ee2c3858d2c7559d62338402ace716446574c7780a2013463b42cb81ca0b2ab38c15f2cdf19dc34185890b16148428f8463080559b62c4858d03dd59ae2f48550acd312541e58d4caccf32bc2688cb4accb11a4ac356638b0e162c27183e0acc301ec04280f701fa49c2b2fc8150e7559762c4858b0a121012b2dd39b015935de6bb8d6d0af232f2b2cc42707bd595e2139652930b330c2c88d0c9303161c2c48981130a16fc4c4565583de)))) (q (q (ReplayFast.packedGroup 6 0x5c648d388672346107cb8f8f4707b60404011801d0e7e0484028804b000a1d7c8cf8e990e9203b40478421233a5c24b7e519bae321d9c8d3886723465c7c7a38101216e5bfc8d0857923364eb48ce519b883e0f6c080919b0e7e0144025919f1d32469428a955aa337413c014803119e233cc2659715010e46a40c697112336469474c83e30e32032c06696810e52192415286210c115bfe0c38f472e32469c43391a3083e5c7c1ed8101005203dcb7f919d09a21cfc028804b233e5c4c74c56ff9e8e0f6c0808031084e5c3c39f805100965934b7f919eae63039c06c80df23423a64b328deeae3303543b38023003a5c64047815d216e039c06c80df23423a646f7966523495c66b8c808b00525ccc6f780d5234a599474c80d92e615cce06a80d71d32033423491a4ae33468407380e32dfa42da3f6c42308ce10023b3d1a710ce468c20f971f1e8e0f6c08080311fb601343b3919d09a21cfc3f684f509f246948cf973f0846468407180dd1bde3a64ad7c4732b0d1fb620f95948ecf3f6c02691a710ce468c20f971f1e8e00ec1ed95af0ece42dcb8c87ed2e655c6620f9715009a00ec1ed84272342039c2bc93a2ae2b00c4b8755af809a0f6c080803109ea13e48d2919f08425cfcba047678ece469c43391a32e3e3d1c8cf8421083e0404018970f2b291d9e7ed804d234e219c8d1841f2e3e3d1c1ed810100625c54ad787670eca1d6c090817d1bde57448d084272e1d5c56b8a96fcae2f1f640385715805e469cb8a8fdb10ce468cb8f8f472e2e07acb8c80e301ae468474c9723054e05a48cd832923195c660269743083e00ec1ed80290e5e1f441f884512e565c62b8bcfdb009a469c43391a3083e5c7c7a3803b07b604049fd97172e460d2c8d082f101c6503ab8ac5a90b565c52ba1c41f07b60404018808701aa5d06b87873e8fdb039c2bc87ecae7f100423196692342037474c573d81e25c4ab99d73323415cee2359586ae6700a4b8891a51d3211a407880cc90cf219c85b97331fb65ce60c4904eae6f1c641d6573382c246942868140aaeb1b2c36295e290cf5c7c8d38f47004600740b58867234255d47ed9739233e5cdc214973323395ce6aba8fdb02d6008c00e84252e6f023c076972b1d3155d60b5803119e233cc08b81152e6e467c2129574ae6f469c43391a1083a05acb8f8f4707b60404011801d00620144b99919d0852023c06a97358e7e132c1ee573380a2413c20e803b07b605f46f79725812a038c9d29708ae3f3d1c0a3815302a23f6c8d1971b2319219e2158866ae3733c4679971cae2f05740b493faae27119c06656f7823e09d63b087af068909ae13585f504e9589e028873eaaeb143cad6840490cf05ac07d96ec8b6b00a4011801d005e55d21edc3db2e3e46321edc1f50b6a0d2c1ed81651e8d0f6e8d38203222600bc0fa85b503a6219c352972707b65c941a58169216e468cb8991a48b6b07d401791a703fa45340f782032226008c00e802910ce0b5c265806b020233c467982f105d21aa409583132c4e4ae47a385b50246467c3ac97172dee468ab8bd71b1fb601bc035971708a215dc8d255df8202565629a95951001219e43381f5005e469caef81fd229a1aec0f7572f834a566c3b6572d8062022c1ee56cb87de5b2c1e855df83ea469c0fe914d03de4bac2db486783ea00bc8d382032226219c34d869f03a5219e0fa802f234e07f48a681ef0d76080c8898cf119e6044cb968f4703ea00bc8d381fd229a07bc35d81eb0406444c4338cf119e60bc418984c3209e577cb9291a2abbf5c6c7ed806f00d65cbc0438421084646748d084d12bbe1d8c40385390af25cc60d390b6ae5f5c6c7ed81f500625bb420080c7032a3a62433c34903ea007401791a70406444c433972dae1a5c9ab95c195209d5ca60c08270ae4f073cb2281d2ae4b1b448d4571b83ea5c7c8c6815f2e360d2ab91c023003a109c9c857218fa20fbc27a8140ae3f08248d3571d8d921b3caf1571ba34e5c6c08b8cf119e6080c1049113231a1aec189571b83ea00bc8d381fd2e295c660668e98ae2f07d43b287d1020200bc27c813907e216a40ed971583de4532b89c15300625c3c08081210eb61db403381a50af24684b89971509415c4e2349712ae2b03c4b89ce992e23062c827570f899613441ee919cae1b0edc21083dcae1710a42a3570981c611140575707812a02bab82c6c10ada5b22b7cc40f07d55bdeb7b816b209e5be47ed81952e023a62b81c16b2e0303b40d356ff88ce3a62b7ec17d1bdd5bee107834aadf35bdc0b58140adef42dc8d284e50abe15cc82791a519e233cc0c4818d1fb6466c38d81612bc95bd62128400ade71db40d256f18eba049aadbc0512b6d5bbe34f82e50a155bb600e8023011d5bae0d782ee8043006c010808e86270c4c1828688ab374e6cacd55d9abb2049ab74c083010a0c0c1a556e7abc65a2ab72c42b01f61282b71c3b907bd5b8635e86bb08090c5618281d2860f04cc18383150d115b7e1db935508025b7632085b8adb7053cacc409f813e028430456d9885605842868546adaf00ec0d2876d0ede1d6c39e8007024158c610596308e7f00ec39f56d58076054c20d873eada70ecc2d583ecada3098416940b18126111405856cf896e1492235c46108d61822b66c42b09515b2e3e387d2ad93) (ReplayFast.packedGroup 6 0x1b1c18357c5ac0e5512be1c4d52f831fd44234357a6fe0d5abdfc4bf0d115ef62a885e906ad5ede31797b6af77192421c8608af73192423c57b789121942bdac81f0ca15ece359885caebf0b9cbaf57b18c7e1afc2dc57af842e20f2bd6c6e5101a204c42e93730bce0d6abd5c42907b9513e1f4944f10e15e36372817308665e32bafc2292ebd5ea62f9860704e55e9e11781e903695e96022804104d552d60ec85b8972b18443068b948d4f1a9ca5a57a388621132bd0c0f501755e3697e978caf3f187c41e579d838609caba9c3b908813fc686797531fe15e6e26890baa08341040c58e86a9570df4a555799895e10d42a8534d8c5e4d32bcbc3a72f2b08c41b3562bac564ca41b457938cf2156abc8c3a72a315e2634983cb2f125e36257978caf1f209c3ef9418af1b10cc2a8578b8eae2082bc4d6090b315e1e35d85b8af0b0ee41ee5783ae1a1692bc0c16702650ff602c83fd00695dfe10781ecaefb17ec2ad54678bfa18043039466aef7058409f577985b60acabbbc4af0aa15dd607e82da87830f042645773a5b24b742925771805a0332bb7c08d039e1682bb6c0ef05b55daeb15932906d55da641785b0a8e34c6c259947110fd0cc641f884c8513077419882892ecf1e3c3d255f98cde57e2a52c22929495d960af813eaec7034c0518368aec318543468594a6571a1c174932b0ab5533e21994cf295d5d7e0e181b4aebb0b94a2c45eb8de64da49b6428b886a17ac145455382e61c3438585e30bc2198c2a95497a92e4c2a9b7c6b503ba4dbcbad476babde4da43b5575b8b7e16baafdc2e106de57eab6bc14f2dad56b62c495acaa2f1624a8b550d8dda5432a58c60f296156560a99594860f05941834d1580ee3452aedc1512bb51e162098784ab1f161cac754038dda500aa03c059280d4a1621992848f771ac43dd495b8822256a3a6c4150e9952f634794bcaddf1bb4b7755cf8292573aa23c693288d49c62f79270aeaf0b8cbab57558c7e5d52b14c62d2c515d0e0a69742ae3f0544b8f539180aa4e42b57c1512d5d5b4e20c96d2adbf1084b6f40b181ba02c2b5cc1f72d7153b607794ecaeb3053c09055e9840257a2ba6c0f52e995d260b097488b6b11a4a14412b825616d218ac213062956ae21495aaad8b1b04b62556383ee558ab30c5ef2cc11dce2f78772ab9b0594ae648718c6a21c2acbc4232b2d562e06b958aaac30844ab0557181ba55c2ab7c0e92add2156106885490731b9441c425f842a097aba0c0eb2e8116ce02585b299d303ac67456638852598aae4c6bf2b91530e35394c2a9131084a4452e188424b8296ac04525a91eee1cb87bb25f55d5e10d839706a55d5635f85b6aea7063c75654b1a96258a2b88c2e92e2114ce0a98532aea34dcc43c86f4ab0b17542ed9584a70b08549c2574f87be00b405d574d8422096c16d574b8422073a4adc14d076613e41e8895b0a695d26288813eae8f1a942d257458846118c203474d81c611141e9874d01655d0e27c810b02715d0604e95870c92032ab9fc6c30b755ce6026814d0e7954260e7950903a106f60fe8591035206f2aebc69b0b41504607780cf2bae5042b99c23305525042b98c64908f95c8e0ac873cab4300fc3e1873d00160f32007c00f2b415c7e17c81268e8b1d140d2571d854a1822b8dc5ed0bfa09b2b8cc6bd0a495c4e07d84a8ae230b9c01a55a38356568ab87c4692dff03c425056fd8c3610cc223539182ba4e42a5bc6ed296d5b8617382e92679577e2188446ab4f4c5432b42b58846100a156c2b50bfa0ab28d3c5810c5620fa8d1c8870e19467e98e926b076e1a241758034a33b21d44138598a29b162c2c383e0a09f183caf74cf3845a029a52eced9249a114c92147ff828e569a26fc515027d0fc69ac88050a6d0f6e1ee970d077211e2011c02307b613d4b898fdb011205021edd1a709be468cb898fdb021e3d1c011808d00625c3c26f91a307b6467c1f897192e263f6c08795df1e8d137e1ed919f2e263f6c0878f47004602340188cf119e65c6c287918d08021014b7086412bc616e4935869b0d3e082c8ce91130b220be452e43f1ae263f6c08a8023011202340188cf119e6469c20f84192346467428785472dc2137a1edc3db0826469a1edd1a52e263f6c0878f472e32008c1f8914d0416444c107918d209e5abcb898fdb021e3d1c01d83db00a25c643af93592e625bfa1f8c0512e325c4c7ed810f1e8e00ec0118089010a0f6c01496fd1d32033422891a508d246848d385ab07e21f5c3e888150ffe1cbc2e881410936143429b91a2adfb5bf4b8890b6ae335c4c7ed810f1e8e33c4679815302a2468cb8e918cae2b0334065845104ee1e12b6ec4012dba10128cdc09323355c4eb9c96ffa16e5bf6011962781124eb604281a6a337035c057425784ae18223b3c03f082a4d62011c023021e413c7ed8767031242da6f7c425011d219e36486cf02251d9e0bc802387b60404011801d1e8e469cb8f88672346107c3b39719233605746f791a101f65c8c047919d08461344b13919e9bdf1d9c8cd815d10ce468c7a393ad09a246746f780510096467c74c842101da5bb26f7cf4702021d9c827919b10ce468cb8f91a7083e0f6cb8c803b26b21d7c08f82f10e724e6c017817d1bde02540568239039e444c17c884923194eb63b3919b02ba)) (q (ReplayFast.packedGroup 6 0x116e31880c12a7a123c22d58ef8872156ac76c60f2bd954a6a9495ecb1d7123c9e698e9a84e5362c73c6390e0d635e21a98d6847f08fc22658e5890e10c4a4145d1acbe1742c71c4952531638624f90feac1349b4b04951eb1bf191423c58dd884a1012c6dc6bd0db15ebe40c86912f5d53ce0bc84f2a857186c331865928565072a3bc69128454dde9bb86d4a63f03e416d4737aa921ffa2eac737263e53cc38693310cb21754a3b58d99dbe063c81558d78c7251c2c6ac62d28e1634e3579352b1a3123c307857b10de1bc2117c22f2f75633e16f869710b563363589326b19712dc29e851eb193197437858c7841a06c414881eab18b1ae4392445d8fd211729c5c1f72715630e07782d8b183050409d86bd2bc562fe214804700a603bc9c258bda3823d4c26891b2b0eb054c0829874b17703d416d57c5a72a0f2cbe25323a64616bac5cc1dd16d52b7e1d78adeb16f2dac5be8b468d530dfc09886a9299152fe11894beb15b12cc9f35761aec24ecca574795a74a5a92353c3890262530cc5686a707b21e52c5ac1030e7d62ce219883cb1634c24b1885b8b15f0dc45214553873a154abddc6eb2f75542e375950aaa3f1a4ca8f45b18d5a16c2a97c6e72a5d4e563499394972b183c5ca4b798c322de218ac1af06290876318821c89030ce4240519f80b2467ab8ac1fd2e2962b631183890262530c0e682730d4e0f6405b9710b157053c39f589d8c2e6272ba9c0a52ea562a69e68b04894310ac25058a78f160a3a2f5c61d0bd5629638f92c30e45628ead19782a903520422658a1a65a212ac4fc4af095a2f2ac01c621300562761e595deb13721d43ef95dea53f10c494f55df890e577ac4cc8190af5625e317848f0ca16256315865088b7116c3f58790b1271ba436086890a4a4b64c48c1612c85623e2478b1cb11b0f14a1d588b947e275c15d89a4b0b30e54c2c5889840e58329e1c2e32785621e10f8352a69b18449a658858abe28dac41c3b707bd59ae3d9932d2cd51a963529644b103123c32b587f892a184432b587d8c5a1942c3dc2452c1951ce2439472afcb186cbf258798afe185cc36c6e50c76087c41e57518dca086c309883ca6f70b8c37284af26f55616247849516ed291624a8a44a88b1b9cc36527da88a4c2a405d7512b09154e405927d0aa561de30382b0b0eb5314091586f891e15ea12ec21b04b9561631c930aa92f0b8c1cb95850de661bca4b5873844e0ac212ec62d0f75093e127825d0c1161c62c095a90b5d5f0e2bf83cb2f8554f615d953cac1f08acb075497ab0a525ac37c86d0bc64a6c97d586d8c9254baa85c5892a1561ae361933486b70b8c1ad585985c61b8cc2c57938ad610e4bc99810b0d304540a146f98df20d4a2f5c3730bd5619e0c0826aa96b18fc35f94b4b0cb541cc31c60f0de153a62bf94e9295d61861fc83c2b0bf0bb41b25335a5165c3499a550b897e542ac2ed7172df15da610d87ba978f12bc2568bc6a91b10c4a468454aa0f21cc436885d268e541a3fdd7690ff5584e2b49612acd759ac1ad579f88625e7a9bdd37b110221742ee9818b0b70e5417186e5095e61660b998590aa217a42f292a310c561661ca82e302e65eb2124c23f049220f2351c6a30702548ac2bc6190ea9606637187071102606443f5855873a57eac29c0f12d99614642e880d0a95613e94d8820b09b1a8c1c58702b09715845a458498c7a10c441f57e3886a5f8ac23c7210e466116322857089fb13f44405843895e607ac20c5fd04e160fe21f855a8b6318cc2d8583da8564f32767c2051d9d21661b88858b0770b84a7495eeaa534bbca9458398c1a20f2aedc1052bb560de94d952aa9db0834a76583587321daa527c0ed0199291e5278a46b06706bc3445831b01e17ecc144a4f94ce1224527582f8d821a22c16d8132586603a2f5c21b0bd560ae1848688b05312fcc13c5690ab5609602280430641608e3239618b04315acb6456198d825862bd7c731285d50663ef88270afe185cbd79418a64f4c9c936581f82e619942a6581da66249b2c0dc1dd0b61606642e9817a65a541aba8c4a527cd2166ba88858b02b48148fa84d11ed10b4610682d0a6971ba4323934ab0271b042b487228443021c1104edb9db6063c81358118ad64d9ac07c569269d603638c836ab0174dfca945809884e0f921fec3fd0b6d601e0b581a6aa5f18941bc952eb00b10a41f2529fa53e577ab5ec6112d7a49b2c01c047008a169ac00c2e52a19146e360851aafff214432b5447895e511ab5ed6bd269905960b28132affb160431a843510795feeabc8186aff30164a00963f02315fde99597f38bfe1a22a01c6bd0d3e0b94a019456878f0f1cbf9532b85ce4caabfad7110d115fce24984468bcf179c3348352a43b193c90e57f1902a173abf7c3390db15fb634d86d8a8af0b94a2b57eb8796577a199c6b706655fa635d85b6af9b0f2cbe657e78cea19ec36c57e5886220f2bf1c63d107916f602b80590b795f86303826eafbf02340f657dd8c365f6e219844aafb30b94bc856138d82584abebc6230b455f5601f8039089d5f4e082811eafa300ec01f84d8af671604bd953c5806200cc9e257cf8912577abe6c4d92a8a046cbe5c0a9030d192e1e586930afe10cc30888270fbe20f49ca864b088d5f2621f843d2e2200d40e1831aaf8f) (q (ReplayFast.packedGroup 6 0x19c466c831e930b049c028841329891706072820725a219dc34285870b1219c45218b6b16ca24e449e993519b2170436c831f289265140aa89849abf319c0ca8c2699af29bc5b8993111920db42c38cd707062d944e4991527a5347604a960c9a1705cca6a4cd98bee18042c48cd899af0bc453788c9071e29c42fb86010b12335c66cd2ab2739335e30085ef270d29c6ab489fa94df232437e92d10cee504a464d5693276336468e92d10d0a19c44648c7114de56cc18e4a6f9a16290a464cd0b25a2342434285870b121634338804d0656052c66b81ef03e60a9c95392ab03ea30cc678831b1a6a036c4648a6f14e21704a244d0ba5a216242c68d0b19ae07bc0f982a7255602246198c8928ba31c40ca8c909a4b024cb064d0ba5a2342417885870b1a0cac6388d0b027602240ad81d32d39342e17892d11a1219dc2c3858d0ce2043cb4e81d31a6a02342d58d25328e1b6266cccd91a160de452189c906de65845664d0bb29e2dc266cd93b0d6a3362329c62b0ca533662c38b6525a21a14338831d0cee1b64293996102622b3459c86e505c61a4c66c8561162e2d4c25797c299b34b443428671063a04c459c858716ca357c18d4c739a1633641958c72aad309dc2c498b90b12163413b81f3075e33626a1c08b011a0d2a091d5690a7220043ad81231a86317aaa5d93716dd4b46cbe954b25a2022c046834b06f21a142c3858d0b160e2cac083e2a5a34b44aa55979b2f2355acbbd977196165f6aa596630e524fd2cbdc42107bd55aeab5841f083a358aab5d56b1ae959662c3858b2cb165e66b485ab19c165de65185ab197533ae6758d7aa33b1854346919d295d65d6186963ab2e7106420f8d4eb2e316242c69636b2df13e41f859558806352ac8bcc13183213445fe4d5f836e2dc4c8b8b1699d733ac2d58d5eaa9716342c3954b042607441bc99310e5235eac98d93516dd552e5b7993532de34d46a98ccf326265a430085ef0da235d4aa5818132a9552e69a86850ce20c84aa58c5f09a2296acb7d93132db1bf4394596b842a5dd2cb4c5630e51599eb338c44b2cf35ec6aa859119a165961e58b16b2c759cc65d59318b0e35ec6aa993119a162e6c5c89fab27f64fc67e59618c021a141b458b9b1722a52cafc15f2dda516acaecacd07262a52c27cb79309e57eac12c5870b1a6092cadc563167165665b89957b15e2b32caacc1d04e6091c4e45953981e34842228d2898cb300c6528243194130966328c25031e321aca8c0b704e5653e5218685315e0dd4566945913916536207873eb2970f1427959499982164467a59478b12162c2878404b28b13acc9c5943aa320e3ab39d67319415a66b4c8caa94e3161c2c48a6f0b7e29c2ca0c157274564fe62684d119e964f66688d030486307ac9dc58916d54bee1a092fb2ac564e6214914cb26b161c2c4993516c964de4fd82bb139164d62df8b6ab267193c68159318b222d9212cc5870b1a0964c12c21103a15a6e65d969b19491e566578c131926037c0a78794aa471a7cc129522a64310cc21a8b048b634d7c99085b0b25f42a46f0824321894bbe2a692ef023964b64f782bb137945068de91410486389ac95c53d0da564a636084bf3235649e2439899b132649699687312a37546ca0e45bd8c7e1afc2de5923884a10ac23c526f8c3a49bac90c4252b3e143cc8fc0310801647610781eab237015402c8524aee719ecbb95767852a49ea47fc8ff1206023a6f7c0591bdd0a3e19b9767051d0a36c1485fb2c310a1e14685e3050d539e1ca94e6b23353bc065583983163aeabfac42308091be617086910df110fe34f86eb0bfe10fcbfa57f38dd65fcc2ad57f78d3e1bac25f85690d825fdcc145499895e5262933c57f3071113e2bf861524ce4f4a224c44f0bb21122c8bd46d2766547ac8ac875104e2de2babc3732ead58a61cb9628b0af15fc372821b30ad644e34f95a303d6083c18d423585d608d41b559119ffe063c75a43d987b24a2abdfc6eb2f7d628e35f863f2eaa628c2dc590f8eba006402e811e8ba315fc2e8590987525862967d2cf03e11e5e0ff82c50f2e1ddc39e800903754e2e027938a8aa31b942a8553582e654ac335854ca6d34da49e9455182e610d4c8487b7101e54d43358550aae71854ab994ae849b09349ca58e790e651b2a5ec57d10de52baa48c3cb28da5244a5e424da76651b2125c24d01c2092a252d3cd094a639ac86c3f908f1525e1b99496a83310cc31c93cd2832203a11fc5e9047d49be10c926eb2170f2c94f5909843e5f8abd6d7ad0aa117461e586170ba1616e35b985ab20f021cc82c08b034d135625684d48963220c2585903895e0f2c26c44d58a521352384c6e10c7210c441e87b711061c222e8c487253d113621984af0c2e0f2c370857f2c1249b4a23880f101a209c3ef883d0fe24e5422684470c661364101841d01c6054c2e852fb8ef21eb23fdc7fb0a014a8e37082e325464beac80c2bf092e195a98cc60d07964c64a36482d8c1a0f2c219926d092a20b29bdc6b126f5202e358880ab1ff18b438654e1895a14a4a7058fd891e57b4c7dc86f2519538637282e3026e1adca70544f8d66513ac7cd54726f163a6c74926ca6334c64be758f78b7e6252c7ac4af0c2a588abe6c4af2f990fee1fd85b6b1e7123c94658f18ad663baa9ec6b1292d) (ReplayFast.packedGroup 6 0x33643af8c3503ca34340a8803b0b0e16346af8cf51aaa33246498105023e0bc417a832303aa348466d8d5304720994c988c132736352a6aaccd90ebe07946aa8d0c9abf0794686811b063a33246aad6af192532be0f28d0d01d2039c67a97c3195d33663ca877f19b135461068d4f85324cca66cc03b0f2a353461a81e51a1a05449ac804f19b60794686858719b20c8c66482f91169336608d86850b1219c4955831e986b102c20d840f28ba353a3cacc93020a0794686879505e230d40a896f68f2b324c08281e51a1a054466c811f0ec21ebc61a81e50f2a34326a5c09501c202b266ccc9303ca343461a8151023600ec33b86830d0a19f42c385890b1a162c33882f905ea33246908045063a074c9b181d50646099467a808d1aa608e466d8c1301c2013cb5187470e7a56dca6a8d4b2cea501261ac2091aa51e560a8834483ef09bc1c741e583ee32bc0f2939b19261e546098c352afa33d261ac0e119b25a8a0fbcc930f2a304c0fb81e527365a9411c8cd932d633d23cacc930f2a30d467a8d51270e04140f2875b023e0bc417d963b199135460b481f701ee01040f2877502a6051c6a78c7508564b149c88cdb042633240bd8d2104825ae261ac1f7008204140f2875b042a30d408f8153028e353c63a842b272130d62c685872ac2332417d93868f2b32bc6498795031630d23cac1f72cca35420fbc03b32e2336c027877f03ee33d40fc8d55195e053c6af827704fe30d4b568d5532e2336c0fb8cf503f2013c9df803b182633643ca4d5f9a9a65449df94489aab07dc67a81e50efe4e6c9688d5519b3161c2c68239048655fc66441f783ca1dd4cb88cdb0efe4e6c0fb8c351abe304c04992a7195e02b411c982519b23322953c1f7186a062c6494d5f83ee30d46af8c9302f6062c6574d5f8b1a161cab08cc903ca1d6c69082fb02fa324c6578d3d820a4a9a0fbc1e50efe1d6c0298d5f199234f4657814f03ee010404e931d0202061469082fb023d07de01d997119b61dfc6af8cc903ee4efc0278d3d255e08e43ca52af81de085416d4d5f842a07949cd85870b1a0744ab0823918263556b518c929a7b07943ba997119b633240be8c1319b305fc69082472d711dfe6a680e301ce304c0be8cae83cb65c43bf8c130082336c0f28c75028e652401d804f19b21ce408d86830d0a64d467a80db186a014c04e969699b316242c5840b277e354c2098d4b0806118c6a8477f99b6079463a81473292013c01d86770d0a19f42c4867119b21dfc045816d02d2353c65780df0e724efc208966f1abd336606a8739277e03c407d99448eff0794c9d8c748ea3085414d834b26d65d741d441e58ea2057c0f28d3d19b2355467a95690efe304cca78c350536032c014813a8eff1d4466c8d5519ea59dc205821502be0d2c66d804f0efe00ec2c3858d2ac233240d481f703c2354c2d58d4b084a108c6a78d4d02a64abc39c594f8ea233646aa8cf52cee102c0af8cdb009e00ec06b81410a7e353c0a9994eacef55a410a995eaad316242c5808701de03f407a8c351a9a304cac5845108a665526aac15f19b6013c01d85f70c0216242c582b903f2355415899732ad2021c06380ed01e2100c6578d4d1a96053cb3b556982be65cc66d81f9009e00eccbe8caf029e55a439c597d82be069a6aacd5501aa038406d8c132aca30d26aaccdb03ca34f40af803b0bee354ca6a993102a6353c3688141075e14349a74cd982be336c027803b04ee336467a81f904fe30d409d80290196035407680f1195e053c9df873899b309dc0f28d3d19b265f438c8d54b2fb085466d803b0cee17dc38f95690da20b646a98d4f01aa054cc984cd984ee0eba0f2ccdb03ca09dc66c827d186a33d4077821505b165463278d5283cb355466d81e519ea07e40af804f0076354ca6a99510e7265ce06a80e5034e32baca8c1530da2353a0f2c39102be336c027803b0cee17dc300821503ca05dc39087252ad2354c1a586d103fa353c0a9873901aa4abc16d82d91a9a08e415b966526f21e520f2c1e51aa9653eca4873883cb08541c8815f19b6013c3bf803b0b1255a46a9834b0da207f46a781530e7203549578d4d32d6653ca558d4b0b5607941cb8ac6b29f108cb76813aa55f1a142c3858d0ce2039c0718caf18265584957594983fa354aca2cc35031e32bac9dc1a7326f32bc0c48c92b26b64d461a80ef192606249568caeb26b063cabe8caeb263013c0fe8738b22b05ac9bc57c3a6f20ce433b86712d3b05ac36c55699aa65356205997308265176ca38d4aa81f05740d3431d8d0a19c412c831d2b054f4e081940ea73b4efc9ac538782f63482968c17d18254a9e0a7811e9abf501c6a541df83f60cac0ef4d49856e17041594cd98b12163413b828503e6336a66bcb4b037226f2537c0d901ca30b2464c6010bde6542463cd5f0312062c611417782ee0e4454a86010d0a0e541b58acc8ca7090cb06417782ee2a5230ac8c7195905de0bb8a6f1192161c5b28b710c2a0ae41b693d310ea20945b7858916d664d43294a718cee19c436a45c18b12163410681ee82ef05dc6a485c1075905de0bb85c199ae23241bf8a4282ef4b4466b8a71119255a433b85870ce2290c66c92a716ca4e1c36c85c102ed4e1e96886770b0e19c45b29949328a1b620bbd94502ee59ca953d2d10d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x30ba5dac4232ca52b9e0c08c20856b119c15a4a0b813a262c505935c856b16242c582b4941702742348a0a94df0a6c0654a0b9316035464d818d01960a6c6a243eb87660faa1e6c0110799262e07280e714de2b9c67c966519fd079607281a480030794b3180009307037cb6d88e9aa925c1a3b7c40f26b113c6209935887bf049c00ac75b2de50006b588001002a35d40fe997119c5005600096b109e20052091c5870b1a334cab08cbe802b000409181fd07be5ac40f29659002a23a467085790edd23a6cb896b08edf01ac03381f50b0e1634cb88c4b180e32fcb1d81d105e208e4b97412387be0004035806703ea5ac40f29659002a161c2c6967118be048cb1d81d105e208e43b7972f18391dbeb58800109e3048c2c3858d2ac265c466943df80025ac4b418123b2e232fa000c1e50b0e162cb47800114163564091801503ca59646b180e71aea5adc62d803b2b6e1dba091c01503ca59640008d6301ce5ac4ab585870b165a3cb5b967d07c60f7c26584211892304c3de4001ad620794b2c80150d0a161c2c6858b0ce200042bc812301ca5a5467c968f2ac206141ef83211a85048e00a80010af25ac40f296592ad6282c62481570b0e162c091803b00e2201c1f184cb176a14d2091c01500020794b2c85870b165a3cb3e4001ad620794b2c956b141600542c3858b07c631540008c4902ae132c19c8bbd25c500060f296592ad6282c62a85870b160f8c27884cb2d6200540ab8589030a158ccb096d718a6315c000898b11d2260c1b899710245315e624994098ab0794b2c80150b12039c072855319f23544cbc8b568edf1dbc0d28014977b00ec01e8039177a2ff2624d97113512ed600a815703ca59646ab8051192e304c5da8c589417282c0f24c35820204fa609c1050e7d2fd610381ff040a333cb418d16977b3014b418c0a976b13d427c963518f12ebe028841127452b9e07280df181129560ab814918f926a6028804f19b921569d78b5a8aa7039c64541bb95ce154c5de401590aa079400a8c272cb206ec2c3858b2d1d06ee65d8cb3083a31140dd8c0301c629544d4815102a6329cc5f8cb4935326a46508d511946013c65d8203007a161c2c587390eb6321c5d7959894ab32cc0dd8c0301c632ec20e89a91942080c01e86010bde5a6c632826f113a300c6228c872d461d1c52a873c837731140dd8a5582a6598c65a41bb80a6162c2c68047013a00d40808c45196632ec4d48ca1040629540748ca51aa2328c0d48bb5023e1d7c3bc81bb047255e25dacc4519420becaf3825f1955295652a80530b161634023809d006a04046228cbb196610744d48ca10406161c1f184cb0e7d29562c3858b00a265ec65849a994aa32ecb2c8cb3083a161c2c6858b042658ecb4181d105e20c34622803b2cc632d40a989a92ac20f8c1ef8ca509961084b6180e9040e32c40289874935300ec11c841d0c0217bc601827101c6566cc988d4f1945041e3a48804802b079400a810710ab07942c3858b320e0f7a083c58908a24b846588453020d00560f2801510aa282c658485583ca59640f2817902fa02f45058c570bfe17dc23e885501ba012c02385870b16305404983df00f202342148d5902a605fc9fe8c9532c204041f184cb0ac656644d4875f047229463a480ac9417161c2c5997a90ab161c2c5997b1aad00560f28015020e05e4b2c8d69082617fc1f385f7017a11f4300858910aa350450585c132f2338415b82851411282e6a08d69017a17dc30085870b1233e41598283140e28242df8a0a90ab31642ff85f7017a11f434285890b1a19c45da885532f255f4688831d19960c7c17c8a50976b35a402580bd19f25a841038a552cc6358c0a98bb514521cfc63c810128b52ed62c3858b175f132c1f14a55acc65ac2514c147316926ce07d8195281e2ffa3ecc4112e45041eb2c8cb2802b079400a85870b160f8a00ac9b303ca12142ff83e70bee02f423e85870b1216342c583df011a00540838bae802b161c2c581e5090a17fc1f385f7017a11f44d983df011a13c462285630996598c65d8cb517ea037402585890b1a00545da810783de65da00ac1530076103c34694af233a21cc10196d500e2005408481070fb20fb4bd996f8936726cc0f249d1895a13624d9c5ff07ce17dc05e848508fa037402580470c021a142c385ef0b1a162c0be966302fe05e4053836907c60f7c2b180790116023401a810113524de413849a989961a142c385890b1a0744ac089a913663334b6a81ef197d26ce5148d2d1a6a080cb6a49a997fa314c6248247135227441b889b294530bec4d4ca2914aa0dcc4d44bf984061cfa55ac2412ac52ace6bd99331ad91e5634695728f031094ca341e583ca3154ad98c7503ca31540bc99368eff014ca80442d881210b2227c14b0656077c1a187810f59110e087968a850316242c597f483cb0a040f28d0d023608141008cf5063a3322140c79503ca34340a88c3518ea040c1408c130886047c3bf8c928887079468685870b1a0bc417c82f51992348413281d4850330d463a8103009a1e546a681e51a1a054408d803b17f2161c2c680e31926047c17882f905ea332418e832303aa33d466d8d53277e08e41bc832b0c9e4bcc559879b156a110c1408279089d324e02681e51a1a054401d939d0ebd30d63ca8d4d195e) (ReplayFast.packedGroup 6 0x30a42a783a72a3219eca938043008e1a1c33a84f30a4e243c4779899092a04322a7c90f0a9e05cc470454f8f72153c99888772a7e23ba2a7c54f17fa10cc4734c298ac624ca613c07d00f6069a5fed3650bd254d24cdc1951f71264e222919a8f63426c17d90c68b471a1c27944d3a06a39ec7d7411d8832573a00ec93b1802168c00e811d27a2238208ec6b9023a549c470411d8c8e2ff438c88e100f601fc11892732ef1007603e807b0b46069c4c98917133600742b4856b0f620db408e401d869a01f404084d300fa007409d807b008a011c60b86cb2d9a1694023892b11de247c24a83cb2455266e3938932823b047443b8733120e23dcc79892a93270d3403e86470b460204c0784d38a8e134a2d1c6b90c8e01f403d85a327a21c841c881a70f620db448788cb11c212bc17181730a9b53ec2a645a3922e24ac39385a311ee243c499860f23d254a43fb817311c25b1446594dd120d168e02280470b46243c499868f2845168e4bc899b0d1e63d4c1e89930c16168a404c5291011308e30798fc89a701f400e813f11c2232c48384d3122d308624a91328c3b187436f84332fba08f48d34c1d87024f2260cc1551eb5305e360957689a704dc02180470a5231ec77c900d09a65382605c6a1123d3006040807d00fe01ec47f4bfd80f6006c5eac56b01990df61be93c8933f0b8434b861b290926561e592788d431a84c014949871a089c31296aa913b012c72c95cb1802302c6dc95cb20522ff44a48c19132a2f546058db9133e572c44e8949088a403c1db83dd0b36138c7e589892046091c2bc8ffb02fe3ee24cacbd5181636e40278fd72b964b547e5902917fa26544a485911832620c8074bd5981636e4ae5902917aa108c60c901d17fa25225eac99f0c46012c72c95cb3106403c60b901d01e22f5260bd029181636e45fe84451291302e605899f00963964ae58ce908ce407460e82690c463f2c8148bfd182e265260ec04b2af2396260cc42308424074222900e982f16448078c158842620a605d5cb009e3f5c814804b1cb20a647f3892d0c9e300680e8bfb81e22fea4cfc04b1cb2013c7eb95cb190231fc600808701e2407460582a3054e0aa406390030c124fdc81495c917fa2a441d1899e9817012c72c8c0101e240740758db901de3f9c042804f1fae07acad181b11f9609bc814824317fa2272600c04b1cb2013c7eb95cb190231fc6008c0b2d7606c460a81ea97fb2ff43278fe6982b572c0278fd7205232040258e591802302c233901d041a3f9c327892c9817033c016802b0146029496b97df080530060258e59009e3f5cae58c8118fe0a8cb9996bb01992ff60278fd70096396414c820d31852fee2118bd588ce128a5dec039009659ea5dad5e915cf564cb574a238c9e1074a244a0ba5d654c40f549d393f626ce1ce89e0932303743b3498b8ada58423bfc2f91ecd164e35a98708aa7185c2c94481a456114c911406983c601a4240817d18cd1206034818100d2078c0328001078a1a0c34285870b1a04640558481188a309c08180db194a55842e08ca132c6328c0c28cab05f6047cac9964e890305f403440ab808216342c5877e80d3078c0328001078a1a0c30085ef0ce201a407084810aa60ad4140898b19ee32946358cfd09f253cc0bc817f189a64fc13881032b7e02ac4e9498b8aa6120415a828103c6035400083c50b0e16244c585c1255a319c65a8cbb32ee32c427c8bd52ce60964b41818693171204b5842b58cee1a0c15a85208aa7120403480e101ae038c0f180d500020f1434186850ce232cc63c8c3b19f2358c6a88ce1255a344419581a702c613cc62c831d063e134466582f914451206240806901c6078c2538cb289030354c038480894f05ac4c54481885601a406b81e301aa309c2408469094d12060f18cb6856b108cb37406980d2305460d8bff180203540cb819518222fec15a8473182e0344074829b181101a624081e31806154c5fd8069182e03a46048d51180e26445fe8bff00020f1434186850ce205a40b5831d1816645c2798c05063e0be4b4f499183c6300c4c5c0d5034d01a660d81e31806154c5fd848100d211a45ff8bfd020600041e296e5322e306427c95948aa7037460b81e3180626cc600448183c605e460141e381be078c60081e301be262c06c8bfb2d2a12040c68c1089030a6c2da8c1a83c7262c07380d503c6154c04e8c9714de06346a041e39316170406c8a0b03c62ed461b8001131630fc2c685872ac230a42c8806900ce30ac2d596b10b9e20dc3ba996b047206f20f1c42b03c6593212fc06900ce5fc20f1c00101b2282c5da8c370766262c61f858d0b0e55846148591008201a406a85f70bfe114424181e300aa097c21596d902c2132c04783d1041a1f1461587d12da5097e505858d1316161cab080d918522ed42288c37000230fc2c886010d0a1624240997104be30ac61983692da616ac3e98ac70eea593c1b781bc890303645058c3d0002262c61f858d0b0e55846148591078a1a0c3428671185e120457341e388a2036461b8001187e164433b86830b0e308c0f1842b187a148427c81a31799078e06c8c230002262c61f85910b0e16240f18c3d2cde13e45ea85ab0b8230aa0f1c0d9184600042c8898b00ce03542c385890b8230acb6985ab0fae26443c1938503c6)) (q (ReplayFast.packedGroup 6 0x21624bcc6e32fc5192e371864a92df015c68a478583fa1e12057c6112f9d007e081811e80231114ad08747015e0014008801e8edf039c3b744db888a136a4b5d109243e064c76f495f8e621ecc17095ef0bb60d4a4a4c6bd27c9251e2f685f308f924ee0c9819b1f69245e0d389169267016402a853d09171af429040bf8862122c05f8458925713e452e492780b2015425f9718923f405c229901c922f016402990fb1d02114c879490fa83e509c430490783522ed247fc47708e2182218fc69f063d23de28694d291df1b3436395e291c303b495648d982be04ec0a085172bc5234e4698e210822386a469c40f08363872465c2451a9522ce209827a91530ecc20683d0913f00e4071873a912f105401f80e702aa1ce2446c03901ae1cba444c0df01ce389a3f3c0510a6214a4c2e4745896e1af49db46f18b5a1f9c22a44db81be5c1a26bc415083a4892251c03b0072365a22bc62f0fd21224a4643b5886218bc22a43a18d7a1a74c95438182be0c8642482d58d3e630213dc03d2a9909e634f82e9064108763a296a4819f08cc06480a6810312542448ada80ff0e04948407d89b6197426b407b84620aba022c01b0089011e00d9376808b4e1436a40438d1e510cbbb401f807e111420a9468803b17b42fe82728037011c1d0801d003e01fc0f5807b125624ec44f88cb05c60e4c00d833926de5ec4493401b80f6007444f801b119622a40238043008a0c641b69369278501ee03d88e0808f006c34f8045008e169448f407ba796006e00d88ee806f3b8491082852315006e01b88f711a6087400d8487130d006e459807b010200dc251801b003a033c03e804300fe09e40608e3f05f20d2c755427980f6020401b84a300360074067804501823a2210ec8a90c2222cc36f86910de21224308863d086201ec04080370946225c00d801d019e007c03f887510da1fa44128657043a115c61c83e730925d5413c81ed1d2508762448611003a007c03f827b04fe61240f58cde80831a44c314037874224ec00e889f006e24ac15d82b911660b54020804512662234307826b306a0e0c4704037925622a4459869111b2234c00e807d00f6007c03f82d9122e069c0f588cb05be2224318860f07221b7c0218037008e1bc498b92bb10ea21cc0d0878f104a5ec432b892703ba53dc2e3914f1e720ed4084821c91b31ae4b8288b311521a4436f98211256241c48788cb09660b7c35b9864919f0be484c48ad81264e9a454c2d51265226eafd81b925361e7216ac8a91136007403d807f0d321c0c31282d5113e223449582bb1152226c0208045235237f4123911e91531c9c44b489b8716226a452c1730966153217fc69505fd226e44b86b90e4e1a6403f93de8eff1dfc8e582fb1eb9225e1d0893a8f77627497893cc8903120476146a1886a4bf49e643a191a60e8446988971256007403d807f05b218ec3828041008a1eec44682bb0d42307447088cb07565da46f891148d43245c350891f1256007403d807f05b2011404088b3037223bc254849522311eee4698897003a01ec03f82d90c76010402286252f4a4c94137836d11c2085c3dd88ca912f225c499477f85e61dfa44bc8d30742226c03e807b00fe020447f88970c5a1a3ca5888ca9137007444d88a910da49a44529341119d22a644d94af008a011cba389469137245c44b862d1136634c02180472c42241a44dc4950c1e00740228047110621fc41287310cae316c37b82b906da5d1cbd288a90576226a44bc01d115a18ec44b895f11de010c023962112d631542af897887430e8446548979196007444b889e91a7007444f4897912e4d02468c2df18552266347861b288649b244ac79330c5224e31683a32961169e1e5889289733c9c7bf85791f090df6441882530f9007644c88950b4e0df425c801d119624ac47089332c52225e3c98896913325242d34897a8da23ba2d3c8950972007444688cb1132225c49985a70d62525a44bc88d097201ec020804700fe1a8448f88d111de225c1e5824704820b6c6f948d1912a232c60e88e1003a2234bb4862d12552266349868f123e1a844994895808a011c45988951132247c34d85a4913322340dc8897897201ec0228047010223bc1e589170952308449548959166225c48f889511dd225e02280472fad22564958895129224ca44ac57f09721a5c00e86e1263251b412688f710e616fc4938b7d1196241c35889cc912749fc9d99278889b1a4c22644b991a230044498c0b0971224e02380452e8e236225ccc0111a224ac44984b9123d224e00e86b11266224c1d1930c9127007443f87b30e625d5c93f88b30b4f4f2c47044b9803a18b434e80470086588402285a70c4622544498c55112e12e44698899110a125439993ba91bb013451448d191a22374600494da65a507246ec94d295e158c46e494d91a621fca57856312f6011c021962112de4cb4a0f894c98b71a34a1748d198022344436926911a7207400e48d1808e010cb10886d268e2344467941f0abe234a62bc6b125453156219947098970134a1f4c3f83164a4a61ece0d0b22384a61dc66326a530ce24a9614985f125492b4c2b8afe4e7a3fec4b30ffa536a2a7c2452235007600e854f127530a694b941e984f12cc307960291cf183c37b454f80860104613854f06da061a2a7c9170abe) (q (ReplayFast.packedGroup 6 0x59a42399770a8931004a4484bb09e5510e27c81032b2950fe0b58546a87b1b7cc1d499b8316266aa18ce63205e063c7ca54278a524a64c6954058a52638cc6953a780564e9aa01c1b303dd5006a03937508094ff60a881551dc94fde72a8e311ca601442068c12a797418c78682f920914f262b79214a0e315e48444dc7a0e241cc2228dc6939f12544e753c3883614e29ddc0ef011d4ede9db8da301c23d329dbc0e301d2366a9d9d3b31b46039c6cb53b381c6037c79153a780520bba5c5c5bf17154e7e3209044a73b0b7c3589818a72f05ccc05952aa7230b7c2c949d1895a5f044e8537b8d264dea9c2d29931fd44560d781d491370b841b7889a9c1362741e5911486b7086c1ad4de999ea4e122a7ce090a9e09041238df88a9f153c6f4538bab8e495250dca1b091228128f9c2e30436218a515c6930b29289651583971449273e24489ce9ecb47cc7b284d124014e1e123859113812b5e35e98ca95a7020456b8af881030204569848f159d425682e90890c9e42529c2d1270486381a84fc6bd0da5378e01f803d0072378a822c6bb31613f1684f8fc5031241129bbc4e330094dd6018803305dd4dbe7d0818f1cd94dae04680890a8d4da62c884190ba54d7615293f90c114cfe2ec865d0a954a0e24a9282a67b1a441b8953c8bab0e740b985d4a6670b9c0e8532ba042555487f531785c6539c0b99316a653034c068802b010a07aa98ec48931d14c5eb3587a0a61708149d1443f887a10fa437c57d10de1bda97ec3c500014bce041834aa5e316fc5bc4f618c6e606a55bcab7153212545584f559eca0be48944f3b9ec23d541938f3aa5c74b8c0f543d587aa150c27952e3841e1b52968c7e1088d4b161e594312a3d4aee35e98c10a821b6295bc08b2995375e27c8ddd08c6375a957c18502fe3784877844521fd4a9e346942ca5471a44a1652978c221254c4a52938c365804a0f4895912a634a938c4dd0cf219cc2b19270a5230dfc66f4c2b85c230aa938c7290da549be12082f31349333e12196a480170854109826a800f002c0048007000a333cace522582065b02910c0d72d4546760269743082250f28a7c0e32e0d257e1b8895ea23327b42b689e8a18f1c9ca1250998bc21774c2840178012005c03887c107a1288eb8484452b8924e658982bb13cd24a62c3869b0d112496c0e870a923b5484a2349158c46575a482c03b029e039439748f5840e288a476c16709d65c2a430c6b10e164cc437084af0a9617842f2930b319e21fa3f7c5090add011e215804686ab19ac1aa470b910a1c2c44286b131fe2a423eec3870ac90d5e1ab97988b2f027c05d455d8dc662ca17ec6c5233901f6492892910c224343f789310d321b9c03e8905122a165c38086fd11da15743ee879f05fa23f4c2690c70d2e22c217ec36d0d7a00fc000803d007612dc36e868906720c0c16e82fd1161165e47a92a5123a165c47648f58e4e24e49af88830fbe157447648618fde158449847ef80fa24143f788ed0c3623d43ef887510c123d684c928111e9218630d855f2bda23f23f7c90d11da405c3ed87df268e21d4a8d45978b2e581c2ae407d922a453c498807d12721ae4393892911da15743ed93470fc6507c430890d302223d22aec039007e446203ec07d11fa18cc2ae890d18aa23b203ec5290fde00fc01d807ca29f488448688ed229e157c47e522191da405c978941ea3d3084c1a547efab1a1fba863c039007e10cc3089481218d44d601c803d007e44d4ba68e188b2f18342cb51a7826e4cfc387519fb0ee5cc28cec1132f01462e19c86daa29f1a3c8a787f131cd453e01f803b13a1165e01e803f0b7e165a88cc49508914456b039278a18f12bcbe85099807200fcbd15017807200fc30d9544a01b2ae41b88a2e9faf084c1c04fcbad720bec3bc8faf8ebe007a00dc01b2fed10fe00d843e9bdf006c6f74f5b80365daa353c01b0d4d0ff600d83fc9e73006cb1546a380361a8a793c01b2ff13b8600d98009cf7006ca014e1b80365f22709c01b2655383600d93909be3006cb704d7580365c426b1c01b233d357e00d95f09aaf006ca544d5580364ca26a9c01b2a2d354600d950c9a9f006ca004d4d803649c26a2c01b2809350600d93fc9a43006c9cb48538036214a68ac01b256d343600d933c85af006c16b4cff80364c7243ec01b10f933f600d92c4806b006c01a408f8036023a67ac2450482379264ac2431929338e374982e99c3534436d4cdf8036529a19ad7ef0669337634186790cfe19ccb1e4cdb8c8e18fc0f64cd9803610ac9ba4ccf8076643a3b7c0510edd332637194988f4f0e7c3d3421d81be08723ecc0510fb1113e0fd844e99630b94a9146f986e21be2657c6df24dd328e3439772992b00f49c54c938c2e5faa645c69331e908fe2ed823e94531a3cc1e49878d1a28a2302c605130d22ce02888b2876b12241da4c878dda52fa4c8c04b132126ce1d289b299031a4cc814c7d8c6a513a63dc6172f8931e630b9788803f051c00f4c75820a5b021f5c40d07d5033e21d80ce80ff1a7c03f4a6f81de29ba60bc569182d31ae260986098731a7ca644c218d3e52da60ec69f2be50c6e34f831a926712dc499489d809a2272605c56932510a2e371828a9803104cb8a4a298dbe53a24e6c6e32a0d261e2fa946692f71b7cbf248598d22) (ReplayFast.packedGroup 6 0x53c093875f0e9241040c2872920c237fc35c86d9199e137422e9120a083432c8308ecf1b3b06247f748b38ac61eac13a820702620bc4abf849f2b121144ad083891166434c7af8e0320ce053c01d8d3d0eb21d7c3a7874909e25a948ed82bb17f6562c75848b3ab124adc24f82070d3e0bc426587290dd21ae436c853d09c61374b66808501e23674adf845d1e5a56340a781271fe241043af871908c622cca74905eab7f16342f786852a120c7a796c6e923a536766278d9d1eae117479697472b6f164412189c0ab4355fc0988186ab3b1a7c36c44f180a213c2ac9c9bf057627c2ac6d0c92a923eaa96fc14f024e4b7c0f243df829e0f7a528c153083e049ca2e875f000a2942ac4c0e501c2374aaa2c64f0572389c8ff88cb21291eae26587ab02a20bc409387610f5e551413a55818db2132c60195692aea3182abfc1310d3e06148af8687299955a66d58dd52a93106446e5545840e0d12832c0f107d91eae8328275040e193c098869f05e2158caa2817d02fe533460e867b0d0e3d047b18da31e16232c3a38c610f563bdc0a583449e8303ec7a05545840e193c34f82f11e463cac6238c450e521ae436c854309c61374b6696531e3e1a240788d9708320ba471a8c611dca052c5de96a6a577091405651e7854e568a7a0c4a907da3d028f2c41f25c9419613a820705e2132c0aa954904ea41941c5864f02621a7c8f287291de21ae436c8189031e3c2cc298e32a3cb3e0c788849f031639142348f8c9de31a7c39486b90db2151429e86e91de21c6462e91d31df53bc60a08ee3031a3bc28e9d575027d41960aa819f04ea081c32781310d3e0bc426594cd0d0e4194aa4818722be06247855065a99a1a1c0aa819f04ea081c32781310d3e0bc4265818722be3b3caa48ef69d9f53343428681183a1a7c95d814284eb09d476790d10d5241940c691d323ca0eb438c91e6aa7f0a9c1d451cb854e06547414ecf840a0bc4265954d04ea1aa40988f291e1e06347678f6ea2bf594cb2b8f41885613ca692ce5b1f46062c7dd4c618db2151429e813e855b0ae446e840b2ca642540c492bc84ff14540a1427584ea05fc0988f5d0996472c7a0817d1fe6380412280e10e6e0254832427582fe318413f8131063209d426581312b4609dc0be82a7055a1ffc3b087af029608148af42ad840a3d9c6d28e43048a349213ac14b040a04c417884cb055a09d43ff42ad855a3dba630c27f2a8a05fc6304d4b9b76352c7d14c6189961a7c09886a918c2054417881270ebe1e6401d820506323d04ad18ffd04ee0a9c72d804b01b64d64ac4817d1b75318662f8c612a7e3bf2aa2c2052ad204c477e8f6f2aee390c0cc8f0e9e83057468ccc1d027509fe13f8f410572452c68c91d32a8a479aab9c0fb256e069aaa2c6a9075209dc1d684cb02623d743ff875f0f321c4c0bf869f23965514b4e81a6aa8b035407982c5048a38027a0c4cb04fe3d043ff87610f5e052c15c914b22bf0bc41a24f41826209fc1568f6f0d523b3e09883ad1f1e1c647c54d19832e4192156c1971e1d09fe35481311a323d7477e815d02623d046308c5f057255dc721827f055a3dbc0a0813b2a8a0eb2156c391064e0ab44ee4d199d9e1aa415c95731fe6457c68c827d072255dc156839513c155de0ae9700aae70ae48a5956985e2132caa6c1512a9309d409355458d820ba49f24d198d3e345c68c91d31fe654fe0ae83ad028204ec36095e29d9f0ae48a582f109960cfc7f9815d1a32345c16a444f8e8e1d74092433f82a20cfc09340038572452c02688dd1eba3d047b7814b065609f47678003089d54f679488dd1f7554d6311859eaa6305acb8555239af2548637486e70e51546e265970c93bf0e5c1cd89deaa2f1054b924a23882a0ecc511459d8d3e0c2c34444ef8b3a13bc1f2550d84b65e8273ac04f009639d2856c051009e42b29c4d3890701452ea86914b040e07e48af514baa1a452c0fe9196aa1b07ec104820522ad45868b081f9233142ae0fe82092155541e85881fb21a154060b08deea9f74adc09d54f7853208340f554f3afa60d3c3b087bf06ed469e35791a6a06b0bb46514f9b8d861482732cf9b206a063c73254e9a9d206640c681971c9153a6269818b031239424cdd4e71336062472c4357843e0d5aa73d03913363a026e7cdcf1b2e36ac6e98dcd028e0cac0fd82f925f5538604a80931cbd4676197919ca9bb4ab40d3816b0dad535624a89b48e6f1cdc05654bf82a21cfa759cf591ec63ccc9378f4c9d133a247e58eb2a0f741ec0ca8ec0a50f4a1ca5f81690e4e1ae434c86e7034e158c0be817f01da1c0c2f685ef0be617d438f80a70da601cc04292a10a16140c28483c31aea0d2a943c5630e4e1ae494354cb9d4a114c8db52878d3205fc9529286a993105400854bf8e4e1a64a5bc6b90da952c684c9818851f07741f4828ea9532144c4b43ed884e12a20b7c09b081a0ecc01f804b0e7a1cbc3a987d10e56030c1f6816f02e2077453e54a789666162a4cc6110fbe525ec46844690732b2c41c8a92a91b089c3d2c5870c46182229dcb7d151d117634f982a866f12dc29d84f2851f030431e8337051e1e942f4845c853f4d6c2bb829f05361c82a42c20900760544adb548182a6055c0ac8f18a8d317fc2fb847ca8cf094413096baa8bb00ecb49544f81da)))) (q (q (ReplayFast.packedGroup 6 0x14e200ac01304ea0ae4098869f05e2132c00a92bd212a113c19b8312889f039432782071f06494401d814f1a7a107c3ad8c13326216cca06818d2d5a0a9c90b4337a57a3e3c6bd92df271635f446c4313831240b200ac55f002609d415c81310d3e0bc426580150c9e081c2b181850e521ba422787ab066e12dc36094f10a3e14841e2856d0e32305400092e12b0e338c18997b105ce16841078c4303d51eae7da90f91e46435c81b814711ba0b0ca7990df0e3243ea19bc20705e2132c072846b029e0cdc093875f0f56420c0c4901a8f57053c01d90670e32053c01d841f20ce23742b88f9f202611cca74446b9e16062477b444f8ac61ca4374869f02be1eac2274015802609d4098869f0996158c0c287290dd200540af846b0f5712dc36094f1078a0004b21401582de0bc43d5801521b643e481d8fbb1e4254f40ff92c90582429ca7995a32396438a00ac2a102de053c00a88ad0af240940c4908c915b421c0c4901e8f573ca42dbcf0f03123bf2235c563089f057c09f82e902560f14000867e866f00ec10380e5029e261216bc0571df505be07280e921f9004e0b7817f00250a86093801f02a64092009c337026209d40b782a10da20b5c795830d05720bc426598532216081c74290a91bc264bc06d8093015a1d1c3ae87770026049219bc18502dd0b5e072827502de0a84368830d071204c417884cb030a614c16b803b029e049c3af84e32816081c2d9935908323b1c0c5907c85af11ac27197471ef23cdcadb8da68543127c13a816f061a04c417884cb030a0cdc06a80f1089e0a8416b8f212b12049c8ce875e85af128c7728f131e4a365c7948e35009a080c121841f029a22b2150c44f093e0cdc07880d500e60214043813102de061413a8303061a0dfc1c4838b06da0bc426582a10076053c093875f0eb60b5ca05820723b616cc2318739083e496a16bc4cb05e2053c093875f00761a7c39486c71bb61ba432284f32e8e58845ca87ab040e16dc39283a9019e0b5cbd3940709e2266c82f8e688b6f081c32284850572118c38c85b7289a5024ac986f710ee1ccc2bd841f1c751eae39487ab0e324fda150c44f093e0cdc07880d5010a021c098816f030a09d4181830d06fe0e241c5836d090a1a7c2658f1d0c9a375c39486c71bb61ba432284f31bc65d1cb1086830976189c4a48c9508c6117cb6e87250c120a841d44949883e10647b9444f866e03c406a8083026205bc0c2827506060c341c582f10996252401d8c471c82113c10385b3207a441420f9874889f40ec8538ddf1d060414121844f2441311e4a4803b066e03c406a8083026205bc0c2827506060c341c582f10996053c093875f0e923904a0582070b664d6420f8e2d228e333c8474949866e020c13a816f060604c47218f2b188e31144a488ef027d390e19b80f101aa020c098816f030a09d4181830d071611ac6eb8e41ac72376eb2c867e9baf081c7888da71f123cdc2d98039199e22ce0ab841f274919fe39486c70dd24f6a235cf0f0316390a19bc13102de061424f8275061a0e2434f82f1099655fc2548423084e0cdc720846b1e425624093875f21e2038416189bb1b56375c6ed446b9c82127c09884a9084e1a7c27992710c8a05bc1c4838b04ea0c34ba386270d0619e433f81851bc655fc1bf84cb08d60bc40a781270ebe0394211840b1166081c27888dd26b2012c72a48b388465d54205808d28de4fdc32282b90e325134a6888b29c8309d40b7830d0952109cba38131030a0e247208f131b2e3ca4adb8f1e9c8312a42118131084e1a7c2799271093e19140b78389071609d418697470c4e2e5434186790cfe06146f1840b011a55fc1bf836d090a132c64a846b88d211ac39282a50751325677c975505e23c741038ef51c82039415c8719289a5344a0495930dee21dc399857b192a0134b9c93590e8e201429a84f91e1236846678f30992b36547738c951dd156266ef80e1001d55fe098869f02be12a4213812b066e04fa8ced0f108c6539a09cc1030271003e8538fbb1bbe07fc121800f11b943c6790803b040e13c4878919d1f654fde4cd909082df05bc07d92ad04e905be098816f030d4d9e33c936724e1476e10385b309e24d6420f9244a33b107c46e50ad81261cda833c41f113a4d6282fc04b031e4d6420f9022a083063c8144efb9aea00d40d592b29c8339040c78efa9f6f024c0c78db89e43054c0a38fb69df305240ab8ef89e3b3bf40c78e4282df09d4098869f2ca6457c33c816f28dd3bd62d980e51dea053c46e8c131f493bd677f818f1c8905be24f869f0262457c93886452ca6108cbaa8687256601e494884bd0d0619fcb2b83370856102c07b8451256e157c2b182f1099604fc9558d132af25acc24187191166081cabc816f1c7642b477a80db29d2397a77ac03b11ba3e44c3a8fb69c7703940a7968d11ba4fdc723416f82de3c9478f8f011dca3c5471a8f211e3a00fc0a680db2339344ebaf80b705ad05be07285970c4e163c0b7818f1c760634719416f9dc63be47798ee91c623bd40ab803f002e05ba459c7ab25923a0c06d953c8f5753a473281931cdd09d6098869f05e2132c13a864f0f5622cc0be817f299a1a1c7a08f5920c237fc8e38105089e232a459c5630f5609d432781310d3e0bc426588b323c234446898f592196) (ReplayFast.packedGroup 6 0x25ac94585f108ba142c35c85729ccb16cc01d8e65029e502c09381fd0ebe4d6420e8419245d39969668de121a643bc87f815103f6004272acde1255e453c87f444f85d23952061d5bf05b6035403980872eda62ec93082d30d3e0bc426587290a7a1b143748f2d0c8e1a2422e82e905ce5d1c31380c305220a5ca0186090e4a11b4baa40c385a61ca437486c5007609dc227806b212e049c3ac875f0e9e030c38c8ddba9d239940c981911c8d030e035899b1fe2030c1048e6e915b0b4c2718563026201dc04282111bb65d1c340868505d2189c4568e55052a02946f880cc9c8b3cac722818b1e21395696e8eb0915b158c27182112e8e189c0988ddb05ce0ba4342867b0d020214106821503ea01dc04682d30abe0bc426587291caa14f4323844f05360a54b4098c4889f0b4c39486470c4e22b4b6e83bd0c120a4c22748ad85a622b42b88d0d2e613df6aa6919723263df47ec4f8ba07e416c7ca93ab20ad3e26961971d07510d0619583409efb038c7204f739ee6495c20992409ee71074207924a9edf3a747518e411c993cc606b80e31d393c3e20e8f0b84122372784c7ff024e054c7f24f018412004277ec211042a0c6277dc7ff024e05447ec4ef58912466a774cd9b16eb36146fd8df51b5e037472044918936125c2488b749dc73b8c06f80e71be93b8e6e880e3217936366c68ee91dc538fe71f8e7e9dd3038c06e8d829dc7376406b8e7e9b1b037c07380d91b193ac673c8eab031e06247384eab9f4a062c72e4e79a07a3a140ca8fbc9cd3266c1bb4e558d3e3182721d0bd21863ea4720c41d11b938fe49d90de97f3040c20e8bf89c773b5c0c79020891b00ec73c8e7f1c923a0c0a8804d003e082420e94c48187012c8208fb7031e0824061901d091a4d62719c15502923bb2716c05301d6023a710c99b2861378eab8956f1d39376e1088215063d375ea7494308e6f3d4c7f58dfd0e6e024c7524d7d8d1a498a6b7d0b903163a6a6a5cea5218a062c82e4d3d8ade49247c6902b24b649542079442999f24e44da4c959e463bdc0c78e3e988f031c07f48a38752311a448c8a305762242623c721308a6292617cf591bfe3aac8568fee94a33d7c7fa8e03215a3ac250dd6f10e8d0a861028151054127f6872907903163af24e7d08921fe06248104949936a26f494989ba9197053c79048ad9fe2539c4cd8155068a57641bb47abab26502430786f710ea1f7c45689b50f5626f2456c2bb127227bc3d5c4952df9113ea748e6506ee553481881911f2d0dde7198f01031e3b8a160c7bf055b12542448b1e85435444162427593fa286c4ff401581b639fa009c013139e26d2009c2bb127212244f4400f857204c417884cb04ea004c0079095129200543278f831c4e041407081250ebe1d24aa296a3061a450200ac2f11c5e3e3c0708105024a1d7c3a496a31196090c8a4830d2411003e007801304ea04c417884cb002a193c4a4817f18861b4415082ad0ffe1d7c3a482c123f2388446590828583081c20f88dd01aa4ab2156c04d040e0ae49db8f0b1ec6368c7be88cb0072107c0a693a48543081c77b8db70f5603844564015801e09d409882f10996294407489490ac605fc368872918860054150875f0ec61d244038c2f06ee01340a3810311ba0ab40ff82c125821efc24a844f27865a8c84647bf962a5d84587474b8d3e53c497e868886ef352c7fe82451b7500566d28f671e1e232c122874b0f7e0ddc1a780149887158c39486e90d721b440b48313027530be20d84931c56453c8464b959a9636ec1218fcc94a3004c13a813105e2132c8438f81020a04943af87491292389407088cb2d4647f4121830d227d25260be800e915b406c5288db68f5736dc1228ff8858303a433f88dd058253544df467f89261264586444f828e4f0c71542ad81d20b04b6a8e2b048a480a00acf8b0e323dba007c01304ea0ae409882f1001e005495e80e5212a0ab40c3830d09c61eac32782071f06389c9179141029e113a156c013002a4af4265813104ea19fc3278f831ade35b410380e50d3e0ab481088d924a919fe95e82b9212a35ec34f81891afa40b446c925e889f001c20c945c866f063c7cf416fa8064aac95941078dd204fc38995e2802b003c3688274801f004c13a82b902620bc42658015066e003c95e8107061a42543d5864f040e3e0c713902124a2107cae74107a57a041c32782071f06494420f844e820f4af47178f8f05424b7c3af93ff0e920914617952c801f0cdc2b18015002609d409882f10996061c1868303020e43e4456816f001e3ca2083c2f109960394083864f040e25240a781270ebe1d245ca88dd083e55ac20c867f24512e566db8fc9199e3e7a4a4c20701ca3c2c6d18f7d1dee3ccc01c841f2e721d1c6674107820e0a840a7875f0ec61d244038949130a38ac8468ccf228926162bc93c29293421c7128ccf227d22b632782071f6a376479180e111b9113e0a781270ebe00ec07288dd26b23fe46db8245000d0cde2b18015002609d415c813105e20cdc95e80e5030e425418687ab0c9e081c7c18e2724a245040a7844e8f5738bc7c78d3d0ebe1d246679148889f107c003945c866f057c09887290dd2061c18186b9062604fc9f292fd2c410c4e34f812b25fa578a083cf811e1e3e1c6d28f35199e055c2bc841b020e)) (q (ReplayFast.packedGroup 6 0x34146818688824b003434f8131001e13747a08125085612a407895c31a95049621584a901e20214ae1869f026213747a092b722be138c2b187290a7a061c1c495bf1e5a02ce0e58dd6809337446e18021831236ba006c02100921b44006817d09c6003c09882f109963d4c6fe9095020a04943af87490f960f348de4049801a05f40bf84e3001e04c40108049016503167758f03032a38da059d1a9237a46648d98f531bfa417463a80e3088a23a2024c021001a05fca6682e70cf630740be84e30ac6003c098869f05e2132c29e8c610092129c22780c504720f4c2278efb300e1d7c3a480b32d465b1c82940b381da02cc95440c5894e113c18c81d10b1e0312227cf4d237646bc8c98dc11fc5031625380c507a73d446cd8f451e963bac20e844e818b0bc42538729063205ac77d875f0f960f4cc0380ed01660314ad18277132630b41048ea2818b054477d87610f5e452c1a240b39bf608245ba404982d64eb2010d915001b138c007813105e2132c00686d10092225c2658131001e008400686d100923d4c17890c5029e049c3ad803b017202cc06291c5237a1d364569158818b05b42a18cfc8167431407391bc809300841c48131030e04c401083891dfa138c00686d102da08e434f82f1099602e412d92ff1bde4acc797827904ee19eca4a94030a7a150c022813f12d6012405980c51f1e3e0c77f8f371e86039c0a495ba818b3dcc0a781270ebe1d6c755940b018a039c06c8e892301031613d9931221d02ce79590a9216643747e58fbc801b0034010838902620c640e394cd0cf63074271800f0d3e0bc426585430a8a31840c380b91c5a023c6f189910092015c8a580b31e9a55348c940b3a296165c77d814f2a9a1d7c3b3918e801b00841c481310632071ca66867b0d02307427194c30472158c34f82f10996096c0069135016648bc8f090ff24ae3e0c71381551112082420c80072d2502ce062888901663d7c6d38f8f1b2e3de2059c889029e049c3af87490e9a3644059474d829e049c3ad8dd31c06017caa640c59bc23cac0718dca801b132c39485430a8a3184061896b001a30bc0628c95091b0554093875f0e92123405680931daa3b0472b8209023912367128e151b8236da062cf231bb212348568fb4801b31840db84cb018a00346bf8e330f7e3d747ab841d0e9a172c00847bf94361054222801104121efa50dcef3031e38f2006c14f024e1d7c3a48d87000e02b405996c7001a024c2498ec50e7e0824754496b80a64eea062c4cb259a17c450d896b0ebe1d24b6390ed1f623c2c86440c381aa3634029808e8043008436880c309c6003c09882f10996031444bd1bd1ea643140a781270ebe1f2c3a48dfd079b47148d9841d088a0f34b8443d39bda463c20a844507a50316abc8d4a804304c40108187099604c400784e30186008477182b303be1aa426e855f0ac603120efcf4d1ea2366c7a28d971e95031626582b305e2053c093875f0e92225c0628dfd212a02548de97092365031602984cb05e20acc0a781270ec21ebc3ac877d1dc61a7c39495210a7a150c362854519ee56fc0478f2d08ba1a24ba38627018a452c0ef91931fc60d048a940c585ce500c0f5949507ce03120efc2e705e2053c09387610f5e1d643be875b0ebe00ec771876f018a07ac0ef8fe922ae0d048cb41df8076107446e99311f9d03160298277188e191c0628d750ae21c947c482a7077a45447f0919103be445a67bc5450a7a132c0fa8dc519ee33e48dd91af1e5a106446e8fe299ef07d42a285430a7a132c178814f024e1d7c01d876f1be6162c2c4840519ed37ce0fa82f11e5a3df26e2cdf51bf6302420e8f2d11ba36ba44bc4cb05663b8c07f8d4b09961ca429e85430a8a225c0fa914b177b015c047489785e2053c093875f0e921d6c44b8c2d23362ef424991bb083246ba616cc2d1e5a3dba44bcded1bea36146f9804b112d0ace77190bd21764b3485a8f17220637146e840218186138c0078131030a55e44c88021212a062c75240218262003c27180c3030a55e4a6682e70d0a1a0418c86a90ac61ca476785430a8a008404295090bda17d415945979dd6062478142b385660ea46eb42b38566072e38c8e20804355e405d80210396189c2cb92c31bad264685e90bb216a3c5c85b9103205e39dc0a88c7513221d7a456c41d3261030e45698bb0262030c0c34dd39c06389c70c8e2f0412225a6e5d2cd2216434c6f090ef21fe08246e2c151002135fe6ca818f1afd370610495489b7f562c0c784510ae240726c8c49507bd361e6df8d911b023c3c6c34dbf831e36ce0c98db90e3236ca50dc7ff024e4ff47d549938eb21d7c3a787491dea562a4b5cddf1ba60824ac040c3915a5db4c5d855f0ac604c406186d10262391436884e305e2132c4b58105024a1d7c3a489931ca925ae81e896b029e286a6d4cda9031606247184da99dca065471a4d939b8236a46e28dbf03bf06a40ef499392d6062c76b8ec709b6364a4b5d0891b9639c44c9907c81870b6c06a976d3176498427184dd099656fc061896b1e563d7c7c78f791f06369c6cbc15504121064008496b89c6132c394853d1e5a17c41bb81891de117c679192cd1e323b946cb8f291e3e113e0a58f00818756fc16d80d52eda62ec169869f05e2132c061844f063e3994826829725aa) (q (ReplayFast.packedGroup 6 0x126c24b8ddf1baa16445c446a98402082485344f3ab060844c19972689c3013462344bb80ae083404743dfaa9e37321eac3df07a9118624292cd083a103cb6f90f487bf1ec417a82f921390f5601d84cb024e1d6c1ea88dd2a7a64c47d343d5801e0f4e24d8a3886270bcc77741e983d23b9478c8f291e263c5473a814b083a09ec3d6834083d303740738e3482573fcc1018fc0824b08041048fcd031e3a32062c2f505f23f0a010c1f5177a0492007c021018a55dc00680c502561a7c098846103d2003c17884cb23823d4c8de90c501ce0f7a095c021018a158cabb87290dd20084062800d0d3e1ae4189812b093e2fec23487452eca1b62095c02103d20034007812b19f21ae4ace834907a504ae0f4800d001e04c417884cb02563b8c1ea8f171e0606343b743d587aa106c0a981270ebe1d8c3a488070976261429c84e11ba10f5685f90571bee36444c1412b801a008437486b90626031402980eb013a1aa41a48347011e04fc25b812a804303140f4800d001e04c434f84cb004211841ea927129e247047a98feb237a106c08194432b2a46dc27a955b23850f56006869f02620314010846107aa03b435c94dc88c3127c07883ed08d24d9c27943d5804203140f4800d0abe003c09884cb238243147a98feb237a106c2bc81030a6613d427c91c3236e11cc2b842d585aa4172010c0c5001a04c434f9969004203c41f684f30d0e0f540bf88e129990f5634f800d02620314cb4802101e20fb42798053093e11a433c96c925221a0c23092b70dd2158c36c83d5030e0e2441197470c4e3e22010c021018a2384354c00d0d91008635c86e9018a07a4006800f02620bc426583d51dc61a043548f090ebe1d8c3a4880711960082354c5971e2d1a0685e905503123f8a010c4bb00425c1c24a93c3217e06247f240218042374225dd057130a40ba1eac05302620614075809d2af256741a48347011e04ac25d84bd05ae344a095c1310d3e1d2c1ea8d74818b04c434f812b0d0205740628e8f1e810316062812b02fa07a4006800f02620bc426586a9238246f47a98ea520ba37f40a981271326066413b83af23591aa634080c5025605f40f4800d001e04c417884cb0dd247048de8f531a0616cc752905d1bfa106c0a980e3024e264c456827703ea06648d683810d520ea2182c30520a2066c7ca4681818a07a4007854f9d4a41740ca8fea818b04ac0bf9969018a05746218d18860b06640ca8fdc818b04acab981e9001e04c4062800f03d204ac0be87bf099604c400686c900ce0bc4784875f0ec61d244038681060a3a7c74e8e630836054c29c84e1892a453a182c7490d721ba40be817f23360c1427088d3032a066c2a7871920a1234e7ef84451fc5153e0ca9058860b55643a583051f1606640ca8fdd2e6e153a3dfcd851b5e06546e146c98d725672340d6a3015a024c731406780ce3cc4774412b825607a40078d4a85ab43140c48fea82571a0495b800d02621a7c16a84f3025612dc09f86c88edf3d3c38c8f488d93158c3b787288d030034098800f03d20bc426586c90d011dbe00781e901651b2634f800d02621b24279927103d2003c34f84f3096e337405946c9801e07a4006813105e2132c16a86819bc6470486291bd1ea60f7e2bc83de8b9315e48df44f19ade414216ac3c50002158c39486e90d7200340f4800f2b3a0d2416a80b283d31efcabe87bf042a003409881e901de5db416c8389030e0a64029855f026226441318d130d0253c20f4c7bf02621b240f4996b0712061a0f4c6c902621efc27885c903d21efc006855f02621a7c95983890ede5814279476fa4c21dbc1d081408edf085416d808705a61a7c26583a10da61ae435d93551a7a5cc44a385a12dc517260f4800d0b911b260f4800d026226442e4c67b0d3e1b4a0f4c7bf026217244c881e909e30c340c341e9826217244c885630e521ba43df86c7001a1d2c25e8349096e04fc27084bb042a157c34f82f109964acc797974707120dfc16982db2eda5dd43138277010e01cc06a81e909e20dde6d4837689e31b240a7812709e21dbc46982030b963f2489e913312b644da469d08703163b523b7c763100e1d7c3a48985185e080c919908d09b638aa278c14f024e1d643a7875f0ede13c460c92c700c2234c61693b51b7e41ec72941e9a80e5b74a2481e9318e354a364d0f91e42049c3648b7511ba22b4623c04b1c9126460c2974d256517263df85630e52085400681310d0e0c0ca788991030d13c60a781270eb21d3c01d84f10ede30642e488d31b7e3b523b7c763100e1d7c4c2876f1d96264c70e4c2f9bce264c7454c2da426064c7684b7596ea080c6ef89931d052dd66e689931ce513c60a781270ec6201c3ac874f0ebe00ec5ba8c1911a636fc76a84f11d91306646e88ad0096395a5bac779130a1dbc8bb964f2271264634286e931764bfc96080b704a6098c323860907725b8c03c8d748d031a143408053052a37c4ba948ad80765a4244bc67b0dad222610491e48f7f00343df86da8f97062c76b47bf801a158c34f87290d721b62364d0371cfe06547da44a7a90230621e9c6e905a90f367b581911ded07469668e75024a1ce20e5c151029e051c7d54125a156541a006c125001a1a7c09884dd1e82457c3648187024a1b44006842b2b861a7c26e800f0606) (ReplayFast.packedGroup 6 0x1eb49d192e7068a04dc2bd8b092f5e2d12270c4e11bfe193c70044e1899623740a4804d27464b9c09b8b09092a139c6d1448d891a13847f6901102aa193c80596cd093e03c42288e5300960092270c04d02921384b66849f01e2114401281911d861c6475b44e189962374249c4e70925125e8ea864f23ad124e7b8864f1eed12366da8e170c9e3854b6680f1031e362a235c0c509c601240ef80170da2440c159846b259a439c20c849f08c6441a235c6d1018a138c02481df002e440c159846b091a3eac7dd864f1f6a5b3424f80f108a21384724802509ce4ff2246d10309962374246814b09ce3c62246c4cb11ba0134008848d2d9a127c0788451004a139c71a448d89ce3c8a235cddf1b56193c6ec96cd01e2360c0ca8dbc856737547d890ed219201340a5864f21d25b3424f80f108a239f401290e708c643aa012c09300721cf40128747057602b20efc0d501ca03a407096cd1bb1012627384e3018a005c36885430d3a003c26581df00923d148c78fd9232e072c3ff8419009a1d7c46e827b02564442024c017018a138c007869d0da211b42a181df0996012422796cd01e202ca0efc0d509523b8a024c48502463b8c159804903be0554235446d82560472235c8dd00223f7a062c18101890a46899926f23e1099688a81d504031634344412b83ea591c8a54123882a10748d8411d8402082488e40c5802e1b442a184e302460474062965308d5031626580c502560394b2981afa3aa3fbc8ef8419040e2372095d6532325031626580c5040a0394aa682f5030a594c8fe8ff92a9247c2092cfc9227e552489940c589960614b2980c4823b048c3688543023a594c865411d8246005c39386c50da2150c34e86e9001e132c26e96532d36047409586888247138c00b86c50da21a7400784cb024607040f680e7039604943278ff323ae013408184150e7e07d40ff914b2c8e448a092c0e70dd2132c7ec918f04ca33b40268103082a137439f868903ea06bcb934123824604942cb864f0b6d049607384cb030a049433f8291040a553446e82f51ff90a4682d81891fd1048e242800f0996440c96683d3052203a40c2812287a73c5c3278f2885231214a9e864f1c8509967ec9111232e01345fc41ed9e8a193c7ae41c1a16a193c86840c5a376468410480c48257440c7da8f230256031486b412b84ca40dc1c7819706ba437a092c0e70c9e107410488dd018a3f6a091d0b71c860bd41e9411da2063c8c09190a2818b0bd4aa640218402048a00bc6c50d3a003c00b80c5023a008436896bf1b3a418208ec6e909c613742794021818a005c39385450d8a150c29e869d0dd2003c26584e709ba138cb5f97471e5e125c0de8021041a12ecb36896b01861a24092811d1f0247f471282470255047608e9755038208e40958c9483831ba41698627052e0a4496b846d2b91049610681b319b6015c374812504a2098416786092c3607b46869755077a1002092c38f05da124a010c155001e132cbd881250042047610083d51ec63fe4703811d23e106f60aa81c0824b05542468239024a3e04843890722fd049610081251dee4ecc7b88f3d009a1064ab381bc892f003c265818501ea12ecbd884971f92062482344978402125c17983d52a9a3e0224bcff9031241aa249c2d3071e189c9a4934b1a2a34342b84021a03e47f471282470041123637482d3071e189c32393492f2208c41d38685056e4d2c47f80ef27e5008610091fd22fe0bcc01043d585e60c4e51e85bf147507067e48f331bca44cc89f804d0206037c20c82090e7d04ae17c848c824b080417c971f0ebe1de40e095630b2245ca091c2f92a99031600b87270d8a1b4434e86e90a4e003c2af84e709ba138cb5f84f32e8e3c8c86590fd214643a417c859114922994536989914c10096446874f2b15008619592fa802f1c9c2a286c50da2150c29e869d0dd2003c27384dd09c613cc0108017004a07d44b5812502560194101818f1d0d01960c78eae804b039c79784cb004a019420a80c51dda36c40e58010818b1054073814900220312012c0e71e5e5d1c00784cb02aa009420a8011018a36546d68dbb05f2164446088ac818b013446e873b00e236946cc88150f8216442e783d1115216a41d884051b410096ba380250926126420e8b8f0f2a2e22012c15501ce003c26580251de636d47e382f9115a575424a88bc804b039c46e81891e0d005e00786e909ba138c27984e70996061407a84bb002e07d409192ff2dda009200bc0f50976039c00b8065082a03147768fd11f2e072c0278c12818b23740c48f0480cb3d5c8eb8e411fd9005e07a84bb1e5e0194062801683d301440278fd2802f10540aa80e703d20d0469280171dce304c7c940178b22005c1894341809e012c7254313a6b21cec3af877b2e3e0c4c0df41e981ce23741bb406581ea19fc03280c592d60274abc82cd019501960aa80e7143623740628e53009622b2010d747090a132c966802100ca1aa486882032135019624292cd03d2019424b874883d31214966953d0be2072cab488dd0e9500860c280f5004212ec1ea8ee51e263c6c78a81a91e32052c19582f303d20d0404e95d30f510f560e583d48edf2e2c5c442ef8322063c6c487191b1d009604786892f2e0094177474b80223ec23a4cdcd2142038c008449781c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c38b80032542191c3229807119d047e00192a12d9a000c36586c508021c9403383b92a6a4dac39386d1254208e4374838905fa0f040bf8565023e098412882d90c120a5c14d97bb087a36341a096f503a2134c3bd88a907be172c2cb43df865201243b3873d1fe2266c734874705f2372424680b11cc107466c680490ece373c0e894e12cb5047e0bf86d107121b2c11c8025023e0ace26985970c9e07063d58fe6823f1d840de92cd21f601243b381c1092e013408184930e7a1d7c3a3811f11820f7cb6382b28f57062482c43c1871254d49b586e9020e1eac2ac83c092775b6423481de91a705848e943c18f565c9c01783c088031c6400187270d961b14374856502fe15542b585570d125b9c200846d84c24f1a200c003254211b4a3f9755080200b406681de88db000c950936b119e089ca0182ae804b11b401291110406465a467c0d103bd1eae22e82008773000c3748429300a0f7448a83b9020d005e00b86852fe5005e00b977d31891dfe8738ca7297e3112202c58b0b1217fc202874b8c8a57acc6f467f831a06447d1446bacba51a21e4c15525c90b0e24a8b1085230834a0142678bde1804139425584a6098c30441cb8bde180413841af8be6537a092c5ed3081012602481ca82471094203410784aa099a033c161020d00462bf858117e5000e368853d1276233c008816b0dd2003c2658a450d3a150c94381a726f2021406a80fb01da03cc00197b12c62139c26e84e32b5a5d1c0d9801302463acc03382f3035e00946f4829102a227044d383c91831048e4a3874b00460094327867f13263d9a009d79703d5000e008816b034e03cc07680fb01aa01cc0429379250e1b142a1869d148a24ec467819f0dd2003c265855f09ce13742718d4529265d1c009846b0e32000c03382f31bd229044e094bd1355000ea4980130c8a0494bcb93072296000c5c584952b26048c77488d3088a23747a54003a296261432787ab13223ff420a8002824b251ca2686e903e2500419482c31435004e20380131d66019c0d7802500420492009c77b117a0ca4bcb93072296004c3bf8a61193212545ba4b8b945e2dd64468375136929b632382b094cb343423e48bd8ef6020453288bd14c129969d7836f138d2986889918d05f23d1a524c02b01465952522c01102d624ec374800f09ca1374271817d0d4a1dcc36281a726f21a2404295a504d5286e540849515150b0e8a593fb1e760b0c327899391ba3ff24c8d5930586193c24c877e930b3a64b958fda84d323ec247891a84af09a412b4947a75e2232227c5f32fc1019e033844e927705fc0084909958e16fc562490793d20aec4db477f8efe3cd446e8fcc917b193c45e48cf802214f4aaa41ed829e05540f647bf83164212179c2f30f7e3d8c17c912691833c5c46790b485e71efc17a82f31e6522f63bf912a915356145aa488d962a12545ad40118a7a534c0084823829e304a1eac58919121dec6658d291a220f546b447bfa2423d6417d91c68ecf00ec01f80391b3d0806b9395a504011d863b387608f6306440c78eb88397072c772814b1e311ebe0c8818920e51ea63d4818d03123f723d4d05103223e523cac051009a404a3bdca47091e29123bcc3c500025b8ca47446d804a11b23b3c0e51dc51d8677180e901c237623a7c03b007a00e46cc474baf62592495c4597a122062481440b3933602cc2cb864f09a51d2619590b08e2711ec212846a8d53658c63289c089af00041358c0919e234049c38cc0865f438c32790de8653103c26b4327864e473c800832b22d50c9e1948fef064e3f52194c329065e456a0efcddb03bd17c608c8cfe8b6f162c9e24597a08239ba279c19720650b0e16182bf13451386b6d87ff1f3d134e84281892039125e7d4864f1f75124e0a587672b6242821a0c04d06811236733818f1f39121672b893b200111ae322847f08f610dc20241e9809a07a21e9d013031241fa1a1c0e51bc5077e26994e91cbe066c7c841bd87a63c8a00ac0151bc503160c4819120e901967ca8fd91dd63efc4838fce8093053c71940178dd21c4c1ae8688802b03a400a4011801e1a74368801709c6012401280c503be00442354025840e07fc102812b2245004639386c50da2150c29e869d002201b40128415083210340de96cd093e0214078834300ca3fca1a1c3431cb6406423190408687003c265818f1d9a0bbc746802109ce3c720dec5430a7a1a7400784cb23be48fc0de808505de44fc01084e71f010bbeb93803303565b720dec0590a8a150c265808f09ce407c7c087ff00421d840de87af04160d0c195917e804b0094808864f0826402c804849f08c6403a012c0252d9a127c078818f1d8a104c75f84631d85009624b806d099619fc24987ff0ec21ebc1a1832924161c649154011891a0bbc00896cd093e03c4228855f090a1384727804b004a053c2738e3289c3003c27088f1126a242445a92a3122113860aa84cb004a139c7188c131c8d12166d98d808023003c24280111fe6193c7f74011802223c449a8909116a1a44a17886d0abe4d1ca0f89108023132c0aa801109ce3bdc6098f9e890b36dc3278dba85df00fc29384cb009a052446e84e1090a5b3424f80f108a20bbc01284f309ce38e2270c4cb11ba052401f852709c2004427984e71eb113ce0a4804d26b2) (ReplayFast.packedGroup 6 0x132c37482fd29a61a241798277044e4fc415880cf0b6e06cc01a810101fe12a406a96e900920ddc090875f0f321cdc0eb8a5081ff03fc16242fd88d6598425442f387061ae403382c12f26228a162ccfd0da90b062af8570855b514436a41d7840a0b1205dc1971d7102ce2b1838e81430ab4582848f161901f695e90c480cf000c393807d02ce019c32280b300061c9c1a0806680fb000c95096cd29a6000c950872700fa019c32280a10da24dacc0386cb05b602cc04581d7009219142b283db2c8255e43b081870ece0e3c17882b30175075e9a486450dd21594202964124f6075cc5186268027577400941d78c8a1ba4389927b019617cc016992331ba1d2a03ec71900ce000c95098071276534c033800301424a849b582db300e1c9c36887190ad6149c02481df08e65d540eb87a905820394103864f0c9a1e541e983cd082601f49d187390af61d6c40d881909c21fe439895ed16a22da45a284af0d661ebc27f42c18cfe41dc0c4900483af075c14bd0df1f6a065c81b41d7892e06f4327832f032e40ea0ded0b9032e40ba059c54703a2648a033c0672c6a06f4001936b2542019c0b386d10942028416d82fd0166069c06882a70566433c86090fb092e193c3a48a1a837b000c9b585912542019c0b3808f28fe23b436587270d8a128417e87250bda191c94580d1034e0b0205dd103259a06f487d40b38142000c17e878325424dac16d84a10165019e050800325424dac16d84a105fa1e0c03381872af202ec014829680cf028400182fd0d8a1b2c39381d70f061594950936b05b612842c882f3071e384cbf9868300ce0f7c15990fa87bf000c36880a105fa1b14365872703ae1e0c2b2859105e60e3c70997f30d06019c02482f1254206149b582db094202cc06882a70566452c1ef42f38142000c95082fd0f064dac16d84a12692534c06880b2852f5dec05941d780061b2c17e98c50bda1c9c2b285fb0ab61314bd5928b2b92191c2c88f5b01424a849b582db0da2128437481d702fe0e3c23080d10581075e14b81d7117a0bcc3d58a2e88c3058436895bf23a50f7e3b084a308c10f56454888d07be1a3458698d116090bf6050800325424dac16d87150e320bf406880cd005a00ac11996f5055e5d540f742fda9a6000c38c878303bd0b0ebaa97b103ce0a9c07f8dee852f4b4c9998318840318046a4411f8d0a1a0c2f840a18586047c00186e90d8a1b2c39392a126d65b342c8820102ce23b46f795352eaa05d414b83d50e2e12340b38def0d961b1423c847b0be617fc05084372d0e0bf408994a500691236ac3848d021e0b021eac7270dd26314b6485f72b0e044c246429780061c9c1a082010e320b0c0ba96352b0e077a100c00325425b3439382c307aa18fcbd882012b920a5c2b29641054e5ab21efc88d092a2cf4597949116a90a5e00192a126d60f54bd882012b920a5cbaa950128fe50fcb6682c32b0e02ca1eac201058602dc001859125425b3439386cb0d8a1b4408f86e902fa159479c84910e2e0f5421c832732465004c6f43d58dd2000c16186cb016e080408f86d10e4e4a84b66817d09221c5c1ef953526d6561c1608161027e019c0178c1d2e4e0f521efd80507be563a248c0030e4e15942c892a12d9a4dac36282c3023e6314b6485fb0c8e561c43e92ff006600bcb8d95ab038a02cc0b0848c88033224b3c42018dd2000c36286cb0e2a100424882008b2301e403a8546840354d438a8719058602dc00192a12d9a4dac39386cb0d8a1b4408f86e90aca155c2b58555064e033410081df07aa5b9a248c17d0585123609f82c0864f4b4c18c868504ad0b0e2e5816700064a84193936b0586069ca69811f09226314b438def0a8e10ac388975511da54d439382c1a9ce266c2cb84d3091a22a42c882c08587047c193800325424dac24898c50b96059c6f7854708561c4403c975511da54d439386cb0da21ba40e5806705fa05e413592ab2296070c0db81af04725d742b2887d01220ea413b82c10d020accb068dd8858322a41608c990b7e0b0a230c461037b06f424b804d27a51eae5188a4114664c6451d4297852e0b62388c47b31be5a1c0d744918c8e0b640924327823e000c38c871525424dac36884910d0a180400081cb0ee65974a5d896f007e0b6496981670a8e33642058c1d02f233fc22180cf00d259b463b87110f5635a46888cb3064e082498047119a6232b2248c00325425b3400185cb02ce151c03c936b254237bcbaa86cb0dd20bf4960871929560bc4388811311da1c9c368811f047205e42b2856b1c365b9c2aa868907860c2ca018d75012212441938a81151a2a1454193191525124624888a90f563f1461e80ad0e8e1ddcab1916f0b2245a23d5cad3072a286a2e5c0032542047c2e54783a542601a2e5d807030d1006c0283df25da10a4c02949d07ba4b042db411f830a047c2008379000617fc34184938ab61592200c18311ee000c9b592a10e32047cc9c86770bee1a0c30085870ce208e4374966d07123534100896f05b232fc2c4858b31ba31dc36892a132725b349df827700d2000401f86830d0a046467f809102fe012439e873b0e8e1e0c0568d931822065c5ff43df88525e121e0c051009a3eca1dcd14b03d21cf21a0c56b0ac9047e0c2811e816702cca7341d18872159208fc6e911a6)) (q (ReplayFast.packedGroup 6 0x11fc02c83ff0c0e01141d6808528060ada0ebc05303ad059e03e84ed071a1af434c86e705a6059c160c5030882142a0b3c07d09da0e3429f86bd0d320b049308166858303e4160931e81671a643739413042a02ca220c38b070e1b9c38085610aea191c39085b705264e9c22044ed8a7a1d2429e84ec82cf059c39b44ed80fa159425f84ed0d961ca436085691816005c29f85410f0210fc2fd838f318a0b341d444ed80fa645414e84ed0a1a1d2a276c29d01424952148c64704620a4415b4283850613b42478b7a8f0719d434f99428f0312fc2ad429dad7e01f2149c293053a1822272c60f2b4e239a03ec07d0d0617fc27286fd0e5214f4c13856489cb01f40bf84e5193e32f40c48c8489cb01f4559842b0bee17fc28687812bd50a0e24a84ec84fb4f8c13e82831d2d066e272819b032e066472e419b9ce2066c7d244e59d7a401c0ca9078860b0c14272474b8142273a270c3b3081a0fba26ec7d107dd12364cd936f29cd0c8e96a838906450f4e0b983d282cf14342888d792c8501f60bf816700fa143c28686bd0e9614f4b66849f01e2137427094130e91059e3a5848c80fb1d2c0b3807d058a1c4c73c41678e9614fc24681670312063ca508e7082cf3e940c581670e2639723a5c17f32da1ba43a586cb0dfa150429e98c10d8a15a42b242c38a8214fc43282c307511d2e37e853d093e1d2694085648e6f6364884471388d2128a0d4c1a90f091c4611c838e891b0a7c286848c8de31b0437498908d8b0acc1ef4681a10a063490a467f81c65322253c14f094d193637197fc8c7f0e548f9400781be001a235c60f312d04ae235812a840317dc1004139828e04e230bc14f1df1180e21383dc8037302c00d45f9886e31aa2f9c6172f9917c61bf8ee08b971b84a0c4597805e3c9a2cac03d0f2d0a2e31e828a8a9b18d4378450581d223d21fec6c307f913fe3768d6289db2eb42448b9089cb3a6c72681971cc5138636784e089c7274c4d9995c89c31504c6044dd8bf2180c24144a381e2128224bc47b0a0a04ae2ff85f708fd00960958024823b452cb18811c89271a7436a449181c623a2246d2552b7a470a238d7b50b29118690a921d235510ee2f685f5055d0f7e88390c10c9e43ea166c2cf059a023a1edc43b19e507260e48914865300ec9ea4067a626195a024c60d0c262702006c06700924e0400642c5a212059e8498189205500360248067001a059c19483db28720b14a1c82210a8d0b1635c84ed05890f6e033804906520034a1b85f70dd2060c27385fd0bda50e4169827307b6219cae643dba86e1ae40c185fd07be1b52194c49f001a019c0bc8328801b534c00643b989c60ee2162c54305890036024806727020034ac383db1d61101634c870287bf19d41b498a487b705f400643d58b2e441a1e6c0e101c646f2006c6b9001a01240339437079a62942fe82e506d10f4e257854c879b019c006804928720dfc1d49502877310a4a4e93772f561a6c2db400d80ce012400683b90d3250dc2fd867309250ee6006936b27ba019ca5b42f381a23ac2006c00d0dd2012403394370bee1ae434e84dd0d1217ec2ad82f3030e540c1ae94390d72228a179c0670d721a7417941c1838243021bbd91121b90d0e6ba92b2851f0e7c1474341810a0d2a0d8c1b103d50cde33886850d063512197c8c7184900561a1801485b30b640c5833685b339ac0c48e5681ff07ec8b240bb81763e7c735819b20e502ee07f80bb1cad03fe0cc81952001012607f804900ce4dac950832f05b60b6417ec6992a750b6607f92a1065e4dac16d82d90c8e019ca6986b90e425a1cb66852705fa54d42b2856b07aa0ab2197c0ff29a6019c95096cd300e0a7a194d635053d0bf621483e50a8e1a6c9c740ff8d72019c2a184e700920bf40c3965309ca03fc02980eb008a534c14f40ff81fe0bf627286b9001a019c179d807010a4f7a162c0f525fe0b0603b8044855b3b5c844819520410a7e03e90950312273c16a864f20590946109949283db07b481e8fbd032e43920f6c1ed20f206447d241ed831a51f207fd4d300ce3ac2032c4712ecd01260c1804900ce4dac95080652f2603fc16d838d0ac903fe02492a12d9a1ae403380652f26611c55985650fba1c0407f86e908e23e2207fc06729a605fc758406580924a849b585910d72019c2b8855700ca0a7c0c286e905b60b6413082510c8e029ca69811f0c1101960bf849f00ce0194a6989ce818f38ec87f4065809205fc24f81850ae21584033936b0aaa4a8435c86e929a63ac406880cd266e191c016802b0e425bd4bd582a70ece1d84559807d212a0ca40c480b30d3e1a6c367838f03a607b41dc823900ca1d1c3278b9481671a2436a830327bd012635c80670092003406382d3266e02ca063c00d0d72019c1609793308e012434e86e9018e11a426e8563071e0d745598688818f003435c806705825e4cc2380490a861a7437480ff09ba158c063868883af03bc02240ff8d0a1a0c23584a92ca601cc36a96171a89031e1ae838e8093151434e86b900ce003415686b900ce0b04bc998470a8a150c265817f09c60614024805308d211cc3b094d305e6031c153808f03d207d403e909501fe40847c18f7311b903fe19488231ea6193c7c74049830a1374160817f0d72019c3228383001a08e42a285430d3a) (q (ReplayFast.packedGroup 6 0x90c2ca4c73b2ce64f44e04c6d98da329c0a58c6698db05240aa8c6c93cb2a442c4858d03e6279463947959506123c54843c180a201343ca83c10af240525c1c469093d27964f28a9092772e0c8b047a99276064c0c68e70837b1ea40de8fa889e7336c67b84f31f592916522908e99f319d4b22831499ef06440c68f9899b743547fb818920d1336620684171ab13306b0d813a996f0be42ca4045808a00324e9c0cb03bd11f64e99630835f04940d7847c995b1454a3488d898cb31949284c9d8d7a1a6420281770dad3196327925c84fb09f48d69159050a3a925c5c411082e489a07fc20901fd282e1078a0a8cdf147c33786871aa10eaea9792cb0755148625b85209197319490046178c2e232a337c66f0ce6147a465c8cb171605347724c9b993a326c92784192451327620d8c9c894f129ca4090cd02a205547924c9d882a10749194c9b882e107c916480b95162d745a4880b163d15062a0853f011d325635884a4990b50ec18a4a5386f2294a3eec20f25d50a0e14187dc96eb07546444a4796ea02845ac477b8ef6291a529c22b0c4a04940d786088ef71dec5294c83810a4bca5d1c16d0a8d2e165c28487174530a624a8c2898ff4d7c5b34c77a6061764a544c6ba506634a632d1fb0af2436262ec69d0da5311e8c0974522f531161cd8357310d310e5b381dd13ed30f625989cc985f64b45a7486990d250ac9a944718c1a11c2616c2bb13d530ae2c086370ab9309635b88d098370aec4f64c19886a10cc5674c138d764cd239bc5810e6d30462bf990a87ef19041fb97e89813079cbc34bff8d5e1acc5b54bf98d1e1a44519435586aa5ef25f7c3c50b3d2f863209786977f350c36d4bbd910221fcc0b8cc88a9b0fa42a64bb7895a56a25d6c69128792e6e35d97ec972b1adc171885c971f564c5ac4385870a555a43cd37310f2239a467cf55239106ce0d992e28927124c9b540c5919e031487049839306326a5c5c61711963c925c1c1fb040a4562388c03926b21ce43af939b2fa65a8c178871096eb0284a9c8b24960740dcb518dd894e319c4341994b000104be097813106952986046808913250d066a192b7068212a2476c213039d0a5e476829694af2d1455f837114691ebe3d78b3694a35e54c8c4a45a0e240f24e9d48d044e59424d9c2052c1926ae9c59108934f109ca4e499ba202063490c499399fa5b724c8c0fb2559233e06288ce930b3aec83a81952005260e0c48c7e8fdb5cf401687ec91d323a40c6983891d341d40c98e6c818b23a40628fa0928f183ca82425baa1a096c015974a927740f4742819921c9245636386cd11eb057caf248ed91da06340c4900091db41cc0c88f9e82235f1c088962c91d306340c4900291bb22f4b2948d387ca0f8c0469684919f40e40cb8fb887ff231c467437d86fa63fa141c28307fd233e5818a90918f0e8c54848c1882648ea04cc099012e20f2444c159111122fe347868d0d22295a45ec42708460f0a0d8c20f0361228e5aa8b2f07962c32433c23f0c9521964dc89c1079626d242cc6e51855206e51b941f145d1f761418bee8f5f26e41b98abc89db0d2427647abafce0c6a3cbc6732c091e0610385d28e9308a401a46f1aa8e5142251d32f2c4912862948a5c88832d6c561837114710ffe5cd8487176d0f4e17c8243134d0ade25794b084cb000420c840d1ab9075e0008c1b196e317464d8d67088a260a0ddc39910b105de15b856102ed068659a8b6107962c4a0bbc2b7030605fc37e8185037600042c3853d008a05dc5df8be707962e320bbc1bb0d060adc1bc86bd0b0e19f4338838b04ca0e1c000803f0a7e14f48a685f70d0a16242c5804507fe05dc863934f03ae0f4c201850d0ec231dc3548cd11af6080c0d0936887ff0ffc59a43d3a84a4d3c25084a30a1a01cc6a24357a6e6468a0ddc1bb070e0ada161c72727a10ade29e80450a4e0ada160c10d2a4d06ee0dd83570d32431c39386e905861af41c682d3058250e21abc1bb0586150435e853f07a615a4605878106ae17ec166990887a714f4022836d0f562cd21abc4bf0f2e0e3a161c2c3070e0b0c220853d008a0f4c1ab8b3487a71af425f856930621b2c00b4357808a0db45b68b4f11322c4a161c2c30a7a011459a42c38586158422082c30d7a1ba434c8727008a0d5c28582dd15922d3c1b683d307220e64292c7210c8e27da1abd0c70e4e1af41b694390e460e445648b4f164a27dc0b98356858714f402282c30f5e2cd2161c4410a7a1af425f85690e921e0424f85fb301e586436586f1030a05fc16185248f5f01141b687ab95922db45a78173095e4bba3cbc43f0f011e16afd89bc8e971bdc99f86f48e6f1b84356946326bd1c265c183cb17c113b61a3808e892f12bc9ec93cc888314f4022852703760e1c15b41bb8a7a011429382b70ac214f4022836d16de06ec1ffcac9169e2c4c1ce8924856f1d2459a8b6d16b22c94589868f290d0a7625793b924e90a5631c861f043657ec38493730cc2505a0ebc37924c21c9ca288a70808b13b437e804480fb32ec64e81891905011603e8045053a09646b68001078a19dc2c386710a7e075c09599671151059e9f98294816722fc5ae404589da1bf403e84ed071a1b9c35e86990a7e0b4c1c3829d03ae059c86380450a0602ca022c6490a7e1af40eb847b092e) (ReplayFast.packedGroup 6 0x4b4c00086770d06161c2c686710aca59e40c397f319125b640ea9363016e047a095c0ab016a005c3688001007e0f142c3858d19764efc095837903a6139c0d081812d3607dc0f181d525aa0bc466987bd0792240449083cb11e1078e34285870636135c97481e319ea193c03e41f78002161c43241d386f2000434285870b1a4b4c0ea8c890ac659e2095c0ab016a00041e293bf1976005c368803f0cee1a0c30086850b0e17bc2c686710256139c0c0856504e25fccb2e81d303aa4b54a8482f10252334c4d48077010a4dac2218d41250231b403e80d126b209dc3d683451a22141467641d38d0a18042f7827106d2161c18d84d72af6078a095c0ab016a00041e293bf1976005c368803f0d0a161c2c4858d0b1619c4969802504b2132cb1098dd025607540e99363041608e40e589a9016e00d4080877f31561dbc6268c5f05963162095c001078a02ac05a86710da2005c34292d3004a4efc2f78cbb0c02322413697fb025630dc0fb877b0ede22b462c4259802e1a1405580b50da24b4c33b86830b0e1634338856504b207540e99363039602dc9b5811f0a1a5fca12cc0ab016a005c36880010d0a075e96985870801046600b8186816b02d433b86710daa5a0c0c082b4816b02ac33b86710daa02d421585ef002e1804b298118816b19dc33886d50bde005c30080b5023309c467b82b4816b02ac33b86710daa05b455985ef002e1c0c34186850b12162c08c853d0a7e075c2b292812fe6100c2868b67023e33ac05a8cfc823302ac33b86710daa00041e293bf197616242c598dd1892096426581192556334c216411984b216240558ab30ce217bc00b87030c021a142c3826d256655e41b4812b0abe0c8c08c8bb117ae2fc45c9890f17c50c8e5c68be717a22fb45ee88551af90966559832283af00042c3896112960f2c4cb4047801a068200bc1830b12162c055801702ee637421585f70bfe57ac0c280ab002e05dc21586770cfa1c4c35485450952050419b4017808e19dc2ff86830ce21b5437e818503ae02ac33b8671008e1b5437e8017063a1a1418f884902ee00342fb86010e3209641b5896f0646150c2a282cd11450c8e0008587034107de342831f03ed005e05586770ce2011c36a81770dfa17fc3418587030a212400b83231192075e2ad81d6919302ac00685f70c021a1438c836b055e228ea6989e4802f19dc33880470daa21242f781850dfa1a0c3008685063e09bc1c78259002e075e2b284cb03ad212633b8671008e65b436a47bd9a2233b43278d168edf053c0aa8c4e8d5319dc33e85470b22058419b42b58c0217bc1378001078a161c639411980024f046684047815665d436886770b12162c33882b5085665c40bb8ba3197e63742658c4904ca061408c804700aa01a4216c42d1979046665f8001078a18042c385ef023209bc354842d98c6208c64f42b5815665d436885890b1605dcc6e8c49030a65c465f8001007e32f46b68c63193e307c0a79516815702acb5842818002161cb3c42598c021a141c7980d0e5107de65995e70ef502ae0fb80ab2d0606040c1849d04b20ad42b192e905020cba15ac259015607dc0c096830306099c2c3996b09ae078c300868506d255ea140cb831305096605581f703060604b4182670b0e65ac26b81e317ea04642c4858d05e204a4b1b95b314aa000401f858d0b160ad4634828119561ce4197939b0eea014c01a80912576301455a8c0684032b0c4df837316b507de10080ab2d0600042c3842d03ee060cb4c8267093a59c49c38258885b00042c3842d0ac6228a216c0ab2d0608040c1842d093b099c0008587194110b610080ab03065a0c13380010b0e10b409888a2885b1804342836900020f142c3858910aa31c469699531a5234d4265876f093909666668579199508060c080aa83c700042c38c0f198e56dc69a40ab83c60de41008cf70156061cb29808d256e1a1495a420183c619dc33886fd0da5078e05593f514e219dc34186850ce21594bf995ff0e5104660f18ca501c2300a055c0ab042a161c2c68cd90402061cab081190d0a4accb4c860106d255ec464825902be4ad212cc685256618041b488e5023d080666c8d771ae202ac10a86fd030a07dc12c842d0401185628a8140885b0e24424425984b265c465f82152ad6336c000803f00d231a439c939b085a08e4100c72905a65db438c8200885b0004b5196c7192d07de6618c0282330de4c5d40aba7ea29c400083c50c021a142c4858b130235c40fb8369030e02ac08c821319ee0de405c87290aca657c2b4856b08590466b4c8d710c0217bc1368cb50ac21c9cabc867d0ce215cc656857481574fd44c081f7030e1a14341811901560cba0fbcd7100020f1430086850b0e061437e87290e3218541b581f707120c34354818d0f79260665d956b32e226046698c6699ef00041e285ef0b1a084ca844cd994e200042c388a29977078c65980e9194907de30085ef2c7607da655ccd9000131c6300868506d24ba4abd8cab192206246384cb58d0a4acc30085ef04da55ea472c8e5116e0dc449b4c6799b6000401f93592746201465a8cbb2751295652a8c66986f01440258c3699b75adcb254cbb80020f14b334ca1994232ac60193871975319e65a814d18cd31a6027804d18d1329e324919e895301e403984a88b2b)))) (q (q (ReplayFast.packedGroup 6 0x145e53191c1006200a4080810f20ba062c0c68ea5235a297c535846908e646f48db857900a2145cb0b81411ea64704045808301960a9c49d96d509960f74c5e4517a382106c0878f53020200c468284f50a2e14cc2f784cb317a1a6c1f14a6ba0ba062c752810f1ea6045c08a8101005200c453191c11a0a0334043808301e246f42bc841b028213d428b8533099662f449483e094c723dc8e14a5f81aa039c0668469237929560a4814f1fd6292ead98f52923f247c72c48b18af2478a063c19f018e15e476d47bf85da516216cca2f147e1224317928914861ba4228861b086622c445a8a39093e6494c4c87e51032213c22c857d312e02f406c888928461efc0c582d90d161a1483048bf8c3622fc379448189023dec2688a5c82ef05dcc6d4a49ac6e1b624f2c6470e4106ae95581ab25d65fa2321c6490c864b824f1d01d23ba0cac8be49d58bde4b724e5d6a9028126a60ee918893074f84381498180aa4fa227dd45b2fcd13de27d84f7204d25be219864b042e5e3a241c5ef028511e61e2970d088e10bc241906508f1248e34c953b0d32275447a891d139512c622c87e90961248631297288a07140c00644db8d7a19b208cc11909b5245634d86bd2946142436948ff8c225eda47ad2a52a762702477cb0911de2c342568a81162618b429491a691df158c58348e98ac22c2a472c3af06cd236635e869d096e162a464c21b05c20dbc9cb48ad8b021acc5db88708ef71dec998941e91470884ae14897b11e2e1227ec6af263612cc27e4749845a1d22435c0c528f60a82432c2032259217ea4e89288b972aec2e58ac490ab0dc451b454589661512424cd0d321a00d23fed219241a13447b647fb82be5bea3f3c6b115510a561b782948e87160443587428f7b58a454442ef85de5e0a3d6c69b0c464cd23d4c37f18711e4e3c9926c808705cc34782e106e21bcc021886d0bd260da3d3c5bf27211e4e998888531fd1dfe9f0866a8a8b1adc2a2477b8b0218dc3aa4773951207744f746c5826e2a4a2a6c6b30a990aaea1482ab0d890eae2c0821f2645000600083aa8edf000447a472f800224522cec0010b3908be000822e84ab000412a4713800258b2088c00102210a4e000829288db0004236406580020192381c0012bc9095e0008256820f0004083445d80021172378c0011f111b5600093888d8b00049ae46a98002519a344c0011fad0e06000838086430004190468580022362341c00111dd19f600088fe8cef0004643424f8002093a338c00119c519b600097be8cd70004c6046598002624a2cbc0010b2d18ee00094108c130004610460180025bba04fc001013d17fe00096ba8bef0004b9d45f3800255d2183c001060d17c6000963e8bdf0004af145df8002217a2e0c0011a29044e00081128a170004285458d800218222c5c0010d11162600086ed0d3a1b7456b815f3181161e1cf8a948a8b160433687a68a875d744db450593be29f49a089e289bb1e4cc7f44db977a1c3a26bc431015e12243ed87e308b1127632c98628887050c0a080290106033221ec02d006610f443e442d88725ee2055c66b015510067538e91065639421f6c6910d1a28ea0b3d35b000203bc0b343d385a65d743784379819a12321a2c20728950cde24696890d890cbe00082e52c5a30e2191c3a315250c767bf84d124550b2e60d89ba856b4c54bdb42a1854223a481c81991d010a8647490e0850319d444b427187462772133c3910f51099631d8c4484b303f41f6407d840a01f20fbc6431811078e34985f283af103c3f341d38d6e1ff20e5c69f0be105b6524944c82570bd4150411f8d3a318208ec03b2a2d04662ef909881571acc3fd407d86720472034c4112885011e34992c4804b137439740178ac215d2000c017000257dc0234001804a658400b804702d64de400b817d02f2180434285870bde1634138806925a6075400081d32af501a630085ef04e21b4467b812a808f011cb5840018d0a4b4c3b98001078a33c46298cc7181e654c1e98d08808f005c0b49379002e05f401281790c021a142f7827119ee4acc64192ac804b05fc00bc01700aa014c1974017815605b408c8025002e1a14273818100d20c6c60e8211304a350407785410156047c1bc80010b0e011c394406982da02ac00b802502320604300868506d2139c000803f078a161c2c4958325d21dcc24e806918da170465f8c692d7e4efc03e873d0e8e072c14081a103ee0dbc48441cb800234a460784db192105b608c801703a602ac08f8001078a0464012801702da58842af831d19121a1418f85870e5200345318a7314d6297c9538a4a82db009434280170002046418e81d6823f19dc33886d50233046405580170da25a0c0c082670255046600b80250b0e1634342811f2566558408c411f804a047c055412b8002161c69c8d7b183e4e1c668411f82da514205aca6d0751009605580b5023e139c36880170d0a4b4c095842b0b0e163401281d52ca6072a012c001078a02ac05a86710da2005c342811f09ce4b4c01285890b165884c6e84cb025602ac3688017191209942158001007e5b34c29965301aa30dc24e83c90ede22b4627411f815604ac21580b5023e248cc2996531a82043c197411f81561b4400b80010d0a161c2c692d3023e0de45ba9678823f005c34280ab0da2) (ReplayFast.packedGroup 6 0x25cc4c08527324e2552240c269004e0c942c8848125122c22240c02704d21644192805900ae4cbc35e973f323612ac93a86b10d5a236a192c591064a258c4d084a50d62237a192c591064a24cc4b84325b1ae2682013c269064a25f42af8591004e258a192c325090224cc493895889030c942408b2f0abe25d2240c59100a6016402a84810abe25fc4b38943123e50542438885247a1ccc27c9276890301d402c805300aa01e44ab854714ba247c4a084f928650c962c8807500b2014c03c84cb0d1e2514013897f064a259c2a384a0864b016402b89810d7a1b44c8d973f120612ac4bb873708a623548bc832523b1009e265802700f20f74493807900ea132c2a3805900a601542408179091925162c8898f12ea249c4b4941510fe1cc4a36894488a7015c02985ab1d2a114c8be490380b2014c9238edd08a6494a134c56304d11646029805908f623ea134c05300b211ec47d805900aa09a4293851d1236240c294890a84d3014c02c847b123624bc13489032732297448989270b2117be2f791b4926f15d499c8572916f508437b48798c36626caf647a58c5e62023bdc6b51ec11afe35c87272a811a9625f86eb0d7a24a22f7cea108a646e2276c2d32a96058a263c4330ef511062b18b2e877364945894327871202e427692d31be20c9a18ec69f1aea162a189c21b06e621e41a9424d88820c4c940824d16da0c74cac888d14ae157ca138b36863b0c741898439049a2db458a89372af61bac2af856b0c8a2cdc940800d14ae14a421e855b098e269c3a487a516c60f2c918431d86264a0412683130bde157c2b58b3716da22343524313893e17bc1268b6d111a2c54abd86eb0abe2cdc35c83130d4a0c741dc8b3724560f2ca9a8b62863b584c9268c172e1a4ba418e46a5801a51ac52b4313849a0c4c5b6888d093e17bc2af8b37164e18bc58a86110dca15a40068a570a5263946b0908316c60d4435283c5253d1a96a9a957a8bdf09342f7888d16d917be126872932b24e4c1d6921686272b2c126c24d06e22b24806824d06e20c4ccab860f2af617bc55d856b0c8a157c55e946d10ea21cc3ef87f10882125423c92812a6a295ca208ac48bab2b1c2ea92968bdf183c1899957049a1a441b8957b06da1104a1788750fbe209494a80af2f6e4d3405483c5057209ac09285d50d7e54d4b1745d5aa6a242226ac62f0862122422c4313849a0dc418986911576403426a8440896318e406084b089ab50bc43a886d10ee1fa4934873329710c4e12683711592093434888952502295a126c4d514662904806946d10da49a45138a41049a62bc51f82d9873a63fa126c021146e157c51f8a410c1e55ec51995ed10ea1f7c1268a31201a4c640578a3b078a54d2126ca41147e110451982d9004228dc37588b72af615ac21c8645201a09343d2822d10f9093630795ed10e61fc451d824d28820c4c5be8a3485b328fc0108a37148255ec16c8a35201a13545fc8a33285e21d43ef85d5250228c22ead319015e28ec1e281c52fad1356010988485b355ec1148441147e008451b8a410abe183c3758bf9146657b4611887314621fc421c864509aa1e94b3c4021944e05cc52082d91462294426586a50baa28d452186e90d8215b456b869d11b217bca2d96eb2b66418c82480211e190b6616c8a4094a329045fc8a3f30c621b49a38a272a264032352ca4109ea28fc51a957b0abe28dc8068441092a507c407942d0fbe1a34b7e8a3b078a1a92525c69d09ce1b4a4eac1230da51ff6519856314811ec640788831876152a242ce3f0f6212121adc1732a264dfc1ad409f813e033a3b2d37f2a251d7607981a68ea7291c05d4701872a2b2208cc697095e1ac416f81188dfb3fec0c490d881d71c040628563165e1d4c3ae80eb070e1bf464e80b30282050ca69972d0ff903ae3ae85630ea62cbc1508561030e03ac5288b491586610c5ae475dab660312380c2a1018a1894abc87010eb356cc0c347538e4e540a3a6d4c72aaa1b042f7451193aa1444a69454f8a7a003228bc5690019141e087813f2e92141a123c2471f950f360fd832b18950b56188963082c70b5486283cd0a2e153c0768163034d0f3616a90c50a2e153c7f5905d032e46b4470919923863d4c1e68dfd02f656bcb5691a9236e0a9c91291590eb20cac3b297432e0647021e6c2d5218a05fc7a982d5218a145c2a78feb11c246648d492250eb21d7c3b283cd027213d416a90c50a2e3fac82e91c30a9e03b4b8181a72382022cba1944f236d0f3616a90c50a2e153c7f5905d032e46b4470919923860cac8ac82a70b6a568c8de83cd223e292cad846898d3a260a28bd05d02ba55dca0780872bea46f452a81791ea63414b1383812332054475280f31bfa035401d81050a2e562c13b817f23525b043ad91c519821d3228bc1791ea63414b138381233205443a9875d0d12145a52ac4512996470c26f8515323d141e28383068d133414be98c7505f64664344911e8a2f05fc8d4446388c6522216ac19f0a2e0b52525c41b081e10548e091b7236611cc28494888a2f470c82e8a6314be14548db84f50a2e516c5388a4b03163a948e0841100a2046c52a81a30af229ac4114a55a3821044082811b14aa14cc5368a6bb17a29ac8de4a71a33208248e24a6d81ce00ec5d74a6b88d2109cb7f4a5f8286)) (q (ReplayFast.packedGroup 6 0x158c11c971b04d609b4ada85b901521d2446e81c711e612545978b551692326463d41c79ed640048f5916b1f9644ba005c069071a071c00583470631002e0348625011a071c1c6808905fa158434f8563030205e409482732f52002c1138749063657e41d792c10db21a1c1f28547078617e43f7992101890b3eab1877706f50a4e240818680d30bf41cb8891072e1efc1c695dd00d204ae200944480d30e5c3df838d2bba231ca5982cf016e00d40c0817d070a0e44343867b04ee01a42b08239093e15d4ac398ff110621fc9968293264a00541de8ca309fe321452391fb1efe46e409591dc877b050c2464293872e189437382b9052610bc1de90350aa50b3e1cb8385072219ec1c695dd00d208ac3df8561118e18943738a5304e60ae410882cf052610bc200857531fe220c43f932d0aa6150427d866e8aa72094463862d0ac2158c1c6862511de61fc4868489165e49b45cf40698ac601a4463856116722d4c58b8b5d038b20b45b2406996ba2c5c48186e3072e231c2b1806915be0b7433d87ad14862ce454a8b6b095e1a5c2c086b51156210a034ca43118e125448185610ac60e340e2849f0aea47ec03491dd05ea3dfc97481790393421480e818921f501a62b08575118e127c24a81c9071a4a942b186e70da20e04a3a924d287640747bf970d115648f4407926d00d107161cb87bf288a10040e29308872f0e5c17e890305fa0e5c2b18b3905fa0e5c4638a43162e2d7434b8433092a1c2c5b287bb2906154cc5b8b288e172d743858b1685fb0e3417e47558afe0f2c96887548e7b1254219862f279a2434407470b918e171624a8611086650ec1e284470fb64d1c93642038406208a089c113030d154e2df8552872f0e5c2b0887b0b8a231c2b1839b0866610c583439b8e7a2c1c4f384af07361c2a39ed843165e27ac3d888ab30f22cc21cbc56110f617141c68625118e18b42b1873d12160e5c540890d0f610e5e3169629072e220c4868b0710c228ba486c8250fbe1844225865701520ae4a99490b885e5114990470ba6221c2a39ec56110f6171446385630e7a1254c218b2e8e7b231c3168563160e12bc5178697273a2a022e2cb0b0b8a089c2b18b2d071a1894463862d0c222d2424a87bd11061f7c41288df30fe0ae4a9980a9252a112422583c5085e54d4a228ba08b8b231c58585c5092a2d222e2c9df0ac62cb4463862d0dc22d24a138b3b0b8a2c744f798ff0862087c441949924ce2d2a2e2c8c70c22277c2b18b2d0c4a18b411c8a37121a24444f782e116fa2d3499d888310fe22143ef88250f661cccafe987f31ee4e0c2e285c7057e2d2c2cf83c508925a8c3a3857b0a621cf243dc5611582158c55e88c7095e243c60c890b0a964cc444288c310f5243e48788c70c5a2df456386ad264e2ae2487c38d0c4a231c31688ef086649b4a38880f15de25bc4558af09217020460c8acf15b61ec4416949915b9147e974851e917b09ac13695b5017202dc1148749011e125c45e4285850a433a481c56116a523ee2b08b1c91e723bc58b48df8796209c3ef951f251e1122463d4612a6e0e3417e8b1316de231c49242fd8e4e0bf246dc1130265235e0ae95f491ab17f438b92da91633b5caa9813d139d22ae21984952931229e169816291230ebc1c2435385c60d4a0b2c11302c90c9e0ab9542804f009c193431d804e0c723a4c0270e9121260138848887b009c21e487d804e29922a0c0270a8119be013866e859b009c1664343804e0d0a429c0271eb510fe013843e8d4f009c3534737804e3ce2351c0270d45072e01381ca8b93009c73d45c1804e384a2dec0271ae916460138cb08a3b009c6af44a9804e355a252c02719bd128e0138d548943009c6a94497804e353a242c0271a411206013885288a7009c2e04401804e34321e6c02710f900d60138034811f009c04743258b9246e2142c8b123b909a690c85792429019e316806684cb634c63f41a78c1a63da03ad50b126d01ce94c870680ab1ae49f640278952009a029c14b0799009e013807500e6014c02a81a71d6106be15d816280af0864615402780ae1bbc39480270e3201d403981a700a601540ef418f85be30f203cc0c1073e100203bc5610ae5015e03c8057125d0166170826480af246c393818f127e09a4039805900ae014c03b862d035e0b6c65388911d3a454c479987f109a49a4c69935f31fe0a144559339114d06be1c6856111e618b448984330f62184402c80530fbe2094225987f01520ae40d74269802e009a0c7c49511e501e6013899d131a1ca438c807900ea01cc0298055034e121203cc495129d009e029805908f623ec013807904d2014c0c78ed3091e24ba0c7c05300b2015448f807500e6063c48b426980b2014c02a8975181625a448f813711ad01e601385bd04d20164029891b00f20c9452e8481091e000c91e939912ba114c481448180b201544b6899d0d825b3c4b0868f1452322c24b860b17de265a192c02700f2016402a85270a3a242a03cc91b00a6016402a891f09ea01e4247800d125648f203cc91b0b7a2664487894a804f09a42c88027064a1204251805300b2015448f84b3131e4f9c40793310fbe21dca5780790996255430d84872bbe649c4ad923c80f3263c27a807500b2014c03c854709422592240c269004e0c942c88481131e) (q (ReplayFast.packedGroup 6 0x71c1df83f3060e151c3d541c784d609b4ae181da8387070c0e3426d844209aa127c5f907f20f94c0480870c0900460088b2f05262f7c1278bea83b725ac43e401180222c1cc4f81da802300445758af5105a2c02008c61100221b9413c826d153e093c555427997ca2f645f984c7143d09b617186e504da2cb45e5869307962ffc4e8426d8dca1844219824f178a285431585bf0755093e32587f31901076e5838a99172e2e1c56c8b9914021a4c17186e30b7e164a023c0690c4a00040c082fd0ac2231c2b1838d0dce2484139858d057206dc0e6859d0c52125c0e381c311e6009ec3f884f265a009c023926d17c9070e03486252eba0bf42b088c70ac60e3447781c3024d071e17e8561118e158c0e341138c4a01a4000812908020604005838d006a1474c618cf2803f07243a484a080030bf431280690ac2231c2b1838d00021ea418c81b7039a044c00f88ef024e070c0e341c98c820fea0e1c49502de509ca8f960910422a8457692692c5105be24a862d165a10cca3887b115c661e44868a0e824f23bc31681c7024e2cb462a8bb8824f1254316942717926334551401f82260e3403480010632073446382fd0ac2158c479801f17ca2f0c5f58bd9283e1254404401f8ac601a42b082fd071a000418c81b7022623cc3d4801f008e2ce2089c069071a000496982fd0ac2158c0898b07024e2a645c38b9102de1ad45cc8b7d16f60a0c9cc85272fcd05be034856302262c1c2b082fd024e2e1c25786e3071a000418c81cd172e1a4c463860d0afe4b4c16e81b70eae211c410933114564f342df8b7b16fa2e62093c113161a01a42b18113160e15841c688c700021ea49698319039a049c16e81b715021a4c306857f0dc21ac415b8ad12c52220c4408885104e21743998a2b0b3216fc266870930de2df45b94127960e2b5454b8b81095e2042089c069071a000418c81cd0f52231c31285610ac6049c316811302de12540e18b2d03922b920e1c8c70ac601a42b08625071a00043d48319039a049c316811302de12540e18a7f154e072621987b1121a0e6a0e1c8c700d215841c6800106320734093862d02261ac49938b4a82df2cbc5ed984315ed044e46381270c5a01a41c680010632070c0db87a9183a18942b0856301522cbc561951f11722084934870c815315fc3168611092a02a459684330f621f7c412855d2fb661fc10b95508153125431686932a3e0f2cb048471104220a43e785bf24d21f84428844930fe02a415c81132a66049428283fd0fce4c32093c2fd0ac62ce41c680690ac20bf40008319039a2d4c0db960916c9044e0168029016e147203fcb2f158601fc3588aa52c122ab203fc8b9261a220c413951f155a20445ed400180d21894c26807f0002073418a81c3071a1b9c38984970982130c05b851d069202dc9bc8186808f627cb0480470a522f2a00fc57f165e2bf45588bd3178e547c34986e50d6e0b8cbc540018ac20bf400f8000804f2cb4a0f8bba803f044c3128563118e01a42b0984d05fa0e3403f81b7039a071c09386d1062a070c005869f05e21b9c24a849b093223bc3638349156e25444a98b970e06009c0b78b990b7e40948c28f87003e051c0ed94c4804f2f841fb86413226009c16695328227158c46380690ac20bf403f81b7039a071c0d58112838f2cbc1498b49086658240e441ab892a09b2089c56105fa00062b9812708a2158c3128069309a1b4403f81cd062a002c17e85610d3e0bc4463838d04721b9c36383490e261c0c0e380010356093c13c81131f0a49648119183003e1d7c3e496d3248509e659782790525093e093862500d2613403f800b071a1b1c0e683150dce1c4c11c856305e21a7c1a481c7000206ac5f083bb0e061b449189237201e488c8ba811309f216ac5e7400180d2070c17e86250dce11942118bfb08be0efc127800114165b7213cc3cb04f22f6a149c8ef172109e61e5843303932facc6a8bcc822701a42b1807f039a0c54312984d0dce1c4c1dd84ab06920e3434f86c70e06049c0e182fd0ac2231c136861103923dd413c941d250a4d1c05488170afa067c089812b075e2b7c2718f6c84f32cb429483cb179107262b182fd04da15840e48b2d0a522cea136cb0711de14a45bf41c982a612ac17e80690ac21a7c17888c70ac60e3411c86e70c2210cca0e9285101e4d1c05487df102e111c2be84d1082e067c06f81132b3604ac2648801075e2b7c27183bf0a6a400c27c920e838f1b9c38186ef1efe47ec80e96b5003d049e2b1862500d26134368807f039a0c540db82fd0ac20bc4463838d04721bbc373849f0ade04fc7bf91fb249a054c0e396b5024d071e2b784d124560eec389413f850622a4477849509122cbcb048b9e80ff0bf43128069309a1584463838d256609e417386d1069201fc113826d04e60b3405b817d0b7a04ac050849f027e0fd42ba92d8827f04fc2b781c880ff01a41a48625071a4b0495982e700fe09e400582fd05e208e41d781eb09c6071c14982cf114622f2167c6ef23d645ac167912e85270bf42b088c70ac60a4c24a8b07092a286c58b8ab9161e4dec585429385fa1584463856315862d745868b4908660e6a0e3c38d0016071c11092ff0525071e034838d256609e41a4813f05fa01fc27182e7001607ac1d7862525821a1c33d8561118e) (ReplayFast.packedGroup 6 0x16042bf85ce84db323c0bc8c511a660414031805d00da01ac2c285830b0215fc04a872d106e173a127c175181908b62c2858103c209dc065802925b908a6076820f2bc237bcaaa96370fba582a10bc14700760134208996e83c700c4b3441db821a2be20e6c69d0d0a1b720e3c0a50ab5070e10f960c835f21d4441849d26a502ae147813707d202aa0d5c611056a51b20b7c39d052904fe24787a50bb21162097c399086a05cc2a886670cb6198433497ac825b00044e4412b8dc61a82093c72909d9044e59c8127022600045b84113962e044c257926d07961a542c7880f101a4cc441387f110ee547c26c82fb117d049e0938b168253265441487e10fea078a093cb390226272408dc1b92c11044e52d8a4d14d220b453a40eb897a0bb42c540c38ac6011a03fc7192349011e59a800100fe011c5988b2d16722cbc58380a9886622ac3d84081985a26e2023c047167201fe4dc872705860b4c0d789ea808f2cbc4dc8b2d0c5a18342bf804711061f7c4128b0700d31254219855d30fe08f42254047a6862a1200fd855073a0d5a005c01f0e4e002a00fcacb1586007c55f8ac9092a186c32386c1008e15a40348abb093e157c3178abd1aca51b443c8875078a1f7c412845712f6175494a987f047a26c2034d281008f2b2424a8ac129822af40078a2728ee010455d88750ada1f7c56b96fd2b660f14b104027897e60fc18e401f95862b2424a801f157a63eca36401f9592157c0078ac12546289a005c01f284a2afc3239437003e15ac560800b1592009c26584b30dc6507c406933114ee2b1443b8c25295e003c3fe40278d72011c005802700d214a455e406995ee247459740278966002c3239437003e15ac01394db129a1fda023c68b0d3250b4565400b803e509434d86b900161b4a00fc647003e603c023955515a6127c03492ad300e1b6a034c0ed0559011e323801f301e2b4c24f807f139e050c0a080290106422406687ca803f007c56381f70c8e50dc35c86e90ae22454023806901021a649438ad3093e1dfc4e7408195c22bcc57d8aff0f762ba2034c915096e1a7436e853d0d0a3e6c60a8a4b2c41011e2b88915008e12dc34e86dd0a7a1a147cd8c15025e588200fc647286e007c03485710742011a034cacb00d22aea03fcad331c101a600f8ac11586121c00089b10c3e2b242b18abd279a12bcb5e880f250a08f4326401f803e191cc078abe808f2af4a608ac0803f1ae43748ad3093e007c34f8abb09ea16a41f49241080e048c5df401f89ea16a424189d5204249041f4801e804f29f453d944714fd007e09b8a788023158c55e400b801a2b22000c625071a01a40008181008e5d74094812d05fa158434f88c70ac61b9c0058227025654cc13982b9059a06dc0e68311003e184403f80270c5a0204a8f80110f9e5ffa040cb2f015205ba013c1cd036e089c08d828301022cb45e08b9d086618bc4868027101e1af4a0e84ab0b390206a8f88df10521fcc3f08c8119262e9203fc38d0ac6231c034869f0ac2189417e8001025a002c0948181008e04aca9982cd044e09cc0db81cd0622007c03f8beb17ca2f0c39e8bb280ff01a4312800103020e34005822704e6073409480470256231c45485630d3e158417e812d2eba54cc16681b70622007c30882b90dce18b409386570d7a213c426859d265a49a425580812c5201fc55e4081a83a2a9a03fc8c7071a158c034869f0ac2189417e8001025a5d7400581290302011c0959533059a089c13981b7039a0c4400f96290b962b0200fcb07003e2a5c5c08b97192a2dda00fc2b90c1a004458b8a810d62019a008c13f0a7e636a005c625071a01a40008181008e5d74094812d00160bf446381eb01d606dc0e6831100221d2401a851d0572044c31681c300fe1af427183af0442007cae1896b014e10bc587857f0c1a030c13a808130da220c38640c3a39e45ac540832d00cd01fe03480eb039a06dc08981c3000204a41c686250302004428e80470ac60f8c188800b03d65d740bc812d05fa158417888c70dce1af427183af0442007c2ce95c3018625ac255807f1152383c75c90df239e45ac9058039009607ecac883c880ff02a403f411380d20004094838d0c4a0604008851d008e00d42b180eb039a0f8cbae812d00160bf427183af0442570c4b583db0506482c5b299651671004603480eb039a06dc000975d03020bf42b08563071a044c00884e3075e085c49082212b860f940d58ad9043e28020d5cdc71c0a0d445758af52c122c02008c113005a01a407581cd0c4a0e340008181008e5d7408d82fd0ac2231c2b186e70022138c1d7801f0b3a127c14184972791004635e86bb0021044e000806901d60c2c0e681b70d3e1b9c0e184c10d7a162a075c625071a01a40008181008e05e417e8561309a1b9c139826b003a08b4089801f0c7603ac24b96350ade1232075c56300d2000409486e7071a1894c26812d030209ac089830702f2231c023801f003a09cc3a4822d2f525d7417e856109c60ebc11080eb07fa06ac96083e483571a7c0e383c281d7127c2b793c90a8e48640d580ea838f101cc6d87ef10d5044e33d86790e2657e2023c2292f39007e034862500025d740948181025a046c00582fd0ac2231c2b1838d0dce100400f8113005a011c10b85fd2582093c00881c3036e))))) (q (q (q (ReplayFast.packedGroup 6 0x47dc8378425009643740c5968b03c63ad206ec8f7009658d4902841121ba014402580d72c2e03667b4803b21ba48140ab80952745012e025850d0db5012e837804b1a761a14ad98f690a1a481428a91f70822014486e815709ea035c08285330996605434f8537100a1a6c90488d304f644b2025cd3b0d0a1a7c3ac95b31ed21434902851523ee104402890dd01ae4ffc904906f020a012c0b182073156516c26598150062180a025d2091ed2012c12d9815040644b206bc0e701be03648ff8e0b2cca3ad206ad70f1d69018e20d80632b2e47fa058d1f512b6013490491f509f205342098c41016246a4209803909c20fac2d485ab0b8611448b3954329da035c75a40b1882600e407082072a85027669d80e701ca03648ff91a91d6a55e412982630bed026e19591e722cd02568e682092411024e02885b32ab647da038cf69036e47349e795b11f5d01b62128509287d01ae0bc8f6880c7104420b91f7076e47d2029c4912b3100fe0ac841f0412597c0a9403d84221212012c025007a347c2138092804b323c01f803d1a3e014c695842902d6323c0128c3101da018c0474025804a065463740638b0616140128c6f191e042c0be8c0d0072013404a872d1a4e038c03181f50e7210746994053804a31bc029810b191d014e693806b195201b46478071004a31bc0cb81951a3634bc618841b1a6e2384683802518de1c640be8c0d01c6014cab68cd480e300ec01c824f18a101b60128c6f00da30c40ca8c8e80db34bc01e8d1f004a31bc27a84f92ab6348a01ec0711a5600f40fe806d18a101c60388d270856024e0359713195100fe01f8ca880e3160c2bf803d082a0f3c2228c0d00d605f4654406d82f201b201ec03d00db32a4035cc8f007f00940c48c6e807b1f1401f806d00d634ac268803d18a101ae04d87c30e8e1f043e2803f004a31bc02680630b0a160c04e8d27300e035407c80ed01e601c46778c31181a01ac10281ff0162024c66a8d07198a08e439582d50206314204ec16b0f9a026c40a85810afe03ec215808f03ea173c699409b883234ca036c7c10ec60094637806d0ffe3142036c7c5007e00f60128c6f009a16142c18175181a323c04a810b0e550096114803d191e04140128d1f00c61604aaa84f500da1f4c2708d230a1e34ac26895c103f901b601e8c8f020a009468f803f0b0a160c3e381fd1a56143c6918051029d00f665495b318a2009468f820d1a56105c26881510f821d8cb6d8c8e804b01b46938025007a32a42bc820d1a5500f6699955509ea057401e8cef00da349c2c185810afe081c20e864f0b9a20d43e88d2f07de1854691402580da349c01e8cef0b0215fc01287d51a66081c20e864f0b9900966998805004a555427a95b318a200ec01e8cef00da349c0748063040e10740a485371a55009601e8cef00c632a4012877103c9009610687c92b663144654803b00da349c01e8cef00c6160c2c08d2b0836026c691802507de341c27a9616813701b46938d2b08361f54ad9809d09ea585c04d8d06813b34ac6288c8f020a546c299409b82a634ca036cbf700da34ac21392dd0a2200c427483dc80db109c01e8cef00c60374654806d013656cc628809d02be341c0128d23076e565c6974025840a03940288411004a4d6498584f50ebe14a40a181012eb100962c185810822009204ed5b3011e03dc0c3409b807600e46288c0d02b603dc047406d83ea022404280dd1952109c01e8cef0b0a160c09d81412b66323c0148101022a13d4628806d0076341c67e8d3319aa107c027809d120a30c404d872a81bb109c01e8cef00c616142c1815d1c1a03ec0fa8c8f2aaa531cad984f50052040408a8c51007601b46838cfd1a66335420f804f013a30c406d809b25f102762c2973d1802348a036c1f51a66314401484f5084e2fdc2c18581083e054c41a88370fa21dd41f781bf1a4633142778596807b096401e404b842a03f201ec06d007a012c27a8ca91a4e34ac2bc841b01ce34ac6548063100614da025c06d1952012c618818b191d012e0258c0d00da32a404e8a6f1a360634647404bac6a01b4be5403d80da32a41168d071a4e10a4699816101ce018c2c285830412107401e8cc50422023c4b580f51862303402580392ba2024c0a48c350e5500f6104803d029258d46478c5115ce06fa036c22d1a0e03746958429090a052c69980ff04223314a69803d0b0215fc036814904be1f5a06ec0f902ba08b46838d2700c616142c0841b04da12ec0478cd503ea08440278d33198a054c01e883510762054038877d113e03740f08c0d186209dcab2426d883605742c18581084234cc69181532e4220d2116cbf702be08541904229ab663142106c8f71a5d03f621380fd32bd07f620b8150837f16142bf82f9037d054e2c0857f0412107c2e741518b0615fc26883d0829f1cb404a817d1819052e10684848293143c691805100c601b4209971680db160c2c084f50a1e348c20983ee80d707f4699406380c632a40a48c6f029e314408781551a0e055c695806d028a2fdc2c185810afe58d4283959f09ea132c2758d232d96347a031c0631a0e05440a58c512b6631ba031cc8f02f231440a38c6f02a634ac082806300ba01ac0a285850b0609b460680f304e620d43be872b013630c4114822d19a909ce699806d00d6) (ReplayFast.packedGroup 6 0x6e40868ac92a2a0b841b7821b30aa613c3db87b5040a209c3c3879f18ae49e49f5824b05fe0c0408484cf0832081c19e873e840b06e430c869504360dbc17087b70f6a209c3c3879f24f24fac12582ff060210641028328834f16fc9ca881f034d08562b08ac084230004104420d8f0a2b02104c5631371080e2b08b5305e2158c08941ff8ac62cb20fec561137907e600089ba83c712bc34c86e324da2474b04880d0d5606e4468885903c5044e0898b6482df2714564816f164907961698c2f02c5078e00089ac83c300bc01483cc81b74f3406d41d78282050c044802f03d616e200ec6472a3a00720e9cf83245e134492841bf9da615e476c41b7801627820d9c631320106560078a368327191c98241918326063473140b1985e502494980b082eb418c756818b219d02060408b3482d7310c54841618d3e0c0c2c5415d864a43020adc3a50b0d056613889fa819f08bc06780ea81fb10cc07e4155919e0d3c9e5409f8c92027a0a9c4a328b10546247814f818203ca0a6c68121f5052e5aa8b0d2c122d220a4c2e5268a1a7c376836506d2577439b860701d61c6c2c541478d8a2d1209cc26713f9036e30784350c5e11ac24787a5315a116422a857b0afa081c06d8413064d04ce11c963082432d3c5b78119147d047642f83e482173c0c82b84d120a504160be8103845609acb07836905da0b94ad283150112589cbf3818709ce04ca080c26921c103fe5b28b531672511c58b40fda6ca4dfca9540fb87ce1dea07cc7b910da4d1c5fe40f78a521abc94e84fd0fee1784c5040f589664c5a079c6c10dd24d3c39192551dbe17b415540eb8aaa0f32074cb8b246a103492240e78722226a071c4c50785037621886e5043e538c31e884081b30144027917a81af19d40d940d58dca2e52013c6eb004d02c61658b4281470e541ad409d8c5e135a04dc6ed065d019623b8064812b1ba43a64093810a2982047c6ed01d501c61d3829080df1b8c0e9406d8dfe1e0a032c0ef00c901ae1d183951459018e33a85a280a70d9417694c6809704ec0a084c3022a19c201ec29926b500ee01d806b00963ffc01e80711d6900f6903817d0076382c0718b8323fd00ee01d8eb5009601c47ff403ba40e00f4902803b0816106cb8791fe8077018c01e806d23ee01bc8ff93ff01da41bc04a845102fa382c049805300c600f490280d91ed2012c7ff808f0206051c01d804d0e7e026c1d881d6812b03b401e804b1ffe03647b48a4f2b0e00b40488e0b01ae024c04d808f83ea02540b4808e8137040c0a3804d2e69024e076990480df00f4902804b1ffe036423495872e1e382c2139815016101b60258fff00da11cc07695af149e5a04705955320de028c03784232e1d01be0258fff01b23da40818147009a34ec8ff80530c861634b868c150996166c07a873e80a700f40258fff01b23da40a391f5302a1114029406380963ffc036906f00c647dc01e920501b23da40258fff042e065404a88e11d69018e03180d9007a037401e920500963ffc06c8f69020614cc20f920880c700f4902804b1ffe03647b48103028e013427a920709f247dc03181210ebe01bcb6a93b501e647fa037c04b1ffe03647b48103028e018c0908763100e00f4902806f0a7101c60ca906e80c700f4902804b1ffe13e48fb84f501b2024cc0a403da40e012c7ff906f007a062486e403da0de00f403180d523fe05ac0258fff01b23da40818147009a065475a96ad2aa64de44708e0b08e6058c8e680e323ee0814ca6403d80c603548ff804b1ffe03647b48103028e0134038816b20de06540cb8eb523de4de447082a702c647348b3893b01d20cac39f8121067e102c01e875e80e3018c06a91ff00960ddc0258fff01b23da486e80e704ee040c0a3804d02421d7c3ad81910f321db48f781a505360a9c0b1916703f262ac24c82c880c7012c7ff806300db027486e406382d6132c06a91ff00963ffc06c8f690206051c01d804d02fa41bc7058195032e038c9038eb523de01b49bc88e123ee058c8e6840f040a01c49ac8063225a1da427a809b027100f60258fff01b23da40a3803b009a47349e7803d02c603a41029359083a482206ac42b20de012c7ff819501aa481a07ac865241103660bc80d881e7118c8fa40d9a1ba41bc02581891ffd02760c4906e8097012c903406b80d64372049d48926aa49acb198be080d7037c04e8e0a809723dc025406381c6047439f91f5099654c2025c04b00c601ac70580e311ae47fa031c0631c1601ae0be804a80c703648e6920502b241bc025815d00d647dc28a806309be58d401881011ed2565c8ff80dd00a611148fa8093012a1cfa06ec4cb2e1a6052035d06f007203648e6920502b2014420880dd0fb24d6439d87470ebe2054b51823900d6132cad98f69302a5abcbe9912d05e2234cb1892090b1e459c2d585ce80d703648e6920502b2104401c805101ba4d643af906f0096566403540dd812a036602580dd01b247ba06ed6270da9036606c8eb5033241ba06cd5770095035e8fa98151445012e025963521ba035c47b93ff20de062c75a9665030d035e025961701ba47dc02590dd01ae47340aa80f3240a018c07a84732ab61fb4ac3963523ea60548ff8e0b01b2017c33f40f581ba47dc079920500c6437402580d70b6658d406c40f381ba)) (q (ReplayFast.packedGroup 6 0x4407b8a370ac628cc2948a2f1036511c4078a3b0fbe004400089a5145e187c2b08a37086628fc24a949681ef158c09084f501fe1c9c479941f2662221407b8b3531a62ce207bd41f268e205c99888850a5215ec24a8b6f0d5e03dc993826507ce18a4bf440ff8ac60484000856101fe011c4dc8129960e2af40518a8481ff0e2c9528563024213d42b08529025223cc07f9447280a2d82094c52907164a942b1812102522c3ca0f880d151a1fe4a6d41298d721a7c48e86931502616c0ce8ab8824313d42b08b2d16162d3ca028b53001a1afa026c051009a140208dc001134904660088a3880eb1aec03a4109895a2cba07ec559087d039e0ad8158819f1c04548406f8872033a024cabb13d20e4c541401fa8b2155c25140178b0218d409540118ac6004439386b90d32000400f804900de052c00b90c70ac2611c07389bc802f005c00f806f029600042b089bd16162cb47048b1c80df012400f800100de27044648b3080df012417086e5002e1a6400887270d7200042bf806f264201dc10d836f0c3206e444d879d0722587441f4077936a26e43dd89b680df1524024834d0d32004439386b90002431cc2383911136078a024c01f0d32004439386b9000201bc02489c1136a24744dc406f80221584393806f02c6000456082c3185d01be000856115820b0c1694049803e0044393807701fa4df41c8804916622d845878ac524da0b0c40789f30f1e52d4422404980221c9c00b801f00ee03f49be83910afe1a5430c8049160e2ae416189e712722a0410c82df05162c148638b090a5201ba024c0110e4e1a6400f85490d72012448e804681fb2c44599811b16bd01de371801f002201dc5838b0f15721a5c25782c313ce2c4c3d38a8080ef1b8c2a4801f00224a1c30f843300920e1c1618047025227cc34b84af151a08645b086310e850126562811b1579007e0088727254a0e1c024801f159101260088727254a0db42b080010d72005c1708049137a01dc863984713760e444524077800227140088727254a01142b089bd250e127c0b98a44809315840248b0711922c2a024c21b05c2004439392a506da03f40088727254a15845a7801f808a1afa00bc0110e4e1ae400082f1137e2c34597861f0ac22d2400b8b5500ea4a945ac8b57070e16043158ac304365e3200bc561169200445868001137e4a1c0dc812918f20e1c0b98ac28023158403b8109024200445868b550372582422040118406048408c862d00ee042400f801700222b1200bc2030232048431680770c26042400b82f103fa220c43f87df104a4cb40248433092a5074c3f844b0cce08f42ae404985e2005c101810900ee046409081fd10fe4cb44778563009262a402341fd870e00049a9934331fe198c330839106c60754540862d0c261b842198495250a1ec412488250aba44a411d987e824304641018b0b0242220c0b7d343151104860848b4b0002335c413951f03fd04665a7807702122d8458981b92c1254da03bc109000215844de89c500022704104800100ee26fa084c203000204244e281fd000226fc05489b482130464c2581190ac60bc4101812128c2184c10a94610c4200042b0804716161254a0281090d7a01d45a686ad26be019c441992d293210bc2188677163901d631080748243080c1788001069a0e74c2a9373110e0b6499d8b1316ce4e7c0b741198ac6080c0908b2f02322a2a03ac0752e1a167a090c54905e2081459a81211521081610180a9160e0464540420385e2044e2b08b530ac62ce4089821716dd078e4da81e31371004600881b92c122ae20a5c5611695042659e8b3b168602a447940c38c661ab499380c280eb16ecb18930880d309745444017802e01d4101401780ea042400080170ac215cc2ba8563008e01a44df89bd138201de41689b480d315840248b550372052a024c3870ac218b43708001009201a45a58b0f086612543d887df104a112cc3f823d048a009441e40698ac218b42bf80771106209c3ef882525e22df45a68069162101de316870f26be14ea00bc1090c5a081400b88830e1e29da00bc10900ea01dc1028ac5000226c44138b7912122df400b4205841a1584102420da6e6221c16c4205873a0004c2a820d02e61994a8989b480eb04241788001040a08b4114822f00ea092c99d887f0f66158c55e9855137101d634c90450c824c242bb963104a201d2117c229040a042400082f1049e08bc12590450c824c242bb963104a31424b9f422f849e08a411682050d32000437385810d5a4cec440887f0f6601dc28582dd045d093e03b82f100024c24114822d040a042434c807504961604356933b110221fc3d9824f05c20b7c53b424f800208be664822e80eb58c45cd825100e9092e3168001158e007c4e1422f8ac20832114c561000227241028229159908b6102800111862724566856104532d4c464995a840b188408482f10d3200042b083870ac6030c2ba8217040a0e441d283632ede4a2cbc2867702b1085e5ae8b170b8a2d4a102c561018663fc43f932d040a2c349368b48840b63fc43f932d11062094316856101861884000820524da1254c3f8c2f293210bc33b4205961621845404109821a042400082f1138a2dbc564951530aa4dcc443933b16ce4114314870c821300044e2892d16de2d842bf86950c32) (q (ReplayFast.packedGroup 6 0x4100421180021c42107c0012af508360008778841300044464205800220e2101c001281107fe000939283fb00045f441f9800224c20f4c001138d078e0008b148397000449a41c780022a4a0e2c001144106c600089f8834f00045f6419d80022da20c4c001159505ee0008baa82d300045934165800228320adc00116e105660008b6c829700041c7414580022902096c0010ac9048600086268237000450e40e380022cda049c00113d227b44fc89f7184627aa016c6cd0dd6024c342811b01c61b4409680ff182e1c6438a85550e26155c6418d4306c2048495681df17aa034401682af2cd2083cbaa9402825b0004049856b0e51024e08d80e30dd61b1c366812d06ba0d7c21e87130bbe19b41c18559028a052c00086c70d9a19141a08d430b1a637ca4e862701260bba0a5d96d01c50516375811b01c61b340088145091a1b1ccb69527190603420a2c17f01c504b6429811a8257608452341299bba36e40c48dc88237000436686c70dd61b44071855f02ca0e3c11c8c831a86046c09484bf0e5e04b48f496fb069651444c983dd1e5e07a40fa817f030a155409581c10c2e0f541d4834104ee326c3b0879b0e720acc327939b160504b60008169028a02243758129097e1cbc36686c70236038c6a186d10abe05941c7823902560eb41d4871904ee0d0424683d5293a326c19b82a72d125b740f481c1085a081cac387670ec21e6a095c555018904a60008c830dd61c4c9d3812902d2057c09581df018a2f54394412b875a63c438c837882530004071838f0d9a1b1c6a1855f0dd61c4c0948cf9274e320c33596fb28a204ac000855b02fe0614096822704de1ca438c843a825b0ea44e9412b8bf610e422793f330e605ec1d481de8253046c1ee412188da514a089c2ed0069038e00086cd0dd603fc071824d02261c643428c83255a13ca089c6cd0d8e038c08986d11906157c956800106821bac0b2824d11963d94597411b8dd613142db41138abe038c37586c71a860f749ba811c81c7000407187290e6e577438c955711d9038e0008d431906046c3668729255a1cdcaee97970e32155c2b4856b30be0d9caab80350bea06c42d097b1080e038cba7811282370004a7792650e321ca208cc41d083e2302089c7370aaa1bac2af8111030d03fe000872881ef000415080c52b66061cb56979501ee3234394921e81ef0a8406295b3030e5d04c6240d3827a034c25f81c6818700045ad40a980022d4203bd8ed28ca148a03ac3e70a4101a6c318875104a1fa4307848f2c464ac4333897880af00043d7404780022d1200bc431096100460af866a800300040088017138900460088047002e046a023c0570e4e011a02bc04700ae509434f80170716003c47a80690002158403b89bc80d3011c02b86c1002e15844918b2e80af005c07b81f8808f005c1088047002e00042b089bf137a26d44e28001015220b44e04047825a005e00b85610ac62cb40238128802f005c2b08b4f002e015cc2580f70002158403a8c2f16762c2c56084950dca086c03480ff163a174421880c316962d4ca4c88830f7901a624a8561218e2d4c08988830fbe2df45a681a7169650ec1e28449048a01a2089c561218e1ef45a94075802e015cc2580f70ac201d44748b3b1582431c5a9862d30fe213493487bc80eb005c02b984b0ac203fc03a8b0a81ff15843178b1c80eb127c2b088970c26000408982d311f610c40088ac1146e086c1c5807501fe052c39392a48227158458e85610226086c56041138862158444b8613018603fe2b08ac116a61b9403387a50cc20cc2061c4310c261584005872700221b943aa8a3702961884c2640758c3e122467d8c1080af005c07b856100222cec2e48a36802f04ac07f801700ea015c08c86bd152a072c0518acc80af030c00b869f025610cc25780f70e4e1ae4c2686210a9624744078a8d167e1c9cc2685ed286e044c05180568227180435f40c3802e030c08987270339044e00b812b01fe01d434f84cb0226046607b8b46818704ac07f801700ea03dc0618b47025603fc00b80c300ea1a7c2658113822607145b741138c4261aa061c6bb0d3e1c9cc26937d0c42247454683a90146002a03ac0f700ea044c257941d266222144928c7f0d76030a089c4af283a4cc4442882d26862a32061cb4307221c1435183fe80eb12bca0e9331110a1a7c265862101524d7c6098b66802f004407f801702562494265856100ea28ec05481210186289203ac4af283a20343f8880f0fbe1a4c41683cb2c125f4411f88c50899005e07f812b01ee005c0088a35022628ec3dd90c71461005e095861f01ee044c0088a350022188426580750e4e431c51e840514620e1c00b821b144d03fe08c812b01ee0e2c59e8b5902b21c9c95280ff16a90566545838b16b210cc257856116ba18b43588159158602cc405815b2ea2220cb14415b8b022df45ab41598d7a16441c8927c8257056458b812b095e607c55c41598256004407b8b090e4e431c5178ab9160a4c841c593cd254a2c4c9988b0f0c5e615a095c0f7161200442e48a2e80af187c5638057036d04865b38075800201d207fd26d101e1f7c1e588672c1103de2b080f716922c342198b5901fe63545ae40ff81ee04641c58b59001e2cbc58686990ac22d2435c8727123a4a945aa40f78ac2) (ReplayFast.packedGroup 6 0x35cc2f8402b847608ba00ac009002a554c027889d001200548259429027a013c857889d00a245e4287918322fa15e402790af001200546748deb113a02f4069818d009e339402e88a1039623e410e89110c7a10d4074401580122274083804f215e00ac00a916c8057013c00495871bd60a6c8aa802b009e4d2413b8ce519ce001402f893d119a23e4b06863929fe08f4441979f11e100ae027829b22aa0024ac38deb0056412c027827700be347411c82450486458c88688e30396052c2af82f1061a0c5c480915d1e7e1a3c2f595da8057013c0154107847e293a015c06b209500560c6904a8013013c00480152095002644e8009054e00aa00ac015045201ae47181731221002600a80510012483c840806b2e0a3232035c051113a55541254009802a2274233800902825554a69808b01124afcae480c8801311bc233889d2b6600540049705293e143c9558107005e0454a7b9637063e0324087817f00d641d48f68f6d235647448988241176901ae44e95b302aa01ac457410f809e014456385b111d5041e233889d0a1e5c1400a94c7019332340808918802b227400a80c90462041c153823506d60bb4c34803507f240d2083c01504621924064889d009e01448bc8467020e08d41b582ed109261a2083c01504621bb4028804f22f217fc305945707224d2446681cb116a24f4065c69114b1005600a889d005605fc083402b821e032c015802903e62df40a1410f810a020c6604107913a0924b56801506be1bb4027805122f2412c6f5847508ce11bc2ff81a5010a020c07791550702013c825889d0012457409d802f021e3cfc08381912219041e37681070f52073a0d2c04f22fa42bc44e96ad1bd601448bc800500b6017406580292b3e460c2bc96d122aa069410e876d04864e6c886970922ea166c60a4249913a013c124824d22da412c0c690ae849b0054126824f04a2119c1ef892c84a30054126824f08ce227493995252c621fec45a8251031a060c9e5425188c224b2127c6ed01de1aa4168424d913a0144840920f0492092e0c690f2849303b4065823f8052531a11dc2a72f29005611d889d01ee0054b568758802b22740279349054e56cc9ab8f3f22c622d400a82f522b908eeabb889c846700a4065422f91c60e7449e422d80b601740308ddd21824f5c2ca90a484532274940816799ba63ba032c06502cd089e0718047280a030a109cb4307d22c920fbc373138907d61d3951900c6060cbcb4177869605da0f0d45302ed05261bf8148820b63e408241d387ae167a0dac4dd31d906b6996873131924f9a0d4c021146d066630883c68323090c5da40a58056029408381ce831f30cca1741618eca218a0afc7e30f1218c40abc0c125ed04ae34886b7031d04a699687310e9504761cc8ac8803b00740924119af363c5a088c4f1032240bc2788191033239da07ec0e317f22cd44f58069163103ae366868481d3086465798a681b304e4aaa819a8177266c845409181220daa00ad5b304621bb413b8c831176350cb0b945b0702057c3fd80110d9e13d435e803100520bb4341836903ea07dc109869d0d3605fc1f094590176145407e82b10c9256e407480d902c63cbc00a80eb0222055c1f895430af2074a088d0a9216643dc8859479035103f606681210cf903ae92e918718ca2d9a05dc2312762100c32482b12e7a26ac91c8b2e8157077431b80aa81731b6401686d2816b538c0db40a78406229a048c231295901be007812c805b03fc0538555005a1bac037855f022202d41c48187016e02e436680910e322f540ef40a780de02d401683470dd61b1c36686d101fe03f40f0975d071202ec3b780eb0d0e031438b80a702320c4412b818682330e24c3392b2814f1bac38b968904aa029c963975e81d71b1c01680fd0ab502ee26d84fb182d01be2af806f017657fc07f40bb8d9a1b1c016806f01221bac2aa8111016a05840c3957901fe1c642b5875281231bac342406f81220614016830d02561b1c07e855b0d9a03fc05d89a7093e1694c10806f075102ee01680ff01220614186830f0256046436686c70dd61704336876f01fa02d41a386d10176048406286f1091902ee3a786170b1e1684bc185a50bda0f0408e98c5010e102c16d876102ba0f5419b8780812300b409586cd0d8e1bac2e0866d0ede10f407e855b016a0d1c1a481ad030e0c440628129091a0f5405d83a90de254fc152875104ee06d40e0812101d609142d28091271a0cdc163406f893e048403741adaaf21232095c37f0e6d046636686c7005a1bac2e0866d0ede02d41008119030a02ea08cc02d04021b3436386eb0b8219b43b780fd016a0d1c1a486d1018a04a424683d50de200e43a88121113a07042c780e1040e02ec187830d0c2e5e0c2d29065066e04642e940bb8dfa41b205ac6c7005a03f405d86cd0d8e00b41a480330dd600ac18e802f0cd615540bc937911c226440bf95dd06860b5c0d68227130a02d41d640bb805a0d243ae88e1132205fc0bc812b014e02ea095c09b0aaa1cda053c3ad07521c641e68233014d02ee375802d06921b3433586c7017604ac07f42278dd600b41a486cd0cd61b1c1c894f5191a60843a940b18c6e1ad41444001800202c20a3c001028d049e0008126842f000412641d180020742010c0010041085600083228403)))) (q (q (ReplayFast.packedGroup 6 0x9dc01082d3137e008c04d8a38804708640178a8b0186001c1c8827705be0dd40118045014a2d5c36d991d2f0d02968c580b081371ae430485030f2d0236010800d009e0b144e589aa810b085c0d440618c2206ca02fc67b01ad01761d3819280a325240f4402180a22cd40308ac900ba04c4010837f0076129404d405d82b228fc34880611592017c5b7808510da4d1c43a882f0fd201745ac8a9100421a740869349162627dc94994e3283a2d0c59284ab0cb22df41f3877b16cd021601086f502b1018602e834d0042056454880cf05c6342a010c05d00a20564030834d02e60dc459a81f700421a9c5b094cf162501860308ac900a21ae459a8b59152202144fb808d0fca20ac0528b431626538c5928b7d0ada2d9c07d8744814b02343fb87a1152227dc1cf8051166a017425986b7026e536c280852707ce1a74baa816b0669023602e83b902b102161b6979680c32dbc02fca9100ba056440e930f162501765a7855f00a22cd202dc4ad2c3d01561d38383185d01460ac805b00aa0564347805116de545454886b12aba543a028c0511686015456481590d1e01744e285eb152101765ac81590d1e12fc2b48b13285e21d43ef861b0d82132c9408b25148e127caef948709a206842938f7f2582147a02ac05513ee01445a181590d1e017459296c516de4a0414e8b4e80bb01544fb8051168605645ac868f162650bc43a886d10ee1fa4934873329721af41608b6e80ab056402a805b969e5304589405580a22d0c02a9281164901565ac81590d1e18f40608b13283650ba028cb5902b21a3c589942f10e61fe42918a90808705cc021837105c2176c2ec835926fe5dda027c383020901260288ce0807b068c1e4401dab0e0074077812480671ae4a2a40298b6a273a00ac29b2d59001e00380150d721c843228b1b000e00545a18007002a1ae44f289ed000e005435c87210c8a279459e848f005200ae06088b080531c8432296a913ca50a4afa8138800f013c01e80070d7227949be8ce1005207741cf9170805300f401483e90d721c843228a828053013c35c89e526fa338402d803d0052001c00a87210c8a540c015803322f649140ee852900922a6a019c6b913ca001c00a87210c8a00ca015c48f005616fc02a8a8d03ba311a02dc04f0d7227949be8ce1007a00a400380150e4219140198049164a0fa4922917b0a52077454e4033a6fa59fc20484070066023411081ef04f90146a68849303e1013e0279503002a0034086404f8d721c843228007007a0054006937d024604741099210807b4df400a803d001a2d9a01ec03d00931ae462e403d80521ae4390864526fa00de0ce8b671646308c5994029a6fa2d5c00380150d721c843228029034e05ec00683e9006e492c02a85bf03f900de00a81a7001a1ae439086450bda27949be967f0812101c01981d30db65dfc0fe85bf006d00a600a86b90e4219149be803d00522cbc34e89d5163e127c1f48a47248100f64a380150d721c84322803d07d2012400685bf00aa1b4c5c4868b26c20ed2024c6b90e42191400a803d000e540c02786d300921a74084404f87d24df409192110732076a024c6b30d7201543698be70d3e261c53382df155d00f65d4800d0b7e01545d340298d721c8432295030dd22c7c34786df10e231f44158731295e22b4c3182dd17ba2f9c2aa8928800f005435c87210c8a27949be8029001a001c50c8a0507d200f443888310fd60ed44ff403d8b7e015450b4007802a00a400686b913ca4df4003803d005616fc02a86d302361a746118a10807b07146118c5d142500ae247854d18ee21c2003c6b913ca001c4f080150052003439086450c524df43748a090056276434f89d50dae01243b7921b242100ae006802b0d6616040b2860f0d721ba48278bad10ea12b44178a030b5a1a744c184f6805716fc02a8a06800f00a435c87210c8a279413a86b9002a1c8432285fd13ca0dacc3480d92aa6001a014c6b90a49005600a86b913ca1c8432281ed2aa6066a00ad5030dd20734c09812c801302a40b48189025e06c2003d429052d001600480152652005415382a904ee016c0038527001200f4ac3889d000a017c02895b3088600a49078d4723a246ac7088f6d0a261464c3d804f23da44c4105845d08fa02949fc8a4f020211844c44029913a56cc00a82a70552001c004803d0052531c09d808b0112020c066816d2b921b0c015805d2dfe05342bc891880bb0054154827700b6002401e9587113a01448798cb9045a144c22e80a480532274ad98015054e0a8c13b805b000e149c004803d2b0e0014018802f0052045408b80cd149e0dac04280f103de0534ae486c3016605742bc82852a46377411689b3063a04ca02dc0070a4e0054004889d28b64ca40178029022a0a8c1539637019a293c1b595c901e20322027c05b00ba01841218cb6800f001c00a8009007a561c44e800500be01449948277009e64848df8e290176194c8a140bb913a0024028805f000a0054ac3803d000e4ca413b804f324246fc714963104725832027d1b51c3e583411c82432c6244ea003c015001200f4ac3889d00a21a7cad9932904ee0a9c0038d5b0a22490a003c69f05e22274002805f324246fc7c28e2930f6480405d804f05d20c2418194c7045a450c12180068177555405d404f8a1e) (ReplayFast.packedGroup 6 0xf641e289eb13ce577c02d9118800b555c4d194f513ae06c41ba836303aa27cc0dc9043224a06340cb909d00a63f0a001c00504ee551c16987bf0276001cc7c838300421ae4376975d28b249cc1e98719091a19d400a81872fce000c46d4005803a09dc0278021000a0aec01189bd003a008413b8b8f033e00bc40c857d092a333a017c203324a333a011c007003a008400282bb005a589c011871902fe1cda011c9af04ee1ae411a9821051a07acaa989b72aaa01e200ec005000e1ae400e8719004600bc01880370dda1cdc1b4812d0d3a12a42c540378042011413b820305761ae4667803731e219cc05c403786da1bb402a805111b222644dc4031870608ac1b4802f8046001400e80070e2e1c6413b82eb06ba0bb4200803102065ab40174031800e1c5c17582ed08021c6434398ef06ba0b9401082bb04ee080c4d289bd0d2200bcb5681872b66080c0108ccf025a50b456b82ca805f1234a7d847e80470084002801d000e1c6415d8277005e0b941ae87370062008c10189b7134a51dc4de402385da1bb408196ad091a008c27d4031804200140038719057609dc4df8b1f02060304b56849f01423b4a017c021000e001415d801d006209dc01797630e3251644db80c1091e127c7694031a8b226fa017c02f0dda236401082bb04ee516410189b71372183c06095ed10ea1fa426a8cce805f0db401082bb04ee1ae40179459040626dc01889bb0bbe308c4dc402f870626fa00ec01d10a61ae400e87252d92008400282bb000e09dc0178b8f040626f44db860f00d21974348960331160db446a402f803a0e0c07b401d805e001400386ed01d6007401b955700420aec13b8b8f040626f4ad994eb18725c144d29477136d00dec2f85690285007600387150d7200dcc10856924e6008415d82770d7226dc4dd81d7003900de1b68021057609dc35c86ed07062e3c101888b111e26f436f88e7025221b43f28819109e4d1c06d89b70ada26ec259884b0bca549424189af134a1a2cb0f40318042080c4de89bb184e26da017c1df04ee03142da8021000a0aeca929273052e2e3c10189a5135e123c36f869105be26dc2b584730ada26f4baa89bb0a8a270a011c6cb0a21001600382770dda00dc38c8717000a589c0119555298e0254a07957711ae00c401784c30be61a7404381eb0a365ec420181d108fd008e002817f000e008c01b800504ee1c64027801380fe589c0bc817d002657740e78fe71e9e45546fc82472235001600380370e32070400380370e32008c13b86ed004256cc03196ad0092061c27a835d008a0e0c46c80750ece02042898bfb0e261d840ae8c9b094e465403e800507e246fa03ac04911b201d4040d613025901d693585f080c71ae437680630d3a023c008811e80c756cc00380370e321ae4376802100ea0d740228081010605740318b2f0be249ac0858089023242fa044c18b1d41020e0418513093e63bc0964083a56e4ec2040c2770282050c0458089006200bc0f596dd256e018e23d806280eb001c01b87190e6e04b2031c15d0bde2c7a01bc037022200dc13b81bd00970124b82809101a219d4041804a809305040a18083046500de13b803701da05fcc8c4037860a05fc02940238042003c0a4812c803b270c05589ae800f008c9c0949b003a001c58f8b57151602ac59e400784ee1ae4011949b000e0074024938107221bb40108063006e2a1c54783e9011a116c4d7403793522d0401b868926a1018e54189a91645007600386b900461c7c2f69381072200842c4801d013a029404081dd00ea1decbad83e7206a018c060816916424fbc352975d0135018e0108631050e1e2c3c887350e621fac42b813f00c502965418795029d0276a4d81511645020615d80070b121ae438f85ed27020e440ee80750b5e5d6c32780810182150c9f78b2081034e0407940758c6220ac41888330e621fac39a815700c705a4c768b188057123c22c401d800e1ae4011871f0bfa17b4a4d9381072209dc0108b1f16ae2a2c06081dd00561e345c78383003a4b3c24f80a11d2500ae64c945727dd008e01182770d721bb4010802b00c60b4c03a800d014e07940b182bb057e0af4165888f135e04dc03b80810d3a260c7d2902702e214b4295873f14963bfa03ac00707220084a12809b02d207a404e845b0a9e073403a409b84ee0b4c010860f03ca058c483848f035a1f94a6c40638056001c011871d072209dc010975d00c6509404d809d17f2618c43693470162029407e40b184ee2c740af81d90ee653e45a640a5a84649b4582409d815205a4c7580e28137509437686dd039a320c95682f280c7008400680630572026c140945881375d740108c832c2e0d04956829e80c709dc031402bb06215ac015406382c60f4c36d402b84ee008424f80a100c600ac54140638042028424f827700c62c6c09b932b26e222c2031c0210142127c13b802a804709dc0108023171e018cc18856b163e028424f802a80c72a2cbae8a3905be1ae45a4945900c62c32011c277004628e4bae88a6804709dc4538a8b05be008c13b86b900425164586809b1692018e0529425163e030498e809d165e0f14525854f00c502960038391001a2cf4140941f06721e8c406409b95160084c18856b0a2e050c59e849f01420a0409b83d31fc5008e3df80070e3a)) (q (ReplayFast.packedGroup 6 0x56a014c6bd000e056c01480a90186008c1048611005e002401580e2805f0e4493981fe8057001c0ad82390c5a07e40e598ff270a557c1be88830a4e107c29881a3104a02e432b86750d3e0d14a2c8145042e01640c44029805200240714029800e056c10a800702b61e4c01140078e0a001a008c55f00210026004801f81fe0e82004c0010011001e000800680331ac454340138c6221dc399886d268e21d441287df0c1e152424a9017277a5f74030987f313215f4328806b2d4a0af44594005801e004c00c820f11ce00145138a7702562afa009c00f0032052c107802907520014b8280128033000400c8127003b21a4011401980020ebc07f838315be008c01a867b00be007c434801901ce45c40e498b88033000407f85490aea039c97a4013944e1a444f08069157500160b980048007000c51b4007800e056a008c047283e02a2003c0c30312001c2af80070012003400892b7093e05042b581470026408a008c6b9000e00cc004801907524b0c00898110ad659040e3802d02ce0a9c4f1401980320034009921280330e540e34011800e00cc004800d038e006438c8047026e4074aaa84430021006600692510027011c29480e28023421487d818b037d001e0548009008e071c0118011036e12cc21986110d6e030c24a941f1852203c4069347250a1f7c9d087f9102e00e406f8447009a15ec20b852d05c61adc1ca94a701ea229419981fb05ee001a008c023283e204c9b9820502e60622004c01d093e004c008801900461844004982d005a15a48ee401d80220ea4b824011803a4a040378019003a15b4940802b04120042015c02b0e8a04b2008d2810ada509437491dd0d9a0042015d57306822fec0ba401d804600742b481690862004c005861101524d9440787df0fd2111c1da83c507ce04b425b854f2c4256cc245401d80260064a1a849f0dd24774366802d0023004456b812c803300640198569003a127c0e580c3038e157c071801b042e05148fd833b067a01140c2818302fe12e49268e2321f6421429781a3042100769408019804600640c48b7d018602a400e819c803300ac01186110012004c1c880230c2209dc00581cb03f205a405481c7086218bc9b2817301460b8c407881302c21f7c3f4882504460894bed8447076a02fc05689b307661d1c32a8019290a04d425a874080571b0401186112e0a004c24f818902d2030c01584310362191cc1180a926ca00744078457033900ae1cc8d3f01b9008e0f1803b1572008c5858173007a0054002c0050041008e01e855f150200ec55c8a2f004200dc58b8b0700862c2c586904f10da4a6c43a87e905c21a4400a860f072a4db4017948b0bc617a458484bf31e22c14011818b005500f6010800f160e00dc58b803d16162a04586807700362c2201ec0210c1e00ec55c81732a5100ee01b8001162d00de010803707462a0201bc037160e003c0f1860f145e032c5404037836a078a01ac23711c900ce01a8673006500d6c788a468067008433c84bf001a02e2018cb2f092a2c1a017c6b70dbe12b429187f70e62175c42d402981fe00ea011c60f091e21ba00ec62b0b0205cc3088433092a4ef440787df104a1574ba897db30fe194410f82250b8e583200ac3710109004e0b4848903c5001e01e93a2800b03e4473400396a62b0499e8a8880030014003800313ce27bc0d8801300020884aa382d3004263e4ae189f1092a6494c4c87bf1032149c09d857d09a61c6401480c680270004002801505a500161d38005070600041d3802300261a1cbc84013800e4d242b8800124c200841d38005008a1ae4376860928a2004c00e81210cee027c21b9519003f0bac089401d8d721bb44948b9b00e1004e03297ed0241001e00086b90042001c1d3934908a6001428b826102421a6c05c40078006004c000815305a500060038001000627c400e8383003e1cdc2af98290ad6024a00ec0030002001c4d180130042000c00389f10362279c000814913ae1a44c3188730ff227742af84a313d6169c29189f30d4a27b2009c9f10ad615a42af8092800f000435c8021074e191c9e8934900f6114cbcb9273046a00b428b812100da2e6c52440018d721bb40108001074e191c9a4823100ba01ec0028045070604b4036951903ea0bac52480070ae2556c33e94a30241001e0008647074e01ec002838300da1ae401080452a320bac52481e7025a023c0fa817f269201745c197d904621bb4b628177148e022c14b820d04fe528a000c003025a001c000802102c6003c00e8719005e00c40bf801280631c640e0402f8d721a74047945b023d0076002817f0039001e1c18021000604b401780050e3200c4b07800f000e15b44f781b113ce27b44ed942c800f001c01040318f7e1bb40be96ad1d6207340a1402f87061efc1158103009e02dc0c096ad094a0da4aee848d0cea61a4651803525ba5392000c021185e333c5c7820313ba268c24a98992856530429389eb001e622c020869106ea0b7ca3b887510da273400089e90fbe1874255898b13e9008e16980052fb2078433a9790803b06f40258110802b0e0c002400793d206c44f889d728ee27ba002c36300060084bcb94f52aae0d9c01983650bea08dc33a82ed006a27c44d189d713ba06c436f927f06ea21d443687df000a184c34880250b3e) (q (ReplayFast.packedGroup 5 0x8c003800d16ba2ca459c843900322d1c25f85670ab50066c7688770e661254946400d8022157c00c8b19250200442af8019163219142b598c507222af447e8901165e00cc01180070c1e2cac0068bf91466085c17086f90ed6257c45b886f0626178c427852d0a56068c0c7834530fd00362af801100322c64006856b270200b436440198022008c2af8019042e009455d8011163e127c003860f2bda00cc00d8b1b001a00a42948d60804b001c30795ed10ea1f7c34f80330c8a15ac23c86b9270200b401285f9004d009635c802a8033008c00386fb10ee1ccc019801100322b0c55d928d25022afa00cc6b9003200bc24f401980221ae401180070c1e00cc37d88750fbe5f54436929b104a00642f285dd1ad6179c012844b09ca19440168391008a038468798211ac223e401f401980221ae401180070df600641c89821051a00a200cc0110d72008c00c802fb02200b4c7892810ce600ae00686d88033001c37d8033003200a643980070d1e2c6c25680d51505006600386fb10da4a6c43a88250fbe183c00d9829146210bc4cf86f90ed657ec22585e309ca194400bc2071a390046004855f0046114424f8017091210c431780070c1e4c64af688750fbe2094057844b269a0f14008800101fe2d946b5897b047a54d44e44011802e001c0d5860f2bda21d4412934d040e1f7c05783c5091210c4225931900322d745aa8ac30d721a6ca9a80110172080402280248033001c0d5860f2bda21d4412934d040e1f7c05784890862112c0cc87e92632308c00c8011016a2b3200cc2070c5e16042e788350fa21384a394017886218bc003860f0dbe2cbc59c8001157a005c0c7846b0cb61a345fc884d107e2cc410d92c11371005e55e80070c1e006443a8825002e4d3200cd42f18b61bdc5fc8b312582015a00bc207091210c4003860f0fbe02bc2258419002215fc2c0858307a25fc43e64011886218bc30786df2ea225ec04c81c28013008c003860f0e0a18b407f800908a210c4244849f1ad606bc3ef882512f6005c225934d11fe025c11e98888013001c316855f0046183c0048b2f120223f40188b1925022cac98d88950d5e31ac44188810cbe1a44033807301ca20949d095fd150a22241d183328013008c003946d10da49a4004928126862a0a004c023000e51b443692690c5a634c00c8706800f001c0ad8009008e634c43f932d004600441134009805600a40f4800702b618b40e3870f10fe1ecc01780a90c7e0624003815b0012038c43085c9028900be003815b0c5a071c38788830186001c07f88850e661fa494080230412127c0b484d5187e4222015c007042a) (ReplayFast.packedGroup 4 0x42001c0118003000200340078009000a002c00a8a3902e61a44a7e886d268e4a6c1aa83951515002e002800300022b0a002c023000e0024006800f00060004008800b036e289c00280410472004a008c00700460024006800f0006000400a88e710da4d1ca89400980122d240018007001200340ca8691001e00045608855004606ec544942f10da4a6c43a88250fbe125430783950bd60d4ca6b85e30bd261fc0c780170895000e003801900060044004802310d22cb40ca89bd24fe21b4934816e8033008c0048b5300222ce400189c9000e003c521927f10da4d1ca0f801f168d000e001800916a6004459c8019001e001c566801514861a4430786f310da4d1c94d8bfd1599000e00c8009000e006c001801d000d006e00380110012008c00788691659006600880090046001c00c800f165a21a459c40198032006c5b2857f00222ce434e802300122d4c0038a4307da2a5416f8025168e14f407f909e804b1b7c25986b728be507a00dc0070012008c00d869110d228da00dc0070012008c44988691511006600d80ff0031006e33d94588033188c9f74011899600360968009800e157c0048011001a00045ae8b2916724a045a380771529003600880090abe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35932 : (runProg 6 (evenMask 217) (s35932,get4 s35932 0) p35932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h77 h78 h91 h96 h102 h110 h112 h116 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35932 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3726,Z7259,(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z5257 u102 102),(R Z7760 u47 47),(R u4 Z984 4)⟩,⟨Z1813,(R Z5966 u77 77),Z1813,Z1813⟩,⟨(R u117 Z2748 117),(R Z6837 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z167 68),Z3883,(R (R Z7380 u47 47) u77 77),(R u68 Z167 68)⟩,⟨Z1136,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1136,Z1136⟩,⟨Z2028,(R Z6224 u47 47),Z2028,Z2028⟩,⟨(R u121 Z2941 121),(R Z6943 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R (R Z4431 u32 32) u96 96),(R Z7480 u47 47),Z387⟩,⟨Z1313,Z5576,Z1313,Z1313⟩,⟨(R Z2215 u47 47),(R Z6486 u116 116),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u110 Z3204 110),(R Z7053 u77 77),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4651 u112 112),(R Z7622 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1533,(R Z5681 u102 102),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6714,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3503,(R Z7161 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3775,(R Z7282 u64 64),(R u65 Z24 65)⟩,⟨(R u53 Z1039 53),Z5305,(R (R Z7796 u64 64) u116 116),(R u53 Z1039 53)⟩,⟨(R u68 Z1848 68),Z6030,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),Z6869,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4203 u32 32) u96 96),Z7403,(R u65 Z208 65)⟩,⟨Z1166,(R Z5473 u91 91),Z1166,Z1166⟩,⟨(R (R Z2078 u102 102) u112 112),Z6294,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2977 121),(R Z6979 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4447 u32 32) u96 96),Z7516,(R Z462 u14 14)⟩,⟨Z1339,(R (R Z5602 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2239,Z6538,Z2239,Z2239⟩,⟨Z3259,Z7075,Z3259,Z3259⟩⟩,⟨⟨(R u15 Z765 15),Z4732,Z7646,(R u15 Z765 15)⟩,⟨Z1571,Z5726,Z1571,Z1571⟩,⟨(R Z2608 u116 116),Z6741,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3574,(R (R Z7185 u47 47) u77 77),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3803,(R Z7309 u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R (R Z5350 u32 32) u96 96),(R Z7822 u64 64),Z1087⟩,⟨(R Z1919 u102 102),(R Z6098 u64 64),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2844 117),(R Z6898 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4291,(R Z7431 u47 47),(R u15 Z301 15)⟩,⟨Z1195,(R (R Z5513 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z6354,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),Z7010,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4476 u102 102),(R Z7556 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1418 u60 60),(R (R Z5620 u32 32) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2278 124),Z6578,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3357,(R Z7105 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z890,(R (R Z5121 u32 32) u96 96),(R Z7681 u64 64),Z890⟩,⟨(R u65 Z1703 65),(R Z5773 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R Z6766 u77 77),Z2669,Z2669⟩,⟨Z3613,Z7204,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3840,(R Z7347 u77 77),(R u4 Z147 4)⟩,⟨Z1117,Z5391,Z1117,Z1117⟩,⟨Z2007,(R Z6164 u116 116),Z2007,Z2007⟩,⟨(R u57 Z2920 57),(R Z6918 u77 77),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4370 u32 32) u96 96),(R Z7458 u47 47),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5540,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2167 110),Z6426,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7036 u64 64) u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4576 u120 120),(R Z7587 u64 64),(R u68 Z581 68)⟩,⟨Z1478,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1478,Z1478⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6653,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3418,Z7128,Z3418,Z3418⟩⟩,⟨⟨Z940,(R (R Z5222 u32 32) u96 96),(R Z7722 u64 64),Z940⟩,⟨Z1762,Z5823,Z1762,Z1762⟩,⟨(R u53 Z2728 53),(R Z6792 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3677,Z7231,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3733,Z7265,(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z5263,(R (R Z7768 u64 64) u116 116),(R u4 Z990 4)⟩,⟨Z1817,Z5982,Z1817,Z1817⟩,⟨(R u117 Z2752 117),(R Z6845 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z3923 u32 32) u96 96),(R (R Z7387 u64 64) u77 77),(R u68 Z171 68)⟩,⟨Z1151,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1151,Z1151⟩,⟨Z2033,(R Z6238 u77 77),Z2033,Z2033⟩,⟨(R u121 Z2945 121),Z6953,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4435 u32 32) u96 96),(R (R Z7487 u47 47) u64 64),(R u1 Z396 1)⟩,⟨Z1319,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1319,Z1319⟩,⟨Z2220,Z6494,Z2220,Z2220⟩,⟨(R Z3233 u64 64),(R Z7061 u77 77),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4659 u112 112) u120 120),(R (R Z7631 u47 47) u64 64),(R u15 Z706 15)⟩,⟨(R u78 Z1543 78),(R (R Z5687 u102 102) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6722,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3536,(R Z7166 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,(R (R Z7290 u47 47) u116 116),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z5329,Z7803,(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z6046,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R Z6875 u47 47),Z2806,Z2806⟩⟩,⟨⟨Z228,Z4230,(R Z7410 u64 64),Z228⟩,⟨Z1174,(R Z5483 u91 91),Z1174,Z1174⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6309,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z2982 121),Z6984,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z7528 u47 47),(R u78 Z472 78)⟩,⟨Z1347,(R (R Z5607 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2243,Z6546,Z2243,Z2243⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7080 u116 116),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z814 1),Z5077,(R Z7651 u64 64),(R u1 Z814 1)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5734 u112 112) u120 120),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2613,(R Z6748 u77 77),Z2613,Z2613⟩,⟨Z3581,Z7190,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z88,Z3809,(R (R Z7317 u47 47) u77 77),Z88⟩,⟨Z1095,(R Z5357 u102 102),(R (R Z7831 u47 47) u64 64),Z1095⟩,⟨(R Z1946 u46 46),Z6114,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2848 117),Z6902,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z323,Z4309,Z7436,Z323⟩,⟨(R Z1207 u32 32),(R (R (R Z5517 u32 32) u96 96) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2131,Z6370,Z2131,Z2131⟩,⟨(R u124 Z3088 124),Z7016,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4499 u102 102) u120 120),(R (R Z7566 u64 64) u116 116),(R u4 Z551 4)⟩,⟨(R u124 Z1436 124),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2295,(R Z6594 u116 116),Z2295,Z2295⟩,⟨Z3376,Z7109,Z3376,Z3376⟩⟩,⟨⟨Z903,(R (R Z5126 u32 32) u96 96),(R Z7694 u47 47),Z903⟩,⟨Z1724,Z5790,Z1724,Z1724⟩,⟨Z2678,(R (R Z6776 u47 47) u77 77),Z2678,Z2678⟩,⟨Z3635,Z7209,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R Z7353 u77 77),(R u4 Z154 4)⟩,⟨Z1121,(R Z5402 u112 112),Z1121,Z1121⟩,⟨Z2012,Z6182,Z2012,Z2012⟩,⟨(R u57 Z2927 57),(R Z6925 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4393 u112 112),Z7462,(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z5549,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2176,(R Z6442 u116 116),Z2176,Z2176⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7040,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4596 u112 112),Z7597,(R u68 Z589 68)⟩,⟨(R Z1498 u77 77),(R (R Z5645 u32 32) u96 96),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2439,(R Z6666 u116 116),Z2439,Z2439⟩,⟨Z3427,(R Z7136 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z956,(R (R Z5236 u32 32) u96 96),Z7733,Z956⟩,⟨Z1782,(R Z5841 u112 112),Z1782,Z1782⟩,⟨(R u53 Z2735 53),(R Z6803 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3684,(R Z7236 u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R Z7270 u116 116),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),Z5271,(R Z7781 u64 64),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5994,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R Z6853 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z175,(R (R Z4140 u32 32) u96 96),(R (R (R Z7395 u47 47) u77 77) u116 116),Z175⟩,⟨Z1156,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1156,Z1156⟩,⟨Z2040,(R Z6254 u77 77),Z2040,Z2040⟩,⟨(R u57 Z2953 57),Z6962,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4439 u32 32) u96 96),Z7501,(R u65 Z421 65)⟩,⟨Z1328,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1328,Z1328⟩,⟨Z2225,Z6510,Z2225,Z2225⟩,⟨Z3243,(R (R Z7067 u64 64) u77 77),Z3243,Z3243⟩⟩,⟨⟨(R u15 Z711 15),Z4676,Z7636,(R u15 Z711 15)⟩,⟨Z1553,(R (R Z5692 u102 102) u112 112),Z1553,Z1553⟩,⟨Z2576,(R Z6729 u116 116),Z2576,Z2576⟩,⟨Z3542,(R Z7173 u77 77),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3791,(R Z7296 u77 77),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R Z5341 u32 32) u96 96),(R Z7809 u47 47),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z6061,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2810 53),Z6884,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z251,(R (R Z4261 u32 32) u96 96),(R Z7421 u116 116),Z251⟩,⟨Z1178,(R (R Z5493 u91 91) u112 112),Z1178,Z1178⟩,⟨(R u57 Z2093 57),Z6322,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3012 57),(R Z6991 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4461 u32 32) u96 96),(R Z7536 u47 47),(R u78 Z485 78)⟩,⟨Z1363,(R (R Z5611 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2255,(R Z6558 u47 47),Z2255,Z2255⟩,⟨Z3331,Z7088,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5102 u32 32) u96 96),(R Z7665 u116 116),(R u65 Z849 65)⟩,⟨Z1659,(R Z5739 u120 120),Z1659,Z1659⟩,⟨Z2639,Z6753,Z2639,Z2639⟩,⟨Z3589,Z7194,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R Z7334 u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,Z5368,(R Z7836 u64 64),Z1104⟩,⟨Z1977,Z6129,Z1977,Z1977⟩,⟨(R Z2880 u64 64),Z6908,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4334 u91 91),(R Z7442 u116 116),(R Z332 u79 79)⟩,⟨(R Z1229 u96 96),(R Z5524 u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2151,(R Z6398 u64 64),Z2151,Z2151⟩,⟨(R u124 Z3097 124),Z7022,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4509 u102 102),Z7571,(R u4 Z560 4)⟩,⟨Z1455,(R (R Z5630 u32 32) u96 96),Z1455,Z1455⟩,⟨(R Z2320 u46 46),(R Z6618 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3384,(R Z7116 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z913,Z5146,(R Z7702 u47 47),Z913⟩,⟨Z1736,(R (R Z5798 u112 112) u120 120),Z1736,Z1736⟩,⟨(R Z2691 u60 60),Z6781,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3642,Z7216,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R Z7362 u77 77),(R u4 Z158 4)⟩,⟨Z1126,Z5411,Z1126,Z1126⟩,⟨Z2018,Z6194,Z2018,Z2018⟩,⟨(R u121 Z2932 121),(R (R Z6931 u64 64) u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4423 u32 32) u96 96) u102 102),Z7469,(R u68 Z367 68)⟩,⟨Z1288,Z5553,Z1288,Z1288⟩,⟨(R u110 Z2180 110),Z6454,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7044,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z4616,(R Z7604 u64 64),(R u15 Z612 15)⟩,⟨Z1507,(R (R Z5652 u32 32) u96 96),Z1507,Z1507⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6678 u47 47),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3472,Z7146,Z3472,Z3472⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5240 u32 32) u96 96) u112 112),Z7742,(R Z968 u91 91)⟩,⟨Z1790,(R Z5853 u120 120),Z1790,Z1790⟩,⟨(R u117 Z2739 117),Z6820,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3710,(R Z7245 u47 47),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7276 u116 116),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z5293 u112 112),(R Z7788 u47 47),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),Z6010,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),(R Z6862 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4162 u112 112),Z7399,(R u1 Z182 1)⟩,⟨Z1161,(R (R Z5453 u91 91) u102 102),Z1161,Z1161⟩,⟨Z2047,(R Z6274 u77 77),Z2047,Z2047⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6972,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R Z436 u77 77),(R (R (R Z4443 u32 32) u96 96) u112 112),Z7506,(R Z436 u77 77)⟩,⟨Z1335,(R (R Z5598 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2235,(R Z6528 u116 116),Z2235,Z2235⟩,⟨Z3247,Z7071,Z3247,Z3247⟩⟩,⟨⟨(R u15 Z719 15),(R Z4696 u120 120),(R Z7642 u64 64),(R u15 Z719 15)⟩,⟨(R u15 Z1567 15),(R Z5701 u102 102),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2585,Z6734,Z2585,Z2585⟩,⟨Z3548,(R Z7178 u77 77),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3797,(R (R Z7304 u47 47) u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R (R Z5345 u32 32) u96 96) u112 112),(R (R Z7816 u47 47) u64 64),Z1076⟩,⟨(R u117 Z1911 117),Z6077,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2820 53),Z6890,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4268 u102 102),Z7425,(R u78 Z268 78)⟩,⟨Z1182,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z6340 u47 47),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7003,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z517,(R (R Z4465 u32 32) u96 96),Z7547,Z517⟩,⟨Z1394,(R (R Z5616 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2268 u60 60),(R Z6566 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3351,Z7095,Z3351,Z3351⟩⟩,⟨⟨Z882,(R (R Z5117 u32 32) u96 96),(R Z7675 u47 47),Z882⟩,⟨(R u65 Z1692 65),Z5755,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2661 u116 116),(R Z6761 u47 47),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3595,(R Z7199 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R (R Z7340 u47 47) u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R Z5378 u120 120),(R (R Z7846 u47 47) u116 116),Z1113⟩,⟨(R Z2001 u47 47),Z6146,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2914 57),(R Z6914 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4346 u91 91),(R Z7450 u47 47),(R u4 Z339 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5531 u102 102),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2161 u46 46),Z6414,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7028 u47 47),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4560,(R Z7577 u64 64),(R u4 Z566 4)⟩,⟨Z1472,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1472,Z1472⟩,⟨(R u110 Z2326 110),Z6634,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3412,Z7122,Z3412,Z3412⟩⟩,⟨⟨Z917,Z5197,(R Z7715 u47 47),Z917⟩,⟨Z1746,Z5806,Z1746,Z1746⟩,⟨(R u53 Z2724 53),Z6787,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,Z7227,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R (R Z7369 u64 64) u77 77),(R u68 Z163 68)⟩,⟨Z1130,(R Z5420 u91 91),Z1130,Z1130⟩,⟨Z2024,Z6210,Z2024,Z2024⟩,⟨(R u121 Z2937 121),Z6935,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4427 u32 32) u96 96),Z7474,(R u68 Z377 68)⟩,⟨Z1302,(R (R Z5568 u112 112) u120 120),Z1302,Z1302⟩,⟨Z2198,Z6470,Z2198,Z2198⟩,⟨(R Z3183 u46 46),Z7048,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4634 u120 120),(R Z7615 u47 47),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1525 u14 14),(R (R Z5659 u102 102) u120 120),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2472,(R (R Z6708 u47 47) u64 64),Z2472,Z2472⟩,⟨Z3493,(R Z7151 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5245 u32 32) u96 96),Z7754,(R u4 Z976 4)⟩,⟨Z1802,Z5923,Z1802,Z1802⟩,⟨(R u117 Z2743 117),(R Z6826 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3719,Z7251,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,(R Z7262 u47 47),(R u1 Z6 1)⟩,⟨(R u4 Z986 4),Z5258,(R Z7761 u116 116),(R u4 Z986 4)⟩,⟨Z1814,Z5970,Z1814,Z1814⟩,⟨(R u117 Z2749 117),(R Z6838 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3884,(R Z7383 u77 77),(R u68 Z168 68)⟩,⟨Z1137,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1137,Z1137⟩,⟨Z2029,(R Z6226 u116 116),Z2029,Z2029⟩,⟨(R u121 Z2942 121),(R Z6944 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4432 u32 32) u96 96),(R Z7481 u116 116),(R u1 Z389 1)⟩,⟨Z1315,(R Z5583 u120 120),Z1315,Z1315⟩,⟨Z2216,(R Z6490 u64 64),Z2216,Z2216⟩,⟨Z3206,(R Z7056 u77 77),Z3206,Z3206⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4653 u112 112),(R Z7624 u47 47),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u78 Z1534 78),(R Z5682 u102 102),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6716,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3505,(R Z7162 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R Z7284 u47 47),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),(R Z5317 u91 91),(R Z7800 u47 47),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),Z6034,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2786 117),(R Z6871 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4204 u32 32) u96 96),Z7405,(R u65 Z213 65)⟩,⟨Z1167,(R Z5475 u91 91),Z1167,Z1167⟩,⟨(R (R Z2079 u102 102) u120 120),Z6298,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u121 Z2979 121),(R Z6980 u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z464,(R (R Z4448 u32 32) u96 96),(R Z7520 u116 116),Z464⟩,⟨Z1340,(R (R Z5603 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2240,Z6541,Z2240,Z2240⟩,⟨Z3260,Z7076,Z3260,Z3260⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5060 u32 32) u96 96),Z7647,(R u15 Z767 15)⟩,⟨(R u15 Z1572 15),(R Z5728 u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2609 u116 116),Z6742,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3575,(R (R Z7186 u77 77) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3805,(R Z7310 u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R (R Z5351 u32 32) u96 96),(R Z7824 u47 47),Z1088⟩,⟨Z1928,(R Z6100 u64 64),Z1928,Z1928⟩,⟨(R u117 Z2845 117),(R Z6899 u116 116),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z304,Z4292,(R Z7432 u116 116),Z304⟩,⟨Z1198,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z6358,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),(R Z7013 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4484 u102 102),(R Z7558 u47 47),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R (R Z5621 u32 32) u96 96) u120 120),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u124 Z2282 124),Z6582,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3359,(R Z7106 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z895,(R (R Z5122 u32 32) u96 96),(R (R Z7686 u47 47) u64 64),Z895⟩,⟨Z1706,Z5778,Z1706,Z1706⟩,⟨Z2670,(R Z6767 u77 77),Z2670,Z2670⟩,⟨Z3620,Z7205,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3841,(R (R Z7350 u47 47) u77 77),(R u4 Z149 4)⟩,⟨Z1118,(R Z5393 u120 120),Z1118,Z1118⟩,⟨Z2008,(R Z6166 u64 64),Z2008,Z2008⟩,⟨(R u57 Z2921 57),(R Z6920 u77 77),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4371 u32 32) u96 96),(R Z7459 u116 116),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),Z5542,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2173 110),Z6430,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7037 u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4584,(R Z7594 u47 47),(R u68 Z583 68)⟩,⟨Z1495,(R (R Z5641 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6654,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3420,Z7131,Z3420,Z3420⟩⟩,⟨⟨Z941,Z5227,(R Z7724 u47 47),Z941⟩,⟨(R Z1763 u102 102),(R Z5824 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u53 Z2729 53),Z6798,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3680,Z7232,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,Z7266,(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R Z5264 u120 120),Z7770,(R u68 Z999 68)⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨Z2753,(R Z6847 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4137 u32 32) u96 96),(R (R Z7389 u47 47) u77 77),(R u68 Z172 68)⟩,⟨Z1153,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1153,Z1153⟩,⟨Z2034,(R Z6242 u77 77),Z2034,Z2034⟩,⟨Z2946,Z6954,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4436 u32 32) u96 96),(R (R Z7488 u64 64) u116 116),(R u1 Z398 1)⟩,⟨Z1322,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1322,Z1322⟩,⟨Z2221,Z6498,Z2221,Z2221⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7062 u77 77),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4665 u112 112),(R (R Z7632 u64 64) u116 116),(R u15 Z707 15)⟩,⟨(R u78 Z1545 78),(R (R Z5688 u102 102) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6723,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3538,(R (R Z7170 u47 47) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R (R Z7291 u47 47) u64 64),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R Z5336 u120 120),(R Z7805 u47 47),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),Z6050,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2807 53),(R Z6876 u116 116),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z244,Z4236,Z7412,Z244⟩,⟨Z1175,(R Z5487 u91 91),Z1175,Z1175⟩,⟨Z2083,Z6310,Z2083,Z2083⟩,⟨Z2999,Z6986,Z2999,Z2999⟩⟩,⟨⟨Z476,(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z7529 u116 116),Z476⟩,⟨Z1349,(R (R Z5608 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2247,Z6549,Z2247,Z2247⟩,⟨Z3317,(R Z7081 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),(R Z5081 u112 112),(R Z7657 u47 47),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5736 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2623,Z6749,Z2623,Z2623⟩,⟨Z3583,Z7191,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R (R Z7329 u47 47) u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R (R Z5359 u102 102) u120 120),(R (R Z7832 u64 64) u116 116),Z1098⟩,⟨(R Z1948 u46 46),Z6118,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2865,Z6904,Z2865,Z2865⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4318 u32 32) u91 91) u96 96),Z7438,(R Z328 u79 79)⟩,⟨(R Z1208 u32 32),(R (R Z5519 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2136,Z6378,Z2136,Z2136⟩,⟨(R u124 Z3090 124),Z7017,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4500 u102 102) u120 120),Z7567,(R u4 Z554 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5626 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6602,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3378,Z7110,Z3378,Z3378⟩⟩,⟨⟨Z905,(R (R Z5131 u102 102) u112 112),(R Z7695 u116 116),Z905⟩,⟨Z1729,Z5795,Z1729,Z1729⟩,⟨Z2679,(R (R Z6778 u64 64) u77 77),Z2679,Z2679⟩,⟨Z3637,(R Z7212 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R Z7356 u77 77),(R u4 Z155 4)⟩,⟨Z1123,(R Z5404 u120 120),Z1123,Z1123⟩,⟨Z2013,Z6186,Z2013,Z2013⟩,⟨(R u57 Z2928 57),(R Z6926 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4419,(R Z7465 u47 47),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),Z5550,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z6446 u64 64),Z2177,Z2177⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7041,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4606 u120 120),Z7599,(R u68 Z590 68)⟩,⟨(R Z1499 u77 77),(R (R Z5646 u32 32) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2441,(R Z6669 u64 64),Z2441,Z2441⟩,⟨Z3467,Z7139,Z3467,Z3467⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5237 u32 32) u96 96),Z7735,(R Z964 u91 91)⟩,⟨Z1787,(R Z5842 u112 112),Z1787,Z1787⟩,⟨(R u53 Z2736 53),(R Z6815 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3686,(R Z7237 u64 64),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z7272,(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z5272,Z7782,(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z5998,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),(R Z6854 u116 116),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4142 u102 102),(R (R (R Z7396 u47 47) u64 64) u77 77),(R u1 Z176 1)⟩,⟨Z1157,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1157,Z1157⟩,⟨Z2042,(R Z6262 u77 77),Z2042,Z2042⟩,⟨(R u57 Z2954 57),Z6965,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4440 u32 32) u96 96),Z7502,(R u65 Z422 65)⟩,⟨Z1329,(R (R (R (R Z5594 u32 32) u96 96) u102 102) u120 120),Z1329,Z1329⟩,⟨Z2230,Z6512,Z2230,Z2230⟩,⟨Z3244,Z7068,Z3244,Z3244⟩⟩,⟨⟨(R u15 Z713 15),(R Z4678 u120 120),Z7637,(R u15 Z713 15)⟩,⟨Z1564,(R (R Z5694 u102 102) u120 120),Z1564,Z1564⟩,⟨Z2581,(R Z6730 u64 64),Z2581,Z2581⟩,⟨Z3543,(R Z7174 u77 77),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,(R Z7297 u77 77),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R Z5342 u32 32) u96 96),(R Z7810 u116 116),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),Z6062,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),(R Z6885 u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4262 u32 32) u96 96),(R Z7422 u64 64),(R Z254 u14 14)⟩,⟨Z1179,(R (R Z5495 u91 91) u120 120),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3013 57),Z6995,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z490,(R (R Z4462 u32 32) u96 96),Z7540,Z490⟩,⟨Z1364,(R (R Z5612 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2264,(R Z6561 u116 116),Z2264,Z2264⟩,⟨Z3337,Z7089,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),Z5104,(R Z7666 u64 64),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5742,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6755,Z2658,Z2658⟩,⟨Z3591,Z7195,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R Z7335 u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R Z5369 u120 120),(R (R Z7840 u47 47) u116 116),Z1105⟩,⟨Z1984,Z6130,Z1984,Z1984⟩,⟨(R Z2881 u64 64),Z6909,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4338 u91 91),(R Z7443 u64 64),(R Z333 u79 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5525 u102 102) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2156,Z6402,Z2156,Z2156⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7024 u47 47),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4511 u102 102),Z7572,(R u4 Z561 4)⟩,⟨Z1469,(R (R Z5631 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2321 u47 47),(R Z6622 u116 116),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3385,(R Z7117 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z914,Z5148,(R Z7703 u116 116),Z914⟩,⟨Z1738,(R Z5801 u112 112),Z1738,Z1738⟩,⟨(R Z2692 u60 60),Z6782,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3644,Z7220,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R Z7364 u77 77),(R u68 Z160 68)⟩,⟨Z1127,(R Z5413 u120 120),Z1127,Z1127⟩,⟨Z2021,Z6198,Z2021,Z2021⟩,⟨(R u121 Z2933 121),Z6932,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4424 u32 32) u96 96) u102 102),(R Z7471 u47 47),(R u68 Z371 68)⟩,⟨Z1299,Z5564,Z1299,Z1299⟩,⟨Z2186,Z6456,Z2186,Z2186⟩,⟨(R Z3180 u64 64),Z7045,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4620,Z7606,(R u15 Z615 15)⟩,⟨Z1509,(R Z5655 u102 102),Z1509,Z1509⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6680 u47 47),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3488,Z7147,Z3488,Z3488⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5241 u32 32) u96 96),(R Z7745 u47 47),(R Z969 u91 91)⟩,⟨Z1792,Z5856,Z1792,Z1792⟩,⟨(R u117 Z2740 117),Z6821,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3712,(R Z7246 u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7278,(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R (R Z5294 u112 112) u120 120),(R Z7790 u64 64),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R Z6018 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),Z6863,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4166,Z7400,(R u1 Z186 1)⟩,⟨Z1163,(R Z5454 u91 91),Z1163,Z1163⟩,⟨Z2050,(R (R Z6282 u47 47) u77 77),Z2050,Z2050⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6973,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z440,(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z7509 u47 47),Z440⟩,⟨Z1336,(R (R Z5599 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2236,Z6533,Z2236,Z2236⟩,⟨Z3256,Z7072,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z722 15),(R Z4714 u120 120),Z7643,(R u15 Z722 15)⟩,⟨Z1568,(R (R Z5704 u102 102) u120 120),Z1568,Z1568⟩,⟨Z2605,Z6736,Z2605,Z2605⟩,⟨Z3550,(R Z7179 u77 77),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R (R Z7305 u77 77) u116 116),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1078,(R (R Z5346 u32 32) u96 96),Z7818,Z1078⟩,⟨(R u117 Z1913 117),Z6078,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2821 53),Z6892,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z277 u102 102),Z4276,Z7426,(R Z277 u102 102)⟩,⟨Z1186,(R (R Z5510 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u121 Z2117 121),(R Z6342 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7006 u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4466 u32 32) u96 96),(R Z7549 u47 47),(R (R Z540 u79 79) u91 91)⟩,⟨Z1396,(R (R Z5617 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2270,(R Z6568 u64 64),Z2270,Z2270⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩,⟨⟨Z885,(R (R Z5118 u32 32) u96 96),(R Z7676 u116 116),Z885⟩,⟨(R u65 Z1694 65),Z5760,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),(R Z6762 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3596,(R Z7200 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R (R Z7341 u77 77) u116 116),(R u4 Z144 4)⟩,⟨Z1114,Z5381,(R (R Z7847 u47 47) u64 64),Z1114⟩,⟨(R Z2002 u47 47),Z6150,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2916 57),(R Z6915 u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4352 u91 91),(R Z7451 u116 116),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5535 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2162 u46 46),Z6418,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R Z3103 u116 116) 124),(R Z7030 u64 64),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4567,Z7582,(R u68 Z574 68)⟩,⟨Z1473,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1473,Z1473⟩,⟨(R Z2347 u77 77),(R Z6644 u47 47),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3413,Z7123,Z3413,Z3413⟩⟩,⟨⟨Z926,Z5202,(R Z7717 u64 64),Z926⟩,⟨Z1752,(R Z5817 u112 112),Z1752,Z1752⟩,⟨(R u53 Z2725 53),Z6788,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3671,Z7228,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R Z7371 u77 77),(R u68 Z164 68)⟩,⟨Z1132,(R Z5421 u91 91),Z1132,Z1132⟩,⟨Z2025,Z6213,Z2025,Z2025⟩,⟨(R u121 Z2938 121),Z6937,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4428 u32 32) u96 96),(R Z7476 u47 47),(R u68 Z378 68)⟩,⟨Z1305,(R Z5570 u112 112),Z1305,Z1305⟩,⟨Z2204,Z6471,Z2204,Z2204⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7050 u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4642,(R Z7617 u64 64),(R u78 Z692 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5662 u102 102),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6710 u64 64) u116 116),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3495,(R Z7155 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5246 u32 32) u96 96),(R Z7756 u47 47),(R u4 Z978 4)⟩,⟨Z1803,Z5954,Z1803,Z1803⟩,⟨(R u117 Z2744 117),(R Z6827 u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3721,(R Z7254 u47 47),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3729,(R Z7263 u116 116),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R Z5261 u112 112),(R Z7762 u64 64),(R u4 Z987 4)⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨(R u117 Z2750 117),Z6839,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3885,(R (R Z7385 u47 47) u77 77),(R u68 Z169 68)⟩,⟨Z1146,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1146,Z1146⟩,⟨Z2030,(R Z6230 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z6945 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4433 u32 32) u96 96),(R Z7482 u64 64),(R u1 Z392 1)⟩,⟨Z1316,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1316,Z1316⟩,⟨Z2217,(R Z6492 u64 64),Z2217,Z2217⟩,⟨Z3211,(R Z7057 u77 77),Z3211,Z3211⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4655 u112 112),(R Z7625 u116 116),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1535,(R (R Z5683 u102 102) u120 120),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6719,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3506,(R Z7164 u47 47),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R Z7285 u116 116),(R u65 Z26 65)⟩,⟨(R u53 Z1043 53),(R (R Z5323 u91 91) u120 120),(R Z7801 u116 116),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R Z6038 u77 77),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R Z6872 u116 116),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4206 u102 102),(R Z7408 u47 47),(R u65 Z214 65)⟩,⟨Z1169,(R (R Z5481 u91 91) u112 112),Z1169,Z1169⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6302,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z2980 121),(R Z6981 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4449 u32 32) u96 96),Z7522,(R Z465 u14 14)⟩,⟨Z1343,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1343,Z1343⟩,⟨Z2241,Z6542,Z2241,Z2241⟩,⟨Z3263,Z7077,Z3263,Z3263⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5075 u32 32) u96 96),(R Z7649 u47 47),(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1573 15),Z5731,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2610 u116 116),(R Z6746 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3577,(R (R Z7187 u64 64) u77 77),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R Z7311 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R Z5352 u102 102),(R Z7826 u64 64),Z1090⟩,⟨Z1937,Z6110,Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R Z6900 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z310,(R Z4299 u120 120),(R Z7433 u64 64),Z310⟩,⟨(R Z1203 u32 32),(R (R Z5515 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z6361,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3084 124),(R Z7014 u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z546,(R (R Z4488 u102 102) u112 112),(R Z7559 u116 116),Z546⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5623 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 Z2284 124),(R Z6590 u47 47),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3373,Z7107,Z3373,Z3373⟩⟩,⟨⟨Z897,(R (R (R Z5123 u32 32) u96 96) u120 120),(R (R Z7687 u64 64) u116 116),Z897⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨Z2672,(R Z6768 u77 77),Z2672,Z2672⟩,⟨Z3632,Z7206,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R (R Z7351 u77 77) u116 116),(R u4 Z152 4)⟩,⟨Z1119,(R Z5397 u112 112),Z1119,Z1119⟩,⟨Z2009,(R Z6170 u77 77),Z2009,Z2009⟩,⟨(R u57 Z2922 57),(R Z6923 u77 77),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4372 u32 32) u96 96),(R Z7460 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z5545,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2174 110),(R Z6437 u47 47),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7038,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4588,(R Z7595 u116 116),(R u68 Z586 68)⟩,⟨(R Z1496 u77 77),(R (R Z5642 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R Z6661 u47 47),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨Z3422,(R Z7134 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z942,(R Z5231 u120 120),(R (R Z7730 u47 47) u116 116),Z942⟩,⟨(R Z1764 u102 102),Z5827,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u53 Z2731 53),Z6800,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3682,Z7233,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7267,(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z5266,(R Z7773 u47 47),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),Z5989,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),Z6848,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4138 u32 32) u96 96),(R (R Z7390 u77 77) u116 116),(R u68 Z173 68)⟩,⟨Z1154,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1154,Z1154⟩,⟨Z2036,(R Z6246 u77 77),Z2036,Z2036⟩,⟨(R u57 Z2951 57),(R Z6957 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z410,(R (R Z4437 u32 32) u96 96),(R Z7498 u47 47),Z410⟩,⟨Z1325,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1325,Z1325⟩,⟨Z2222,Z6502,Z2222,Z2222⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7065 u47 47) u77 77),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4668 u112 112),Z7633,(R u15 Z708 15)⟩,⟨(R u78 Z1546 78),(R (R (R Z5689 u102 102) u112 112) u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6725,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3539,(R (R Z7171 u47 47) u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R (R Z7292 u64 64) u116 116),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z5339,(R Z7806 u116 116),(R u117 Z1059 117)⟩,⟨(R Z1865 u116 116),Z6054,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2808 53),(R Z6877 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4238 u120 120),Z7416,(R Z249 u14 14)⟩,⟨Z1176,(R (R Z5488 u91 91) u112 112),Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z6314,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),(R Z6989 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4455 u32 32) u96 96) u120 120),(R Z7530 u64 64),(R u78 Z478 78)⟩,⟨Z1350,(R (R Z5609 u32 32) u96 96),Z1350,Z1350⟩,⟨Z2249,Z6550,Z2249,Z2249⟩,⟨Z3319,Z7084,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),(R Z5088 u91 91),(R Z7659 u64 64),(R u65 Z843 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5737 u112 112),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2634,Z6750,Z2634,Z2634⟩,⟨Z3585,Z7192,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R (R Z7331 u64 64) u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,(R Z5362 u102 102),(R Z7834 u47 47),Z1101⟩,⟨(R Z1949 u46 46),Z6122,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2872,Z6905,Z2872,Z2872⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4319 u32 32) u91 91) u96 96),Z7439,(R Z329 u79 79)⟩,⟨Z1209,(R (R Z5520 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2138,Z6382,Z2138,Z2138⟩,⟨(R u124 Z3091 124),(R Z7020 u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4506 u102 102),Z7568,(R u4 Z555 4)⟩,⟨Z1447,(R (R Z5627 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u47 47),Z6606,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3380,Z7112,Z3380,Z3380⟩⟩,⟨⟨Z908,(R (R Z5134 u102 102) u120 120),(R Z7696 u64 64),Z908⟩,⟨Z1734,(R Z5796 u112 112),Z1734,Z1734⟩,⟨Z2689,Z6779,Z2689,Z2689⟩,⟨Z3639,(R Z7213 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,(R (R Z7359 u47 47) u77 77),(R u4 Z156 4)⟩,⟨Z1124,Z5406,Z1124,Z1124⟩,⟨Z2014,Z6190,Z2014,Z2014⟩,⟨(R u57 Z2929 57),(R (R Z6929 u47 47) u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z7466 u116 116),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5551,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,Z6450,Z2178,Z2178⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7042,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4608 u120 120),(R Z7602 u47 47),(R u68 Z592 68)⟩,⟨Z1500,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1500,Z1500⟩,⟨Z2444,(R Z6670 u64 64),Z2444,Z2444⟩,⟨Z3470,(R Z7142 u47 47),Z3470,Z3470⟩⟩,⟨⟨Z966,(R (R Z5238 u32 32) u96 96),(R Z7738 u47 47),Z966⟩,⟨Z1788,(R (R Z5848 u112 112) u120 120),Z1788,Z1788⟩,⟨(R u117 Z2737 117),Z6818,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,Z7240,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7273,(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),Z5276,(R Z7784 u47 47),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z6002,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),Z6857,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4154,(R (R (R Z7397 u64 64) u77 77) u116 116),(R u1 Z180 1)⟩,⟨Z1158,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1158,Z1158⟩,⟨Z2044,(R Z6266 u77 77),Z2044,Z2044⟩,⟨(R u57 Z2955 57),(R Z6968 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4441 u32 32) u96 96) u112 112),Z7503,(R u65 Z427 65)⟩,⟨Z1330,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1330,Z1330⟩,⟨Z2233,(R Z6522 u47 47),Z2233,Z2233⟩,⟨Z3245,Z7069,Z3245,Z3245⟩⟩,⟨⟨(R u15 Z716 15),(R Z4679 u120 120),(R Z7640 u47 47),(R u15 Z716 15)⟩,⟨(R u15 Z1565 15),(R Z5696 u102 102),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2582,Z6731,Z2582,Z2582⟩,⟨Z3546,(R Z7176 u77 77),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R Z7298 u77 77),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z5343 u32 32) u96 96),(R Z7811 u64 64),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),Z6070,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z6886,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4263 u32 32) u96 96),Z7423,(R u78 Z256 78)⟩,⟨Z1180,(R (R Z5504 u91 91) u120 120),Z1180,Z1180⟩,⟨(R u57 Z2102 57),Z6330,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3014 57),(R Z7000 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4463 u32 32) u96 96),(R Z7545 u64 64),(R u15 Z505 15)⟩,⟨Z1366,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1366,Z1366⟩,⟨(R Z2266 u60 60),(R Z6562 u116 116),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3339,(R Z7093 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z859,(R (R (R Z5115 u32 32) u96 96) u102 102),(R Z7670 u47 47),Z859⟩,⟨(R u1 Z1668 1),Z5745,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2659,Z6756,Z2659,Z2659⟩,⟨Z3593,Z7196,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R Z7337 u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,Z5371,(R (R Z7841 u47 47) u64 64),Z1107⟩,⟨(R Z1998 u47 47),Z6138,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2882,Z6910,Z2882,Z2882⟩⟩,⟨⟨Z334,(R Z4340 u91 91),Z7444,Z334⟩,⟨(R Z1231 u120 120),(R Z5526 u102 102),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2157 u46 46),Z6409,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7025 u116 116),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4512 u102 102),(R Z7575 u47 47),(R u4 Z563 4)⟩,⟨Z1470,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1470,Z1470⟩,⟨(R u110 Z2322 110),(R Z6626 u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3405,Z7118,Z3405,Z3405⟩⟩,⟨⟨Z915,(R Z5165 u112 112),Z7706,Z915⟩,⟨Z1740,Z5802,Z1740,Z1740⟩,⟨(R u53 Z2721 53),Z6785,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,Z7221,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R (R Z7367 u47 47) u77 77),(R u68 Z161 68)⟩,⟨Z1128,(R Z5414 u120 120),Z1128,Z1128⟩,⟨Z2022,Z6202,Z2022,Z2022⟩,⟨(R u121 Z2934 121),Z6933,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4425 u32 32) u96 96),(R Z7472 u116 116),(R u68 Z372 68)⟩,⟨Z1300,Z5565,Z1300,Z1300⟩,⟨Z2189,Z6462,Z2189,Z2189⟩,⟨(R (R Z3181 u46 46) u64 64),Z7046,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4624 u112 112),(R Z7609 u47 47),(R u78 Z689 78)⟩,⟨Z1518,(R (R Z5656 u102 102) u112 112),Z1518,Z1518⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6682 u116 116),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3489,(R Z7149 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z970,(R (R Z5242 u32 32) u96 96),(R Z7747 u64 64),Z970⟩,⟨Z1793,Z5895,Z1793,Z1793⟩,⟨(R u117 Z2741 117),Z6823,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3713,(R Z7247 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7280 u47 47),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),Z5301,(R (R Z7794 u47 47) u116 116),(R u53 Z1036 53)⟩,⟨(R u4 Z1837 4),(R Z6022 u116 116),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),Z6864,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4175 u120 120),Z7401,(R u65 Z202 65)⟩,⟨Z1164,(R (R Z5469 u91 91) u120 120),Z1164,Z1164⟩,⟨Z2056,(R (R Z6286 u77 77) u116 116),Z2056,Z2056⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6976,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z450,(R (R Z4445 u32 32) u96 96),(R Z7510 u116 116),Z450⟩,⟨Z1337,(R (R Z5600 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2237,Z6534,Z2237,Z2237⟩,⟨Z3257,Z7073,Z3257,Z3257⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4716 u120 120),Z7644,(R (R u15 Z731 15) u47 47)⟩,⟨(R u15 Z1569 15),Z5716,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2606,Z6737,Z2606,Z2606⟩,⟨Z3563,(R Z7180 u77 77),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,(R (R Z7306 u64 64) u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R (R Z5347 u32 32) u96 96),(R Z7820 u47 47),Z1079⟩,⟨(R u117 Z1914 117),Z6082,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),Z6893,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,(R Z4287 u112 112),Z7428,Z281⟩,⟨Z1189,(R (R Z5511 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2119 121),(R Z6346 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7008 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4467 u32 32) u96 96),Z7552,(R Z541 u79 79)⟩,⟨Z1397,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1397,Z1397⟩,⟨(R u124 Z2271 124),Z6570,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3353,Z7101,Z3353,Z3353⟩⟩,⟨⟨Z887,(R (R Z5119 u32 32) u96 96),(R Z7677 u64 64),Z887⟩,⟨(R u65 Z1698 65),(R Z5764 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z6764 u77 77),Z2665,Z2665⟩,⟨Z3601,(R Z7201 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R (R Z7342 u64 64) u77 77),(R u4 Z145 4)⟩,⟨Z1115,Z5384,(R (R Z7848 u64 64) u116 116),Z1115⟩,⟨(R Z2003 u47 47),(R Z6158 u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2917 57),(R Z6916 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4362 u91 91),(R Z7452 u64 64),(R u4 Z341 4)⟩,⟨Z1235,Z5536,Z1235,Z1235⟩,⟨(R u110 Z2163 110),Z6422,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7034 u47 47) u116 116),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4572,(R Z7585 u47 47),(R u68 Z577 68)⟩,⟨Z1474,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1474,Z1474⟩,⟨(R u110 Z2380 110),(R Z6646 u116 116),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3415,(R Z7126 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z935,(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z7720 u47 47),Z935⟩,⟨(R Z1760 u102 102),(R (R Z5819 u112 112) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u53 Z2726 53),(R Z6790 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3674,Z7229,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R (R Z7376 u64 64) u77 77),(R u68 Z165 68)⟩,⟨Z1134,(R Z5423 u91 91),Z1134,Z1134⟩,⟨Z2026,Z6214,Z2026,Z2026⟩,⟨(R u121 Z2939 121),Z6938,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4429 u32 32) u96 96),(R Z7477 u116 116),(R u68 Z379 68)⟩,⟨Z1309,(R Z5571 u112 112),Z1309,Z1309⟩,⟨(R Z2210 u47 47),Z6474,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u110 Z3200 110),(R Z7051 u116 116),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4644,(R Z7620 u47 47),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1531,(R (R Z5676 u102 102) u120 120),Z1531,Z1531⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6712 u64 64) u116 116),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3498,Z7158,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z980 4),(R Z5247 u102 102),(R Z7757 u116 116),(R u4 Z980 4)⟩,⟨Z1805,Z5958,Z1805,Z1805⟩,⟨(R u117 Z2745 117),(R Z6828 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3722,(R Z7255 u116 116),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3732,(R Z7264 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),Z5262,(R (R Z7767 u47 47) u64 64),(R u4 Z989 4)⟩,⟨Z1816,Z5978,Z1816,Z1816⟩,⟨(R u117 Z2751 117),Z6842,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3886,(R (R Z7386 u77 77) u116 116),(R u68 Z170 68)⟩,⟨Z1150,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1150,Z1150⟩,⟨Z2032,(R Z6234 u77 77),Z2032,Z2032⟩,⟨(R u121 Z2944 121),Z6948,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4434 u32 32) u96 96),(R (R Z7486 u47 47) u116 116),(R u1 Z395 1)⟩,⟨Z1317,(R (R (R Z5588 u32 32) u96 96) u102 102),Z1317,Z1317⟩,⟨Z2219,Z6493,Z2219,Z2219⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7060 u77 77),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R (R Z4658 u112 112) u120 120),(R Z7626 u64 64),(R u78 (R Z699 u77 77) 78)⟩,⟨(R u78 Z1536 78),(R Z5686 u102 102),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6720,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R Z7165 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R Z7286 u64 64),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R (R Z5327 u32 32) u96 96),(R Z7802 u64 64),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),Z6042,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6873 u64 64),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z225 u77 77),Z4220,(R Z7409 u116 116),(R Z225 u77 77)⟩,⟨Z1172,(R Z5482 u91 91),Z1172,Z1172⟩,⟨(R (R Z2081 u112 112) u120 120),Z6306,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2981 121),Z6983,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4450 u32 32) u96 96),Z7525,(R Z466 u14 14)⟩,⟨Z1346,(R (R Z5606 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2242,Z6545,Z2242,Z2242⟩,⟨(R u124 Z3291 124),(R Z7079 u47 47),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5076 u102 102),(R Z7650 u116 116),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1594,(R Z5732 u112 112),Z1594,Z1594⟩,⟨Z2611,(R Z6747 u64 64),Z2611,Z2611⟩,⟨Z3579,Z7189,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,(R Z7314 u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R (R Z5356 u102 102) u112 112),(R (R Z7830 u47 47) u116 116),Z1093⟩,⟨(R Z1945 u46 46),Z6112,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2847 117),(R Z6901 u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z317,(R Z4300 u120 120),Z7434,Z317⟩,⟨Z1205,(R (R Z5516 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2128 121),Z6362,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3085 124),(R Z7015 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4490 u102 102),(R Z7560 u64 64),(R u4 Z548 4)⟩,⟨(R u124 Z1435 124),(R (R Z5624 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2290 u112 112),(R Z6592 u47 47),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3375,Z7108,Z3375,Z3375⟩⟩,⟨⟨Z901,(R (R Z5125 u32 32) u96 96),Z7691,Z901⟩,⟨Z1723,(R Z5789 u112 112),Z1723,Z1723⟩,⟨Z2673,(R Z6770 u77 77),Z2673,Z2673⟩,⟨Z3633,Z7207,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R (R Z7352 u64 64) u77 77),(R u4 Z153 4)⟩,⟨Z1120,(R (R Z5399 u112 112) u120 120),Z1120,Z1120⟩,⟨Z2010,Z6174,Z2010,Z2010⟩,⟨(R u57 Z2926 57),(R Z6924 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4374 u102 102),Z7461,(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R Z5547 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2175 110),(R Z6439 u47 47),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7039,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4592,(R Z7596 u64 64),(R u68 Z587 68)⟩,⟨(R Z1497 u77 77),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2438,(R Z6662 u47 47),Z2438,Z2438⟩,⟨Z3424,(R Z7135 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z950,(R (R (R Z5235 u32 32) u96 96) u102 102),(R (R Z7732 u64 64) u116 116),Z950⟩,⟨Z1765,(R (R Z5839 u112 112) u120 120),Z1765,Z1765⟩,⟨(R u53 Z2732 53),Z6801,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3683,(R Z7235 u47 47),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R Z7269 u47 47),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z5268,(R Z7779 u47 47),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),Z5990,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),Z6850,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4139 u32 32) u96 96),(R (R Z7391 u64 64) u77 77),(R u68 Z174 68)⟩,⟨Z1155,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1155,Z1155⟩,⟨Z2038,(R Z6253 u77 77),Z2038,Z2038⟩,⟨(R u57 Z2952 57),(R Z6958 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4438 u32 32) u96 96),(R Z7500 u64 64),(R u65 Z415 65)⟩,⟨Z1326,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1326,Z1326⟩,⟨Z2224,Z6509,Z2224,Z2224⟩,⟨(R Z3237 u47 47),(R (R Z7066 u77 77) u116 116),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4672 u112 112),Z7635,(R u15 Z710 15)⟩,⟨(R Z1548 u96 96),(R (R Z5691 u102 102) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2560,(R Z6728 u47 47),Z2560,Z2560⟩,⟨Z3540,(R (R Z7172 u64 64) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R Z7295 u77 77),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z5340 u32 32) u96 96) u102 102),(R Z7807 u64 64),(R u117 Z1062 117)⟩,⟨Z1871,Z6058,Z1871,Z1871⟩,⟨(R u53 Z2809 53),(R (R Z6883 u64 64) u116 116),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4255 u91 91),(R Z7420 u47 47),(R Z250 u14 14)⟩,⟨Z1177,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6318,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),(R Z6990 u116 116),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z4456 u32 32) u96 96) u120 120),Z7533,(R u78 Z479 78)⟩,⟨Z1358,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1358,Z1358⟩,⟨Z2253,(R Z6557 u47 47),Z2253,Z2253⟩,⟨Z3321,Z7087,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5089 u32 32) u91 91) u96 96),Z7661,(R u65 Z845 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5738,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2635,Z6752,Z2635,Z2635⟩,⟨Z3586,Z7193,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R Z7333 u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R Z5366 u112 112),(R Z7835 u116 116),Z1103⟩,⟨(R Z1950 u46 46),Z6126,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2878,Z6906,Z2878,Z2878⟩⟩,⟨⟨Z330,(R (R Z4322 u91 91) u102 102),(R Z7441 u47 47),Z330⟩,⟨Z1211,(R Z5521 u102 102),Z1211,Z1211⟩,⟨Z2145,(R Z6394 u116 116),Z2145,Z2145⟩,⟨(R u124 Z3094 124),(R Z7021 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4508 u102 102),Z7570,(R u4 Z557 4)⟩,⟨Z1450,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1450,Z1450⟩,⟨(R (R Z2319 u46 46) u47 47),Z6610,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3382,(R Z7115 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z911,(R Z5141 u112 112),Z7699,Z911⟩,⟨Z1735,(R Z5797 u112 112),Z1735,Z1735⟩,⟨(R Z2690 u60 60),Z6780,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3641,Z7215,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,(R (R Z7361 u64 64) u77 77),(R u4 Z157 4)⟩,⟨Z1125,Z5407,Z1125,Z1125⟩,⟨Z2016,Z6193,Z2016,Z2016⟩,⟨(R u121 Z2930 121),(R (R Z6930 u77 77) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4422 u32 32) u96 96) u102 102),(R Z7467 u64 64),(R u68 Z366 68)⟩,⟨(R Z1282 u91 91),(R Z5552 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2179 110),Z6453,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3158,Z7043,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z611 15),Z4614,(R Z7603 u116 116),(R u15 Z611 15)⟩,⟨Z1505,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1505,Z1505⟩,⟨(R Z2448 u112 112),(R Z6672 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3471,(R Z7143 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5239 u32 32) u96 96),(R Z7740 u64 64),(R Z967 u91 91)⟩,⟨Z1789,(R (R Z5849 u112 112) u120 120),Z1789,Z1789⟩,⟨(R u117 Z2738 117),Z6819,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3707,Z7242,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R Z7275 u47 47),(R u1 Z17 1)⟩,⟨Z1023,(R Z5292 u112 112),(R Z7786 u64 64),Z1023⟩,⟨(R u4 Z1833 4),Z6006,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),(R Z6861 u116 116),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4158,Z7398,(R u1 Z181 1)⟩,⟨Z1160,(R (R Z5448 u91 91) u102 102),Z1160,Z1160⟩,⟨Z2046,(R Z6270 u77 77),Z2046,Z2046⟩,⟨(R u57 Z2956 57),(R Z6970 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4442 u32 32) u96 96) u112 112),Z7505,(R u65 Z428 65)⟩,⟨Z1331,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1331,Z1331⟩,⟨Z2234,(R Z6526 u116 116),Z2234,Z2234⟩,⟨Z3246,Z7070,Z3246,Z3246⟩⟩,⟨⟨(R u15 Z717 15),(R Z4680 u120 120),(R Z7641 u116 116),(R u15 Z717 15)⟩,⟨Z1566,(R Z5697 u102 102),Z1566,Z1566⟩,⟨Z2583,Z6733,Z2583,Z2583⟩,⟨Z3547,(R Z7177 u77 77),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R Z7301 u77 77),Z35⟩,⟨(R u117 Z1069 117),(R (R Z5344 u32 32) u96 96),(R (R Z7815 u47 47) u116 116),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6074,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),Z6889,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4264 u32 32) u96 96),Z7424,(R u78 Z262 78)⟩,⟨Z1181,(R (R Z5505 u91 91) u120 120),Z1181,Z1181⟩,⟨(R u121 Z2112 121),(R Z6338 u47 47),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3015 57),Z7001,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4464 u32 32) u96 96),Z7546,(R u15 Z512 15)⟩,⟨Z1367,(R (R Z5615 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2267 u60 60),(R Z6565 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3341,(R Z7094 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z864,(R (R Z5116 u32 32) u96 96),(R Z7672 u64 64),Z864⟩,⟨(R u65 Z1689 65),(R Z5749 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2660 u116 116),Z6758,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3594,Z7197,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,(R Z7338 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z5376,(R (R Z7842 u64 64) u116 116),Z1108⟩,⟨Z2000,Z6142,Z2000,Z2000⟩,⟨(R Z2883 u64 64),Z6911,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4344 u91 91) u112 112),Z7447,(R u4 Z335 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5528 u102 102) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2158 u46 46),Z6410,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3101 124),(R Z7026 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4556,(R Z7576 u116 116),(R u4 Z564 4)⟩,⟨Z1471,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1471,Z1471⟩,⟨(R u110 Z2323 110),Z6630,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3410,Z7120,Z3410,Z3410⟩⟩,⟨⟨Z916,(R (R Z5195 u32 32) u96 96),(R Z7710 u116 116),Z916⟩,⟨Z1741,(R Z5803 u120 120),Z1741,Z1741⟩,⟨(R u53 Z2722 53),Z6786,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3649,(R Z7224 u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R (R Z7368 u77 77) u116 116),(R u68 Z162 68)⟩,⟨Z1129,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1129,Z1129⟩,⟨Z2023,Z6206,Z2023,Z2023⟩,⟨(R u121 Z2936 121),Z6934,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4426 u32 32) u96 96),(R Z7473 u64 64),(R u68 Z373 68)⟩,⟨Z1301,(R Z5566 u112 112),Z1301,Z1301⟩,⟨Z2191,Z6466,Z2191,Z2191⟩,⟨(R (R Z3182 u46 46) u64 64),Z7047,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4632,Z7613,(R u78 Z690 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5657 u102 102),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6686 u64 64),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3491,(R Z7150 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R Z7753 u64 64),(R u4 Z973 4)⟩,⟨Z1797,Z5914,Z1797,Z1797⟩,⟨(R u117 Z2742 117),Z6824,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3718,Z7248,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7281 u116 116),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z5302,(R (R Z7795 u47 47) u64 64),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R Z6026 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),(R Z6866 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4202 u32 32) u96 96),Z7402,(R u65 Z207 65)⟩,⟨Z1165,(R Z5472 u91 91),Z1165,Z1165⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R Z6290 u64 64) u77 77),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6977,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4446 u32 32) u96 96),(R Z7511 u64 64),(R Z461 u14 14)⟩,⟨Z1338,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1338,Z1338⟩,⟨Z2238,Z6537,Z2238,Z2238⟩,⟨Z3258,Z7074,Z3258,Z3258⟩⟩,⟨⟨Z758,(R Z4719 u120 120),Z7645,Z758⟩,⟨(R u15 Z1570 15),(R Z5725 u112 112),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2607 u116 116),Z6740,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3566,(R Z7182 u77 77),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R Z7308 u77 77),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R (R (R Z5348 u32 32) u96 96) u120 120),(R Z7821 u116 116),Z1082⟩,⟨(R u117 Z1917 117),(R Z6094 u116 116),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),Z6895,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4288 u112 112),Z7429,(R u15 Z290 15)⟩,⟨Z1192,(R (R Z5512 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u121 Z2121 121),Z6350,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3036 121),Z7009,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4468 u32 32) u96 96),(R Z7555 u116 116),(R Z543 u91 91)⟩,⟨(R Z1415 u32 32),(R (R Z5619 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u124 Z2276 124),Z6577,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3355,(R Z7104 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z888,(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z7679 u47 47),Z888⟩,⟨(R u65 Z1700 65),(R (R Z5770 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z6765 u77 77),Z2667,Z2667⟩,⟨Z3603,Z7203,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3839,(R Z7346 u77 77),(R u4 Z146 4)⟩,⟨Z1116,(R Z5386 u120 120),(R (R (R Z7852 u47 47) u64 64) u116 116),Z1116⟩,⟨Z2004,(R Z6162 u116 116),Z2004,Z2004⟩,⟨(R u57 Z2918 57),(R Z6917 u77 77),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4364 u91 91),Z7455,(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5538 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z6425,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7035 u47 47) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4574 u120 120),(R Z7586 u116 116),(R u68 Z580 68)⟩,⟨Z1475,(R (R Z5638 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u110 (R u78 Z2381 78) 110),(R Z6650 u64 64),(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3417,(R Z7127 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z938,(R Z5214 u91 91),(R Z7721 u116 116),Z938⟩,⟨(R Z1761 u102 102),(R Z5822 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2727 53),(R Z6791 u116 116),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3675,Z7230,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R Z7377 u77 77),(R u68 Z166 68)⟩,⟨Z1135,(R Z5425 u91 91),Z1135,Z1135⟩,⟨Z2027,(R Z6222 u47 47),Z2027,Z2027⟩,⟨(R u121 Z2940 121),Z6940,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z384,(R (R Z4430 u32 32) u96 96),(R Z7478 u64 64),Z384⟩,⟨Z1310,Z5575,Z1310,Z1310⟩,⟨(R Z2212 u47 47),(R Z6482 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u110 Z3203 110),(R Z7052 u64 64),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z4648,(R Z7621 u116 116),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1532 78),(R Z5679 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6713,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,(R Z7160 u47 47),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5251 u102 102) u112 112),(R Z7758 u64 64),(R u4 Z982 4)⟩,⟨Z1808,Z5962,Z1808,Z1808⟩,⟨(R u117 Z2747 117),Z6833,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3725,(R Z7256 u64 64),Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35932 ok35932)
