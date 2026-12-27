import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s25369 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117656804573262) (lf 90119) (lf 90119)) (node (lf 34637770711055) (lf 1035953265466703968) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191327264458147414166) (lf 792714902304587796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7986667575)) (node (node (lf 13624270987) (lf 98967589650476) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296204436) (lf 1022425976996937748) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8523604055) (lf 7969849208440028119066) (lf 8523604055) (lf 8523604055)) (lf 3178773)) (node (node (lf 14698111123) (lf 1144013269854765108) (lf 14698111123) (lf 14698111123)) (node (lf 5033746499) (lf 1044959920468590648) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 8117450199120411656248) (lf 136904835916005) (lf 136904835916005)) (lf 3211601)) (node (node (lf 783718705347707014) (lf 117660227125306) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1062970471896088716) (lf 81373390077966) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 7449731119) (lf 3219847))) (node (node (node (lf 1335435) (lf 688135) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715618958) (lf 9372026979807314968678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762043081) (lf 118757188632596) (lf 136903762043081) (lf 136903762043081)) (lf 136905775325369)) (node (node (lf 1140973581) (lf 9371927868729675431980) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136281) (lf 1022435872735952918) (lf 66524279136281) (lf 66524279136281)) (node (lf 811043) (lf 8191147092427720228900) (lf 811043) (lf 811043)) (lf 3260711)) (node (node (lf 4228079631) (lf 8855464075059188760628) (lf 4228079631) (lf 4228079631)) (node (lf 98530627489893313900199942) (lf 16845930564) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150634525732254580904) (lf 13288128572) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342681)) (node (node (lf 11342766245) (lf 981902372551442510) (lf 11342766245) (lf 11342766245)) (node (lf 12396716465226540187664) (lf 6493992582353198022670) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1085498367919587504) (lf 95666572099630))) (node (node (node (lf 188423) (lf 1106016) (lf 188423) (lf 188423)) (node (lf 1080961229026328744) (lf 1022421578413490188) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122610379350171) (lf 91269531746326) (lf 122610379350171) (lf 122610379350171)) (lf 2056411)) (node (node (lf 12013723795) (lf 9371756733043346669614) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 1022408385884373028) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8707908163813707907236) (lf 101166210285606) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359031)) (node (node (lf 11476983971) (lf 1144016568389681206) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 14898978910) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 118760409858116) (lf 2056429) (lf 2056429)) (lf 3424613)) (node (node (lf 11611234467) (lf 786516) (lf 11611234467) (lf 11611234467)) (node (lf 51132995624981) (lf 9529950222) (lf 51132995624981) (lf 51132995624981)) (lf 2007219) (lf 1144013269854748677))) (node (node (node (lf 79791760605869320014184452) (lf 16107217008) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538661720085) (lf 124804099702798) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701915) (lf 108861718052886) (lf 69825498701915) (lf 69825498701915)) (lf 3416479)) (node (node (lf 84023517546404981246148614) (lf 8486529190285791756334) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309039) (lf 972868787232243750) (lf 4228309039) (lf 4228309039)) (node (lf 9076870067985174806694) (lf 11811651632) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244349)) (node (node (lf 125905692598437) (lf 1144039658134208566) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107521035) (lf 747674507984289804) (lf 6107521035) (lf 6107521035)) (node (lf 16175177957) (lf 127557845188696) (lf 16175177957) (lf 16175177957)) (lf 3441009)) (node (node (lf 97318390292645) (lf 9371927891819419615318) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215052822) (lf 127552879132686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7852564565) (lf 1105974)))) (node (node (node (node (lf 286731) (lf 136348368306254) (lf 286731) (lf 286731)) (node (lf 97318524510375) (lf 15435874400) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798001593970114710) (lf 7231952420594004721684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783975)) (node (node (lf 1206988890263601156) (lf 837764093925867564) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 31339772698647) (lf 15234924564) (lf 31339772698647) (lf 31339772698647)) (node (lf 139652943790294) (lf 114359544709146) (lf 139652943790294) (lf 139652943790294)) (lf 3293461)) (node (node (lf 981886983751221386) (lf 102266661453876) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 124807857881148) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915977) (lf 114361557975096) (lf 136904835915977) (lf 136904835915977)) (lf 3424597)) (node (node (lf 1035923583015338118) (lf 1144016568389992506) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232238784527) (lf 7305586271203111387150) (lf 52232238784527) (lf 52232238784527)) (lf 17114718439) (lf 3408255))) (node (node (node (lf 1597603) (lf 1035945571099918422) (lf 1597603) (lf 1597603)) (node (lf 11215841098488869093392) (lf 136355548954736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354006221000) (lf 6493947550754970746902) (lf 136354006221000) (lf 136354006221000)) (lf 136904835801273)) (node (node (lf 5435957261) (lf 125355869110316) (lf 5435957261) (lf 5435957261)) (node (lf 12416622761) (lf 15234940950) (lf 12416622761) (lf 12416622761)) (node (lf 1859747) (lf 101166076067876) (lf 1859747) (lf 1859747)) (lf 3359023)) (node (node (lf 6375530511) (lf 8855473082258443518004) (lf 6375530511) (lf 6375530511)) (node (lf 127008023044291) (lf 1044959921408114758) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 14764703804) (lf 893027) (lf 893027)) (lf 3473755)) (node (node (lf 11879653541) (lf 14630469710) (lf 11879653541) (lf 11879653541)) (node (lf 5839167571) (lf 8191102044336818536462) (lf 5839167571) (lf 5839167571)) (lf 1085497268139327664) (lf 11678031918))) (node (node (node (lf 1237127) (lf 1117018059967332359) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 1022435872064864268) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 828744798835245078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093884496544902529086)) (node (node (lf 7748434236364146507923) (lf 102266258800686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 1022421580024102948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273252903) (lf 7969885243834116915238) (lf 57731273252903) (lf 57731273252903)) (lf 3506487)) (node (node (lf 1351717) (lf 139646433083446) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 6051171644292049518604) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 8191327255104513048646) (lf 2056431) (lf 2056431)) (lf 3424615)) (node (node (lf 12550791339) (lf 15301640276) (lf 12550791339) (lf 12550791339)) (node (lf 48933972254741) (lf 8191210130727875624974) (lf 48933972254741) (lf 48933972254741)) (lf 2023603) (lf 9060335670))) (node (node (node (lf 1384581) (lf 1144050653720461432) (lf 1384581) (lf 1384581)) (node (lf 93091568025196665124454420) (lf 1022438071222370318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338135) (lf 8191345243114743496726) (lf 6510338135) (lf 6510338135)) (lf 3178761)) (node (node (lf 1677910037) (lf 9371972905825460846638) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 1022418282294476848) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498697) (lf 108863462883376) (lf 57731273498697) (lf 57731273498697)) (lf 3178821)) (node (node (lf 8412490009117514285188) (lf 1144046255204073526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504387) (lf 96766418878476) (lf 14698504387) (lf 14698504387)) (lf 15906676909) (lf 3359091)) (node (node (lf 130303739076749) (lf 125358687682646) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748119) (lf 82473304375316) (lf 119311441748119) (lf 119311441748119)) (lf 16712114357) (lf 102263641718842)))) (node (node (node (node (lf 1204357) (lf 139647037456462) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 126459138850916) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106603545) (lf 855765297222090772) (lf 48934106603545) (lf 48934106603545)) (lf 2039929)) (node (node (lf 1417357) (lf 963864884029276204) (lf 1417357) (lf 1417357)) (node (lf 93696104703966975552176150) (lf 1022408384944848918) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332690018385) (lf 122056126218266) (lf 53332690018385) (lf 53332690018385)) (lf 3277079)) (node (node (lf 10403094669) (lf 1026919677798547508) (lf 10403094669) (lf 10403094669)) (node (lf 11953940559313576148996) (lf 1859644) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789388457) (lf 8191345261806441168952) (lf 132506789388457) (lf 132506789388457)) (lf 3424599)) (node (node (lf 3825541159) (lf 131953878499386) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 82472901722126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129454063665) (lf 3539327))) (node (node (node (lf 303109) (lf 14630469637) (lf 303109) (lf 303109)) (node (lf 132503030849709) (lf 1022398488668962828) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133398278171) (lf 8191048005539336503318) (lf 51133398278171) (lf 51133398278171)) (lf 9187586568371679461560)) (node (node (lf 1812111379) (lf 131952938975276) (lf 1812111379) (lf 1812111379)) (node (lf 136351858458792) (lf 1022418280818081818) (lf 136351858458792) (lf 136351858458792)) (node (lf 107598678076773038304280612) (lf 11006345252) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506479)) (node (node (lf 1288081174635429902) (lf 9150666023434607001652) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 1035945575462789254) (lf 990910671921840216) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909387) (lf 7969885257028256448574) (lf 909387) (lf 909387)) (lf 3342685)) (node (node (lf 15637815465) (lf 15301640270) (lf 15637815465) (lf 15637815465)) (node (lf 14430134467) (lf 7674638246268285353998) (lf 14430134467) (lf 14430134467)) (lf 811091) (lf 98964972421172))) (node (node (node (lf 204807) (lf 1144039658738401380) (lf 204807) (lf 204807)) (node (lf 12148170899) (lf 15234859020) (lf 12148170899) (lf 12148170899)) (node (lf 1810525) (lf 990874387568099350) (lf 1810525) (lf 1810525)) (lf 140204310257855)) (node (node (lf 10182981044251920580612) (lf 963865983540953134) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 173726931255340) (lf 1044959919126413348) (lf 173726931255340) (lf 173726931255340)) (node (lf 131407277777095) (lf 8191345251910836518950) (lf 131407277777095) (lf 131407277777095)) (lf 3277113)) (node (node (lf 88255274414891845003001860) (lf 1117010363385823286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399365) (lf 78074720927756) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 127556637229126) (lf 1859755) (lf 1859755)) (lf 3359083)) (node (node (lf 6862972516324592599178) (lf 15435874388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102762974726248130400632852) (lf 108861181181966) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1859795) (lf 9060483126))) (node (node (node (lf 1138699) (lf 17046683655) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 16845488142) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232909938767) (lf 90170288537626) (lf 52232909938767) (lf 52232909938767)) (lf 3293449)) (node (node (lf 5972893717) (lf 9371981913024715604014) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044462) (lf 1022431476434206768) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243881) (lf 120958090969136) (lf 62129454243881) (lf 62129454243881)) (lf 3342661)) (node (node (lf 1368103) (lf 102260219166778) (lf 1368103) (lf 1368103)) (node (lf 14027366541) (lf 9395732492) (lf 14027366541) (lf 14027366541)) (lf 8523751535) (lf 3506547)) (node (node (lf 1062946280693907596) (lf 136353804124246) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 738671706776043540) (lf 135804250415303) (lf 135804250415303)) (lf 8121147495) (lf 1026922978682372154)))) (node (node (node (node (lf 1204359) (lf 136348368306260) (lf 1204359) (lf 1204359)) (node (lf 7010555477762724118670) (lf 136354743648356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103971162662587912732344344) (lf 9932603412) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 13872496543863466164312)) (node (node (lf 95667109314694) (lf 11543412780) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772813353) (lf 855766399216762902) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401457348688) (lf 7305658340891777351716) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457315)) (node (node (lf 120956615032972) (lf 119858847760436) (lf 120956615032972) (lf 120956615032972)) (node (lf 15369576645) (lf 15235268670) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803241) (lf 12751192124) (lf 136905372803241) (lf 136905372803241)) (lf 3178841)) (node (node (lf 7046766629) (lf 117653516222542) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192783) (lf 8117261024846317568014) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488242360368) (lf 11543830572))) (node (node (node (lf 1351813) (lf 126452897726560) (lf 1351813) (lf 1351813)) (node (lf 11879686313) (lf 1022408384273760268) (lf 11879686313) (lf 11879686313)) (node (lf 104576584825608357357895706) (lf 7969732112650693017622) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1040507)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665770) (lf 1022431474957811738) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 128108474179749) (lf 122056797306916) (lf 128108474179749) (lf 128108474179749)) (lf 3375413)) (node (node (lf 87650737709102135901454371) (lf 139650057355316) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973286983) (lf 14496325720) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 118760007204926) (lf 614443) (lf 614443)) (lf 3490145)) (node (node (lf 3154485291) (lf 17046683726) (lf 3154485291) (lf 3154485291)) (node (lf 981902380672499858) (lf 8117396132835138928654) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023669) (lf 1035926879268028468))) (node (node (node (lf 335889) (lf 15436128358) (lf 335889) (lf 335889)) (node (lf 1482805) (lf 1022407284896333838) (lf 1482805) (lf 1482805)) (node (lf 1810651) (lf 104463671476246) (lf 1810651) (lf 1810651)) (lf 1148555359906676926)) (node (node (lf 98966046916740) (lf 9150548926545760272430) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823216705591) (lf 124805710315558) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 8191183127821809025072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440955)) (node (node (lf 125905424130211) (lf 139646433230902) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638077641) (lf 8117243009348296425484) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023323630321834) (lf 122059750096976) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539307)) (node (node (lf 33538393350157) (lf 16643981396) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106488855) (lf 118756785979406) (lf 48934106488855) (lf 48934106488855)) (lf 2007157) (lf 136348368306230))) (node (node (node (lf 9597722763) (lf 6862999537914772619308) (lf 9597722763) (lf 9597722763)) (node (lf 1098979476296319140) (lf 1022408384810631188) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087631) (lf 7674674281662374150170) (lf 6376087631) (lf 6376087631)) (lf 3260685)) (node (node (lf 3959644171) (lf 9372062977818008420398) (lf 3959644171) (lf 3959644171)) (node (lf 1515697) (lf 124806918275128) (lf 1515697) (lf 1515697)) (node (lf 62129454227497) (lf 990893079265771576) (lf 62129454227497) (lf 62129454227497)) (lf 3408207)) (node (node (lf 96218610196643) (lf 1080966172667183162) (lf 96218610196643) (lf 96218610196643)) (node (lf 1062970472298791108) (lf 120955675049996) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 7449927759) (lf 3424633)) (node (node (lf 26941189349391) (lf 126458467762266) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609976533143) (lf 90169885884436) (lf 122609976533143) (lf 122609976533143)) (lf 8523800663) (lf 12483338298))))) (node (node (node (node (node (lf 155655) (lf 119855827861582) (lf 155655) (lf 155655)) (node (lf 91277957943850287122169894) (lf 1080989262411497568) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061571222) (lf 8191147083631627206676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114800375)) (node (node (lf 7453250302387237781643) (lf 9371756731943835041836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930791) (lf 1022435872601735188) (lf 34638441930791) (lf 34638441930791)) (node (lf 8523604047) (lf 8191210137324945391642) (lf 8523604047) (lf 8523604047)) (lf 3195157)) (node (node (lf 12550627467) (lf 7896044232040197341236) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 15235219512) (lf 13356277955) (lf 13356277955)) (node (lf 128108608659657) (lf 7674737348549831868472) (lf 128108608659657) (lf 128108608659657)) (lf 3244369)) (node (node (lf 8486285992611741450374) (lf 9371909862027747311674) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970472298741900) (lf 5682272792713718054926) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16175194343) (lf 3416479))) (node (node (node (lf 1597579) (lf 1106004) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 136354877866086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564376776) (lf 120956211920916) (lf 14564376776) (lf 14564376776)) (lf 136905641238745)) (node (node (lf 3288473615) (lf 1080958476085887020) (lf 3288473615) (lf 3288473615)) (node (lf 11511025036863824265240) (lf 1022438071759241238) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876195) (lf 96768029491236) (lf 1876195) (lf 1876195)) (lf 3375405)) (node (node (lf 6375563279) (lf 9150611980239078457396) (lf 6375563279) (lf 6375563279)) (node (lf 98531217821732469624815622) (lf 1022431477910601798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579047833768) (lf 13959299132) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359067)) (node (node (lf 11879653543) (lf 1117010363385823310) (lf 11879653543) (lf 11879653543)) (node (lf 16174948553) (lf 738668408241160206) (lf 16174948553) (lf 16174948553)) (lf 8892402629997261095088) (lf 1080959575597105157))) (node (node (node (lf 319495) (lf 139647037456480) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 1022424876948422668) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 7010555464011580047382) (lf 122610245066907) (lf 122610245066907)) (lf 2056379)) (node (node (lf 14161207443) (lf 837765192095285294) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 747687706351681572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003056068993060733092) (lf 990883183661121574) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408183)) (node (node (lf 12013854883) (lf 5637783606) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 15235530846) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 120959433146436) (lf 1941707) (lf 1941707)) (lf 3457381)) (node (node (lf 12550774955) (lf 1035953265466703956) (lf 12550774955) (lf 12550774955)) (node (lf 46734814781461) (lf 7674701296663068655630) (lf 46734814781461) (lf 46734814781461)) (lf 2056439) (lf 1144013270325116980))) (node (node (node (lf 1106053) (lf 16107233392) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337380) (lf 1022425976594284558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338139) (lf 7969930271034297679894) (lf 6510338139) (lf 6510338139)) (lf 3514795)) (node (node (lf 10134634630) (lf 8855464071760653877294) (lf 10134634630) (lf 10134634630)) (node (lf 69823216672815) (lf 1044959919260631078) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 104465416306736) (lf 1908841) (lf 1908841)) (lf 3309885)) (node (node (lf 125906229469349) (lf 1117019159478976566) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 91268860657676) (lf 1663171) (lf 1663171)) (node (lf 1974509) (lf 122060555403356) (lf 1974509) (lf 1974509)) (lf 3457393)) (node (node (lf 95119232770189) (lf 1035945568885276758) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038389123694614) (lf 6051207677487115059220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7852564533) (lf 139646903238710)))) (node (node (node (node (lf 548875) (lf 136348502523982) (lf 548875) (lf 548875)) (node (lf 97318524510351) (lf 16107044960) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777753) (lf 7969822183543728963604) (lf 1777753) (lf 1777753)) (lf 17114783959)) (node (node (lf 1206988890464952324) (lf 8855274919476792344620) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 34638307581975) (lf 16845537300) (lf 34638307581975) (lf 34638307581975)) (node (lf 17047478490) (lf 118757591285786) (lf 17047478490) (lf 17047478490)) (lf 3326229)) (node (node (lf 1269909) (lf 9371783757939645825076) (lf 1269909) (lf 1269909)) (node (lf 8338874188302428700867) (lf 124809065988156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915945) (lf 8117540271112959230008) (lf 136904835915945) (lf 136904835915945)) (lf 3490133)) (node (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 7969669057857863204878) (lf 43435743043599) (lf 43435743043599)) (lf 16040911023) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 1117010364258517078) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11216124826914795094032) (lf 139654083887216) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16644776136) (lf 7010456384819777716246) (lf 16644776136) (lf 16644776136)) (lf 1121531563521933528)) (node (node (lf 5436219409) (lf 9371972904725949218860) (lf 5436219409) (lf 5436219409)) (node (lf 16711622837) (lf 1022407285701640218) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 855774093315112996) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 6375858199) (lf 9150620987438333214772) (lf 6375858199) (lf 6375858199)) (node (lf 963880284776317062) (lf 15235334214) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893003) (lf 14898937916) (lf 893003) (lf 893003)) (lf 3490139)) (node (node (lf 12416524453) (lf 1144034160575987790) (lf 12416524453) (lf 12416524453)) (node (lf 6107603027) (lf 91268994875406) (lf 6107603027) (lf 6107603027)) (lf 974947) (lf 11678048302))) (node (node (node (lf 1368199) (lf 15301910628) (lf 1368199) (lf 1368199)) (node (lf 3959840787) (lf 1022438071088152588) (lf 3959840787) (lf 3959840787)) (node (lf 9224371956933029609626) (lf 7674674279463350894614) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14093884496544902398014)) (node (node (lf 1220629) (lf 9371783754641110941742) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 1022425978070679588) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798918) (lf 108862791794726) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522871)) (node (node (lf 55528894341157) (lf 688182) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 6493893502061884063756) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 118760544075846) (lf 1958091) (lf 1958091)) (lf 3457383)) (node (node (lf 11745452171) (lf 1144039658134208596) (lf 11745452171) (lf 11745452171)) (node (lf 51132995510293) (lf 104463134605326) (lf 51132995510293) (lf 51132995510293)) (lf 2056419) (lf 8926167094))) (node (node (node (lf 1646725) (lf 1144050653854679160) (lf 1646725) (lf 1646725)) (node (lf 101716973740197) (lf 1022439170734014478) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825498701903) (lf 120956346138646) (lf 69825498701903) (lf 69825498701903)) (lf 3211529)) (node (node (lf 3825410071) (lf 8855473078959908634670) (lf 3825410071) (lf 3825410071)) (node (lf 17114325179) (lf 124806381404208) (lf 17114325179) (lf 17114325179)) (node (lf 57731273498665) (lf 114361021104176) (lf 57731273498665) (lf 57731273498665)) (lf 3195205)) (node (node (lf 8412526037914533249156) (lf 16643981366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698504331) (lf 8117396131735627300876) (lf 14698504331) (lf 14698504331)) (lf 1941677) (lf 3391859)) (node (node (lf 792728653582860428) (lf 8855473100950141190230) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881991) (lf 84672327663636) (lf 122610110881991) (lf 122610110881991)) (lf 16443547829) (lf 102263507550266)))) (node (node (node (node (lf 1335429) (lf 117656670355540) (lf 1335429) (lf 1335429)) (node (lf 105015240155279) (lf 9371981942711529554020) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526963769431) (lf 882786895388966932) (lf 66526963769431) (lf 66526963769431)) (lf 66528440295481)) (node (node (lf 1171471) (lf 981879282807193644) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 1022413882503069718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555800657) (lf 127553684439066) (lf 53332555800657) (lf 53332555800657)) (lf 3293463)) (node (node (lf 1220749) (lf 1080962874132299828) (lf 1220749) (lf 1220749)) (node (lf 97926681115941660810297348) (lf 2056252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899593) (lf 120958627840056) (lf 136904835899593) (lf 136904835899593)) (lf 3473751)) (node (node (lf 7046766631) (lf 9372026955618059157562) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929432590) (lf 6493947546356924235790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13577312605488510992464) (lf 8926167047))) (node (node (node (lf 565253) (lf 14630821978) (lf 565253) (lf 565253)) (node (lf 11879702697) (lf 1022399588180606988) (lf 11879702697) (lf 11879702697)) (node (lf 50033349713947) (lf 84672461881366) (lf 50033349713947) (lf 50033349713947)) (lf 1121531562716496056)) (node (node (lf 5570207763) (lf 9372026947921477763116) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 124804905009178) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 7231979450987862016036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522863)) (node (node (lf 10551960982613441822734) (lf 131953475846196) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1646665) (lf 1022438076188426328) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 108864402407486) (lf 909355) (lf 909355)) (lf 3318163)) (node (node (lf 15637881001) (lf 15435874382) (lf 15637881001) (lf 15637881001)) (node (lf 14430134419) (lf 96766553096206) (lf 14430134419) (lf 14430134419)) (lf 811059) (lf 98961684070407))) (node (node (node (lf 598023) (lf 1080990363332509798) (lf 598023) (lf 598023)) (node (lf 12550824099) (lf 1022398488803180558) (lf 12550824099) (lf 12550824099)) (node (lf 53332555817045) (lf 10066821142) (lf 53332555817045) (lf 53332555817045)) (lf 1148555360443678942)) (node (node (lf 83418980840614172431630340) (lf 1116988373153251374) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564735) (lf 15235055652) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 122056931524646) (lf 131407277777063) (lf 131407277777063)) (lf 3309881)) (node (node (lf 88255274414894044026257412) (lf 14362001462) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14564270277) (lf 666609714691473420) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 8191327260602071187536) (lf 2056395) (lf 2056395)) (lf 3391851)) (node (node (lf 1417261) (lf 1144040757645852756) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 7969930266636251168782) (lf 1761367) (lf 1761367)) (lf 1859763) (lf 126452763508790))) (node (node (node (lf 1006739467) (lf 17046757502) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 1022399588717477908) (lf 134702591025301) (lf 134702591025301)) (node (lf 69825364451415) (lf 91269800181786) (lf 69825364451415) (lf 69825364451415)) (lf 3326217)) (node (node (lf 5973155865) (lf 131953073193006) (lf 5973155865) (lf 5973155865)) (node (lf 12819308721) (lf 1022435874480783408) (lf 12819308721) (lf 12819308721)) (node (lf 66527500754985) (lf 122057602613296) (lf 66527500754985) (lf 66527500754985)) (lf 3162439)) (node (node (lf 56628540137507) (lf 963872580610670650) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906611409) (lf 104463000387596) (lf 15906611409) (lf 15906611409)) (lf 7584211023) (lf 3252619)) (node (node (lf 1062944631225090188) (lf 139652339056726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 7010501419716539875348) (lf 119311441649815) (lf 119311441649815)) (lf 8121147479) (lf 1035930177802911802)))) (node (node (node (node (lf 1335431) (lf 136347495596039) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651750) (lf 9372063007504822370404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103972048106303450790821912) (lf 104463537258516) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 13872496543863466164280)) (node (node (lf 9597698182) (lf 117659287601196) (lf 9597698182) (lf 9597698182)) (node (lf 31339772813337) (lf 1022425977131155478) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585320401457315920) (lf 6789194542823244169252) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195173)) (node (node (lf 1812127759) (lf 1080962874132398132) (lf 1812127759) (lf 1812127759)) (node (lf 1026930679425286276) (lf 16845881406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063176) (lf 972885277557686332) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211609)) (node (node (lf 3825606697) (lf 119852807913550) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192777) (lf 8191048001141289992206) (lf 62128917192777) (lf 62128917192777)) (lf 13577312604388730732592) (lf 95666571755566))) (node (node (node (lf 1613957) (lf 786437) (lf 1613957) (lf 1613957)) (node (lf 132503030833321) (lf 1022413881831981068) (lf 132503030833321) (lf 132503030833321)) (node (lf 104576584816600607743361050) (lf 90170020102166) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1007707)) (node (node (lf 12013707411) (lf 810743594062610478) (lf 12013707411) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 1022435873004388378) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134705543946405) (lf 8191147093527231856678) (lf 134705543946405) (lf 134705543946405)) (lf 3391797)) (node (node (lf 11208532131) (lf 102259816349750) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 15235481688) (lf 7047028807) (lf 7047028807)) (node (lf 109412288176133264657432618) (lf 120959030493246) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3514795)) (node (node (lf 3959791659) (lf 1026938369496236116) (lf 3959791659) (lf 3959791659)) (node (lf 48933972369477) (lf 8560117990604973473806) (lf 48933972369477) (lf 48933972369477)) (lf 2056437) (lf 1116991671687872519))) (node (node (node (lf 598033) (lf 15436144742) (lf 598033) (lf 598033)) (node (lf 33538930286629) (lf 1022408384407977998) (lf 33538930286629) (lf 33538930286629)) (node (lf 1826911) (lf 7969876227838769135638) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)) (node (node (lf 3691192343) (lf 117659421818926) (lf 3691192343) (lf 3691192343)) (node (lf 4228341807) (lf 1022421580158320678) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394278) (lf 101166881374256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473723)) (node (node (lf 99517413499043) (lf 1035953265466703926) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638143177) (lf 82472767504396) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 127557308317776) (lf 7584194661) (lf 7584194661)) (lf 3285391)) (node (node (lf 33538124849165) (lf 1144050653250650196) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232641372183) (lf 8191345238716696985614) (lf 52232641372183) (lf 52232641372183)) (lf 8121131109) (lf 442373))) (node (node (node (lf 10403029131) (lf 810742496564248620) (lf 10403029131) (lf 10403029131)) (node (lf 1098979476296319124) (lf 1022413882368851988) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8523604059) (lf 7969822186842263846938) (lf 8523604059) (lf 8523604059)) (lf 3293453)) (node (node (lf 6107389979) (lf 139649654702126) (lf 6107389979) (lf 6107389979)) (node (lf 12752191664) (lf 1022421581366280248) (lf 12752191664) (lf 12752191664)) (node (lf 66527500738601) (lf 12348522552) (lf 66527500738601) (lf 66527500738601)) (lf 3440975)) (node (node (lf 127004935774371) (lf 1116994970223018042) (lf 127004935774371) (lf 127004935774371)) (node (lf 990906280788394124) (lf 122055186694156) (lf 990906280788394124) (lf 990906280788394124)) (lf 7449927727) (lf 3449251)) (node (node (lf 34637904994343) (lf 131956025983066) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804653068439) (lf 8117315071340380995604) (lf 135804653068439) (lf 135804653068439)) (lf 8523800631) (lf 12483354682))))) (node (node (node (node (node (lf 548871) (lf 9060483150) (lf 548871) (lf 548871)) (node (lf 91277957943850287122169870) (lf 15301640288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076770979996205891734) (lf 96766955749396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130791)) (node (node (lf 9887652990688889487364) (lf 1080958476085542956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638441930775) (lf 1022438071625023508) (lf 34638441930775) (lf 34638441930775)) (node (lf 140202699612375) (lf 104463939911706) (lf 140202699612375) (lf 140202699612375)) (lf 3227925)) (node (node (lf 14698111115) (lf 837768493180338228) (lf 14698111115) (lf 14698111115)) (node (lf 14161584323) (lf 16845832248) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803303) (lf 8117459206319666413624) (lf 136905372803303) (lf 136905372803303)) (lf 3260753)) (node (node (lf 1035920284480454790) (lf 119859250413626) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232238784583) (lf 6493929531958414721038) (lf 52232238784583) (lf 52232238784583)) (lf 17114734831) (lf 3359103))) (node (node (node (lf 1335443) (lf 139646903238740) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 9372063008604333998182) (lf 1450033) (lf 1450033)) (node (lf 16644776150) (lf 122055723565076) (lf 16644776150) (lf 16644776150)) (lf 136905641238713)) (node (node (lf 5435957263) (lf 11543511084) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289750265880) (lf 1022439171270885398) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1892579) (lf 7010591500505180471332) (lf 1892579) (lf 1892579)) (lf 3440941)) (node (node (lf 6375858203) (lf 125356405981236) (lf 6375858203) (lf 6375858203)) (node (lf 118210990497987) (lf 1022435875957178438) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150666052578913616040) (lf 990910671452045372) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391835)) (node (node (lf 12416524455) (lf 14362001486) (lf 12416524455) (lf 12416524455)) (node (lf 16107839688) (lf 8560027918612425900046) (lf 16107839688) (lf 16107839688)) (lf 1085498367919390896) (lf 1080959575597105159))) (node (node (node (lf 581639) (lf 1035953267547095140) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 1022425976460066828) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 8191147084731138834454) (lf 122610245001371) (lf 122610245001371)) (lf 2089087)) (node (node (lf 12013756563) (lf 95662746550318) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998013082) (lf 1022418281489170468) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074083391570215076) (lf 11140562982) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567)) (node (node (lf 12013887651) (lf 117653516173366) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 15571116136) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 122058944790596) (lf 1941675) (lf 1941675)) (lf 3359079)) (node (node (lf 11611234443) (lf 1080989262411497556) (lf 11611234443) (lf 11611234443)) (node (lf 51133264076869) (lf 7969849201842958352398) (lf 51133264076869) (lf 51133264076869)) (lf 2023651) (lf 102263641554998))) (node (node (node (lf 1384583) (lf 16644087928) (lf 1384583) (lf 1384583)) (node (lf 93091568025198314593337364) (lf 1022431474152505358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690001999) (lf 114359276273686) (lf 53332690001999) (lf 53332690001999)) (lf 3547567)) (node (node (lf 14362534022) (lf 9150611976940543574062) (lf 14362534022) (lf 14362534022)) (node (lf 8523341879) (lf 15235072038) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243941) (lf 8117450194722365145136) (lf 62129454243941) (lf 62129454243941)) (lf 3350935)) (node (node (lf 125906229502117) (lf 15435874358) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794251) (lf 8117360102938608271372) (lf 1794251) (lf 1794251)) (node (lf 16175177901) (lf 127558113624156) (lf 16175177901) (lf 16175177901)) (lf 3482023)) (node (node (lf 97318390243469) (lf 14362083414) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110882003) (lf 6789077440436839301140) (lf 122610110882003) (lf 122610110882003)) (lf 7852433461) (lf 139647037456438)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1089614) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155303) (lf 16643981408) (lf 105015240155303) (lf 105015240155303)) (node (lf 53332287348821) (lf 8117396136133673811988) (lf 53332287348821) (lf 53332287348821)) (lf 16577781975)) (node (node (lf 11610988683) (lf 102266124582956) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855654) (lf 1022401787874983958) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17047478486) (lf 8191345245313766752282) (lf 17047478486) (lf 17047478486)) (lf 3162391)) (node (node (lf 1269901) (lf 12080234548) (lf 1269901) (lf 1269901)) (node (lf 1613893) (lf 124809334456380) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 8191327247407931654200) (lf 136905372803301) (lf 136905372803301)) (lf 3359063)) (node (node (lf 2751782949) (lf 9371972912422530613306) (lf 2751782949) (lf 2751782949)) (node (lf 52232104501263) (lf 8117243010447808053262) (lf 52232104501263) (lf 52232104501263)) (lf 17114718383) (lf 3473791))) (node (node (node (lf 106501) (lf 14362386518) (lf 106501) (lf 106501)) (node (lf 11216124826914660876304) (lf 139654620758136) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 7969687076654419230742) (lf 1794139) (lf 1794139)) (lf 1121531563521933496)) (node (node (lf 1204243) (lf 126455380754476) (lf 1204243) (lf 1204243)) (node (lf 136901614280873) (lf 1022408385213284378) (lf 136901614280873) (lf 136901614280873)) (node (lf 57731139018789) (lf 990882084149493796) (lf 57731139018789) (lf 57731139018789)) (lf 3440943)) (node (node (lf 6375858191) (lf 126455917625396) (lf 6375858191) (lf 6375858191)) (node (lf 1035937878814244998) (lf 16845946950) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 892971) (lf 15570108476) (lf 892971) (lf 892971)) (lf 3539291)) (node (node (lf 15637749925) (lf 786510) (lf 15637749925) (lf 15637749925)) (node (lf 6107619411) (lf 792711603769704462) (lf 6107619411) (lf 6107619411)) (lf 974931) (lf 1144009971790233646))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (node (lf 12550840499) (lf 1022439170599796748) (lf 12550840499) (lf 12550840499)) (node (lf 9224362949183415074970) (lf 7969822184643240591382) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14093884496544365527102)) (node (node (lf 46732801155093) (lf 11677581358) (lf 46732801155093) (lf 46732801155093)) (node (lf 1423171021246464044) (lf 1022435873675477028) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 108203214782563847118798886) (lf 114360350015526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809)) (node (node (lf 88253503491431971867082756) (lf 139646433132598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270279) (lf 639588116927201292) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 120959567364166) (lf 1958059) (lf 1958059)) (lf 3506535)) (node (node (lf 12550758563) (lf 1080990361923141716) (lf 12550758563) (lf 12550758563)) (node (lf 64327135043605) (lf 107761669537806) (lf 64327135043605) (lf 64327135043605)) (lf 2056403) (lf 117656670355510))) (node (node (node (lf 1646761) (lf 17046683653) (lf 1646761) (lf 1646761)) (node (lf 99517816152213) (lf 1044959917650018318) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338127) (lf 122055857782806) (lf 6510338127) (lf 6510338127)) (lf 3227913)) (node (node (lf 5972893719) (lf 9150620984139798331438) (lf 5972893719) (lf 5972893719)) (node (lf 17114325167) (lf 1022424879364341808) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642343) (lf 118759067680816) (lf 66528037642343) (lf 66528037642343)) (lf 3227973)) (node (node (lf 8412526040113556504708) (lf 1144050653250650166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832771269) (lf 101164465455116) (lf 14832771269) (lf 14832771269)) (lf 1957999) (lf 3424627)) (node (node (lf 1062946280693907620) (lf 126458199326806) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804653084887) (lf 6125057704176870785044) (lf 135804653084887) (lf 135804653084887)) (lf 2023543) (lf 963872583764852794)))) (node (node (node (node (lf 1597573) (lf 8926265428) (lf 1597573) (lf 1597573)) (node (lf 131403519221903) (lf 131956697071716) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526963769429) (lf 972858889278554132) (lf 66526963769429) (lf 66526963769429)) (lf 66528305946681)) (node (node (lf 5301985295) (lf 11543363628) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730988573316399126) (lf 1022418280549646358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12986944728738600517712) (lf 747687702123823140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408159)) (node (node (lf 1810581) (lf 12080283700) (lf 1810581) (lf 1810581)) (node (lf 11953940565910847266820) (lf 972881979761164350) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 136904835899561) (lf 122058139484216) (lf 136904835899561) (lf 136904835899561)) (lf 3490135)) (node (node (lf 3288670245) (lf 136351925076026) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644899552838074382) (lf 7010456380421731205134) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13577312605488510992432) (lf 11543085061))) (node (node (node (lf 1155205) (lf 14630469639) (lf 1155205) (lf 1155205)) (node (lf 132503030849705) (lf 1022401787203895308) (lf 132503030849705) (lf 132503030849705)) (node (lf 104576584825608357357961290) (lf 6789140491931134230550) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1121530463204868280)) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399003) (lf 1022421579353014298) (lf 34638710399003) (lf 34638710399003)) (node (lf 130307766132933) (lf 104464611000356) (lf 130307766132933) (lf 130307766132933)) (lf 3211569)) (node (node (lf 1335331) (lf 9372026952319524274228) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 1022439175700070488) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 7969930293024530235454) (lf 811083) (lf 811083)) (lf 3375457)) (node (node (lf 8560118009301034123428) (lf 16107044942) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698569923) (lf 7674674275065304383502) (lf 14698569923) (lf 14698569923)) (lf 679987) (lf 98965106884660))) (node (node (node (lf 335877) (lf 1080990363466727526) (lf 335877) (lf 335877)) (node (lf 12550824083) (lf 1022399588314824718) (lf 12550824083) (lf 12550824083)) (node (lf 1567305453124927572) (lf 7969849206241004863510) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 1148555360443678910)) (node (node (lf 10182981059645284720644) (lf 11677630510) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638576148527) (lf 16845668388) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 127554489745446) (lf 128108608413863) (lf 128108608413863)) (lf 3359035)) (node (node (lf 88255274414894044227608580) (lf 14630469686) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012101) (lf 81373255860236) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 118761215164496) (lf 2056363) (lf 2056363)) (lf 3457387)) (node (node (lf 33538393350181) (lf 1117024657037197396) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775721031) (lf 114358739402766) (lf 52232775721031) (lf 52232775721031)) (lf 1728691) (lf 126452897726518))) (node (node (node (lf 1812045835) (lf 95669054717996) (lf 1812045835) (lf 1812045835)) (node (lf 134702322458773) (lf 1022401787740766228) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087639) (lf 7010555466210603302938) (lf 6376087639) (lf 6376087639)) (lf 3195149)) (node (node (lf 1269787) (lf 9372026949020989390894) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 15235153968) (lf 1564857) (lf 1564857)) (node (lf 66528037642341) (lf 127555160834096) (lf 66528037642341) (lf 66528037642341)) (lf 3211591)) (node (node (lf 56628540203047) (lf 12482887738) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906611397) (lf 114358605185036) (lf 15906611397) (lf 15906611397)) (lf 7584210991) (lf 3375481)) (node (node (lf 1062946280693858444) (lf 14630518874) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804250415255) (lf 7231862348601457147924) (lf 135804250415255) (lf 135804250415255)) (lf 8121147447) (lf 1116994971095728186)))) (node (node (node (node (lf 1597575) (lf 688133) (lf 1597575) (lf 1597575)) (node (lf 8781442908838841073806) (lf 139653278580836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103972048137830297584074776) (lf 107762072190996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 13872496543863466033208)) (node (node (lf 95667109314694) (lf 981879283209945132) (lf 95667109314694) (lf 95667109314694)) (node (lf 66524279136309) (lf 1022431474689376278) (lf 66524279136309) (lf 66524279136309)) (node (lf 827491) (lf 792723698397610020) (lf 827491) (lf 827491)) (lf 3260709)) (node (node (lf 4228079639) (lf 12080382004) (lf 4228079639) (lf 4228079639)) (node (lf 1630279) (lf 1022425980218163268) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 990899676335603772) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277145)) (node (node (lf 7046832169) (lf 136347495596110) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192721) (lf 84671925010446) (lf 62128917192721) (lf 62128917192721)) (lf 132506789224625) (lf 837765197262700590))) (node (node (node (lf 1105927) (lf 1089632) (lf 1105927) (lf 1105927)) (node (lf 16174686381) (lf 1022418279878557708) (lf 16174686381) (lf 16174686381)) (node (lf 104576584825607806998102042) (lf 7969741119849947774998) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1007675)) (node (node (lf 14161191059) (lf 6862999539014284247086) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124557991190806554) (lf 1022438072027676698) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003074085041039229124) (lf 96768163708966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424565)) (node (node (lf 11476967587) (lf 102261024309302) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 14764761180) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 122058542137406) (lf 1958125) (lf 1958125)) (lf 3375461)) (node (node (lf 3959808043) (lf 14362001492) (lf 3959808043) (lf 3959808043)) (node (lf 48933972369429) (lf 101164599672846) (lf 48933972369429) (lf 48933972369429)) (lf 2007267) (lf 12080685108))) (node (node (node (lf 598041) (lf 1144040758115811430) (lf 598041) (lf 598041)) (node (lf 33538930286613) (lf 1022413881966198798) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332690034775) (lf 7969885235038023893014) (lf 53332690034775) (lf 53332690034775)) (lf 3162371)) (node (node (lf 5838675991) (lf 119858445107246) (lf 5838675991) (lf 5838675991)) (node (lf 69823216705583) (lf 1022424878693253158) (lf 69823216705583) (lf 69823216705583)) (node (lf 8781695141208057757862) (lf 990888681219260464) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506491)) (node (node (lf 125906229436579) (lf 1117018059967332406) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 8191093036038052151308) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 120960775323736) (lf 7584194605) (lf 7584194605)) (lf 3375473)) (node (node (lf 90673421238059478307651620) (lf 17046683732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151174) (lf 120955809267726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121131093) (lf 1089590))) (node (node (node (lf 10403045515) (lf 8486313016404165951532) (lf 10403045515) (lf 10403045515)) (node (lf 9002839869819446395028) (lf 1022418280415428628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418639) (lf 101165404979226) (lf 69825364418639) (lf 69825364418639)) (lf 3326221)) (node (node (lf 50031738707979) (lf 1035926877187260468) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 1022424879901212728) (lf 4765294659) (lf 4765294659)) (node (lf 108807751488355205487591464) (lf 104465953177656) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457359)) (node (node (lf 127005338443943) (lf 12482936890) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062963874826322060) (lf 127552744914956) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 8523735119) (lf 3473785)) (node (node (lf 26941189316623) (lf 136354072559706) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804116066455) (lf 91269397528596) (lf 135804116066455) (lf 135804116066455)) (lf 7986798679) (lf 1144016568860000314))))) (node (node (node (node (node (lf 155659) (lf 126452897726542) (lf 155659) (lf 155659)) (node (lf 91277957943849737030778894) (lf 1080990361923141728) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061472918) (lf 7010591491709087449108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130775)) (node (node (lf 1206973497100812292) (lf 11543167020) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 65425170178103) (lf 1044959918052671508) (lf 65425170178103) (lf 65425170178103)) (node (lf 14967062742) (lf 7969930273233320935450) (lf 14967062742) (lf 14967062742)) (lf 3277077)) (node (node (lf 14698373275) (lf 8855274923874838855732) (lf 14698373275) (lf 14698373275)) (node (lf 13624729795) (lf 124807320944700) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 108863999754296) (lf 132506789404841) (lf 132506789404841)) (lf 3375445)) (node (node (lf 1035923583082487942) (lf 12483035194) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523106831) (lf 7010438366023221690382) (lf 44535523106831) (lf 44535523106831)) (lf 16175194287) (lf 3383707))) (node (node (node (lf 1597587) (lf 1026938369496236039) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 139653412798566) (lf 62125695688749) (lf 62125695688749)) (node (lf 136354006221000) (lf 127553281785876) (lf 136354006221000) (lf 136354006221000)) (lf 136905641107641)) (node (node (lf 3288473613) (lf 1144008871808598060) (lf 3288473613) (lf 3288473613)) (node (lf 11511308765289616048152) (lf 1044959918186889238) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859779) (lf 8117396144929766834212) (lf 1859779) (lf 1859779)) (lf 3457325)) (node (node (lf 4228046863) (lf 9371972909123995729972) (lf 4228046863) (lf 4228046863)) (node (lf 127008023060679) (lf 1022439174492110918) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 14496235580) (lf 909421) (lf 909421)) (lf 3440987)) (node (node (lf 15637749927) (lf 1144031961552699470) (lf 15637749927) (lf 15637749927)) (node (lf 1728595) (lf 90169483231246) (lf 1728595) (lf 1728595)) (lf 1085498367650955440) (lf 1080959577141149742))) (node (node (node (lf 1171591) (lf 1117018060839911524) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 1022431474018287628) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 96767089967126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14093884496544902529118)) (node (node (lf 14161240211) (lf 11677384750) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 124805576097828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892455) (lf 104464745218086) (lf 1892455) (lf 1892455)) (lf 3473719)) (node (node (lf 8338730055520019054755) (lf 639030) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 16846225512) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 114362497499206) (lf 1958115) (lf 1958115)) (lf 3408231)) (node (node (lf 11745452195) (lf 1117018059967332436) (lf 11745452195) (lf 11745452195)) (node (lf 51133264076821) (lf 8117423154432903200782) (lf 51133264076821) (lf 51133264076821)) (lf 2023635) (lf 8926117942))) (node (node (node (lf 1646727) (lf 16644104312) (lf 1646727) (lf 1646727)) (node (lf 93091568007182266614972436) (lf 1022435872199081998) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701911) (lf 118757322850326) (lf 69825498701911) (lf 69825498701911)) (lf 3383707)) (node (node (lf 117657878806662) (lf 125356003328046) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523341871) (lf 16845684774) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755045) (lf 107763951239216) (lf 66527500755045) (lf 66527500755045)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 16107044918) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663115) (lf 8191147079233580695564) (lf 1663115) (lf 1663115)) (node (lf 1941733) (lf 127558247841886) (lf 1941733) (lf 1941733)) (lf 3506545)) (node (node (lf 130304007577765) (lf 1144031961552781398) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441748167) (lf 7969669061156398088212) (lf 119311441748167) (lf 119311441748167)) (lf 16712114405) (lf 102263507501114)))) (node (node (node (node (lf 1138821) (lf 1105998) (lf 1138821) (lf 1138821)) (node (lf 97318524477583) (lf 17046683744) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526426882133) (lf 101165002326036) (lf 66526426882133) (lf 66526426882133)) (lf 1144050661371723990)) (node (node (lf 1155211) (lf 9371783753541599313964) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123407855638) (lf 1022407285433204758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690051161) (lf 120956614574106) (lf 53332690051161) (lf 53332690051161)) (lf 3211543)) (node (node (lf 1810587) (lf 1144013269854961716) (lf 1810587) (lf 1810587)) (node (lf 11953868501719538221060) (lf 127558583386172) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789388489) (lf 118759604551736) (lf 132506789388489) (lf 132506789388489)) (lf 3408215)) (node (node (lf 3288670247) (lf 126456320278586) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929465414) (lf 8191029986742780477454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1974385) (lf 3506559))) (node (node (node (lf 172037) (lf 14362402902) (lf 172037) (lf 172037)) (node (lf 11879702701) (lf 1022395190134030348) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189211) (lf 8117261029244364079126) (lf 52233044189211) (lf 52233044189211)) (lf 1121531563521802424)) (node (node (lf 1543675923) (lf 9371981911925203976236) (lf 1543675923) (lf 1543675923)) (node (lf 16711622825) (lf 1022413882771505178) (lf 16711622825) (lf 16711622825)) (node (lf 107598678076773038304280644) (lf 999889283538452516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457327)) (node (node (lf 1288081174635429910) (lf 9371981916323250487348) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 8486466154191170060422) (lf 15235416144) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 107764890763326) (lf 909411) (lf 909411)) (lf 3195229)) (node (node (lf 12416589993) (lf 139646433230926) (lf 12416589993) (lf 12416589993)) (node (lf 14698602707) (lf 7010555459613533536270) (lf 14698602707) (lf 14698602707)) (lf 974899) (lf 1144009971924451374))) (node (node (node (lf 139271) (lf 1144039658604183652) (lf 139271) (lf 139271)) (node (lf 12148170915) (lf 1044959917515800588) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 101165136543766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 115457101795695841518534718)) (node (node (lf 10182836929063844724740) (lf 1144009971320078382) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 173726931304492) (lf 1022438072698765348) (lf 173726931304492) (lf 173726931304492)) (node (lf 108203214782563297027211302) (lf 118758396592166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211577)) (node (node (lf 88255274378863047984037892) (lf 1080981565829988406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 8117206980551277395980) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 122059079008326) (lf 1859787) (lf 1859787)) (lf 3309929)) (node (node (lf 12550758539) (lf 1117019159478976596) (lf 12550758539) (lf 12550758539)) (node (lf 102762974726248130400632900) (lf 8191246159524894654478) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056371) (lf 119855693643830))) (node (node (node (lf 109962438164612) (lf 17046741118) (lf 109962438164612) (lf 109962438164612)) (node (lf 101716973625493) (lf 15234875406) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523620447) (lf 127553416003606) (lf 8523620447) (lf 8523620447)) (lf 3260681)) (node (node (lf 3825410069) (lf 126455514972206) (lf 3825410069) (lf 3825410069)) (node (lf 140200551866543) (lf 1022425978875985968) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243913) (lf 8560280138883256778800) (lf 62129454243913) (lf 62129454243913)) (lf 3260741)) (node (node (lf 8412526040113757855876) (lf 17046683702) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906513093) (lf 999876089398919180) (lf 15906513093) (lf 15906513093)) (lf 7584211047) (lf 3473779)) (node (node (lf 8707655931444491223180) (lf 131955757547606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610110881943) (lf 6493992585651732906004) (lf 122610110881943) (lf 122610110881943)) (lf 8523817079) (lf 1026922978548154426)))) (node (node (node (node (lf 1138823) (lf 125351037140999) (lf 1138823) (lf 1138823)) (node (lf 105015105872015) (lf 9372026978707803340900) (lf 105015105872015) (lf 105015105872015)) (node (lf 53332287332377) (lf 990873288056471572) (lf 53332287332377) (lf 53332287332377)) (lf 66527500640313)) (node (node (lf 81605370723237347941498886) (lf 1080958476085788716) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515577) (lf 124804636573718) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348696) (lf 7231871364596804927524) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490079)) (node (node (lf 1810573) (lf 117659824472116) (lf 1810573) (lf 1810573)) (node (lf 15369543875) (lf 12751495230) (lf 15369543875) (lf 15369543875)) (node (lf 136905372803273) (lf 127555697705016) (lf 136905372803273) (lf 136905372803273)) (lf 3539287)) (node (node (lf 3825541157) (lf 139650460008506) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 7969687072256372719630) (lf 1712209) (lf 1712209)) (lf 13577312605488510795824) (lf 11543814188))) (node (node (node (lf 1220741) (lf 14630838362) (lf 1220741) (lf 1220741)) (node (lf 16174686383) (lf 1022407284762116108) (lf 16174686383) (lf 16174686383)) (node (lf 104576584825608357357961242) (lf 738672806287671318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056315)) (node (node (lf 10134659219) (lf 9372062976718496792620) (lf 10134659219) (lf 10134659219)) (node (lf 33539064422427) (lf 1022425977399590938) (lf 33539064422427) (lf 33539064422427)) (node (lf 134705812644037) (lf 120957285662756) (lf 134705812644037) (lf 134705812644037)) (lf 3309873)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 1044959922616074328) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 114361960628286) (lf 811051) (lf 811051)) (lf 3440993)) (node (node (lf 1400875) (lf 16643981390) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 7969822180245194080270) (lf 14698569875) (lf 14698569875)) (lf 111830139851395718072385586) (lf 1026919680013271092))) (node (node (node (lf 204817) (lf 1117019160351539302) (lf 204817) (lf 204817)) (node (lf 837768498751226002) (lf 1022401787338113038) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 191321466445914) (lf 8191210135125922136086) (lf 191321466445914) (lf 191321466445914)) (lf 1148555360443547838)) (node (node (lf 12147925139) (lf 8855401021365870575662) (lf 12147925139) (lf 12147925139)) (node (lf 4228341815) (lf 1022418281623388198) (lf 4228341815) (lf 4228341815)) (node (lf 135805189808295) (lf 828759092486406192) (lf 135805189808295) (lf 135805189808295)) (lf 3391803)) (node (node (lf 99517145063587) (lf 786486) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564335817) (lf 6051207673089068548108) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 120960238452816) (lf 1663147) (lf 1663147)) (lf 3506539)) (node (node (lf 26941055082509) (lf 16107044948) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 8191327224318187470862) (lf 52232775720983) (lf 52232775720983)) (lf 9224480056518695862450) (lf 131950455947318))) (node (node (node (lf 1812062219) (lf 810742494550982700) (lf 1812062219) (lf 1812062219)) (node (lf 828761849185206420) (lf 1022407285298987028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364451407) (lf 96767358402586) (lf 69825364451407) (lf 69825364451407)) (lf 3244301)) (node (node (lf 3959644179) (lf 136351119769646) (lf 3959644179) (lf 3959644179)) (node (lf 1564849) (lf 16845766704) (lf 1564849) (lf 1564849)) (node (lf 62129454227529) (lf 855785088431390776) (lf 62129454227529) (lf 62129454227529)) (lf 3342663)) (node (node (lf 88858040197222780681601030) (lf 963872580610719802) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832672909) (lf 118756651761676) (lf 14832672909) (lf 14832672909)) (lf 8523735143) (lf 3408249)) (node (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 122609976631447) (lf 8117306064141126238228) (lf 122609976631447) (lf 122609976631447)) (lf 8523800679) (lf 12482723845)))) (node (node (node (node (lf 1204363) (lf 1089620) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651726) (lf 131956831289446) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103972048137830297449857048) (lf 114359142055956) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 136905775456441)) (node (node (lf 11678113926) (lf 119858310889516) (lf 11678113926) (lf 11678113926)) (node (lf 66524279136297) (lf 972859989528608790) (lf 66524279136297) (lf 66524279136297)) (node (lf 843875) (lf 8117360116132747804708) (lf 843875) (lf 843875)) (lf 3309861)) (node (node (lf 6375563287) (lf 8486529193584326639668) (lf 6375563287) (lf 6375563287)) (node (lf 56630687948871) (lf 15235317828) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855486620552901755048) (lf 13153894460) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293529)) (node (node (lf 7046897705) (lf 688206) (lf 7046897705) (lf 7046897705)) (node (lf 12396644407632502259728) (lf 6125057700878335901710) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1085498367919587536) (lf 95666571952174))) (node (node (node (lf 122887) (lf 786439) (lf 122887) (lf 122887)) (node (lf 16174686377) (lf 124803965485068) (lf 16174686377) (lf 16174686377)) (node (lf 122610379350227) (lf 8117315072439892623382) (lf 122610379350227) (lf 122610379350227)) (lf 2089211)) (node (node (lf 10403111059) (lf 98967723868206) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 1044959918455324698) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229092) (lf 8117396146029278461990) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473717)) (node (node (lf 12013838499) (lf 12482723894) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 15235514460) (lf 5973286981) (lf 5973286981)) (node (lf 1941731) (lf 127556100358206) (lf 1941731) (lf 1941731)) (lf 3391845)) (node (node (lf 11745468587) (lf 14630469716) (lf 11745468587) (lf 11745468587)) (node (lf 51132995625029) (lf 1044913185855340558) (lf 51132995625029) (lf 51132995625029)) (lf 2007251) (lf 12080701492))) (node (node (node (lf 598057) (lf 1144040758250029158) (lf 598057) (lf 598057)) (node (lf 31339638464533) (lf 1022418280012775438) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690034767) (lf 8191246163922941165590) (lf 53332690034767) (lf 53332690034767)) (lf 3195139)) (node (node (lf 5838921751) (lf 11677728814) (lf 5838921751) (lf 5838921751)) (node (lf 8523341883) (lf 1022435873809694758) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 999895880608219184) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522875)) (node (node (lf 99517413531813) (lf 15301640246) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107553867) (lf 90169349013516) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 122060286967896) (lf 7315693613) (lf 7315693613)) (lf 3408241)) (node (node (lf 90673421238057828838834188) (lf 119861129461846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151126) (lf 122055320911886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121131061) (lf 442375))) (node (node (node (lf 11476787339) (lf 9150395803058917769260) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 124804502355988) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054863) (lf 10335256602) (lf 6376054863) (lf 6376054863)) (lf 3162383)) (node (node (lf 12550627475) (lf 12080037940) (lf 12550627475) (lf 12550627475)) (node (lf 5570601027) (lf 1022425979412856888) (lf 5570601027) (lf 5570601027)) (node (lf 132506789404901) (lf 7969876246530466807864) (lf 132506789404901) (lf 132506789404901)) (lf 3490127)) (node (node (lf 127005338427555) (lf 9150548933142830039098) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062970472298791052) (lf 8559955861018387841038) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 8523735087) (lf 3187075)) (node (node (lf 34637904994319) (lf 139652607492186) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798002144061571270) (lf 6789194534027151147028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7986798647) (lf 9060384846))))))
set_option maxRecDepth 524288 in
private def p25369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe401d85bb0a0a138c2e786410c7e18dc2aa85530a92190c5a383970b3a07bc1c08451093a20cc43787f910b21e5c41e880d037617dc2bb855f08c20d7c3a887830df21d1c3c48391099a193c049820102e208743d44dc58eca1d0a5a3c5c3006a00ec2a9837c8cdb1dcc33680608e071c0c030468d8efe1a32596c7830ed616da337c66f00c12c8638d86838f021a0a33ac6751b8a08b2545c7250cd51fc6144879a8b8716ec282851909c6173c3f885c30a92155431b863f0c822c84037849d008e012c41b887310b608742bb85f70f561f84420817508c22a2c2664b2180de18fc32188730ff60b643f04b058bee17fc4b74ae7848e092447f46c58ef61b1256ac5e30edb1dec3b685b68d771e0c35d467f8efe19fa239c47313fe26e423889f29517382c327485190e639b22e1c5bb0a32170c3f8863f10e601ba3f7c5fd07ba37d426547258f0219d2239c72508e639ba392c9df08fa26a22e1c6410b8620dc39245c38fe2170c4208e6c8b8716ec28286430c6e170c392c7f11cd9170e23087fb10b615dc2fb87e1101e0b641af864f0f121e0c3928e71104516ee2e787f10b96170c2a485bb0b4218b40d7885100de373402684db0fde216a428c03900762d1c56a84ad16411fbe5a38ae709922cb22e7c7f10b96170c2a485bb0b9e14342d084bd0c5a12fc0d7803b00de006c0d782ab047a059a2e7c7f10a92173c3f781af0a3216823f8c5c30a9216ec28b859f06ae18aa3f7c84b1ce5173e2e185bb0c5a146428b8b0516261fbc2e782cb04ba22a44288a8a8fdf190c3f887ef00dd173e2e785bb124a09ec01b8e73909a01ba428c555047a044c0f8469b80c2053c34d866a8cdf19bc068875b0d0d1c0e33687730e05213e427885100dd39c61d58453086939be23b89a49cdb08fc0374e6b846239a62c3821e9ccf391c2268559076e0ed40e28e65838200aa731c25504a6383a730c63b049203ec6c684370dbf1b7c373872c9cbf18fc30485890ca9366631e82d90e711c8e6cc87229c8b180472242c185821952388c77b0e21397639d86fe9cb706bc0374e598dce1b7a72bc22f043d39563638e538eca1d2a6f6c63d05b237b2728c2df0571393e31e80fb08c610e2726c1070589392e0838d769bef127c6fb4e498bee15dc3234e478a9e17442264e4581be0a52721c31f099535ae04780828ea70d5403747518e4a1d4c3a842c78c8635a41638d6b04a609547094ddd9bba01826b4c6430aae07340e78d689c8302545ef471f8e3e1b4e39986d29c7f0eb41ef4e3d89aa1482160c5c9058138ee2b886469c73161c2d247558eaa14ea71bc5850ca538d630586529c23190c2ea825304aa384422742c58c86072417482c49c6707242ac4e219c421c42718c64303920bbc2c682c10b92196a6bdc56b1af538be0e18d7a9c5b1e1c3914e2b8afe368a326c6390c9938a62be864c9c4f161432c47398bf6192a331c6630e71389605f80e69c47190c1624407881a0f7a200c4070b8e1002324c57f0c7217ec17186489c431dec3c54e1f893e133a70ec1a7034212fa70dc4a50952060a3a8c4350b6214ea333c6670ea214ea395c6630e55386607a8e178c860b1a706c6431c1938563c187249c270dac708c3690055383e1b383630055365e6cb87249bdf15ac6f74e0d81fe0b1a705cdff0f15382625384a90055381e1cc8d369c0b1e143ae4dcf8ad6373a701c5711c0318e432446b38392087a330c49f0a761d4c33086ab0e8e1e2410384cf071a193a332c6650d651ab63568dff8ef61d226fec1bd040537ee2a6853d03d937e62a68549058135ce6b9853a9bef0c7c2674df58e961d943894df38c9e37941014df18a761ca43b287549bdf02440f94ded84920ae20fcc52d0a72165c0fc83909bd706f412482bc9bd30ea41ee46478c72191a6f3c7650d5d379635787650f19378e0c0858b0309378605b80d89bbf0a9403086d11bbb1d6c3374ddb86060cb2269c04b09a608440c142818072068409d816a84ef09dc2e08280817702f405d85d680ab016402a80750109376612682c09baf0f941f685d69bab00dc0374dc389aa0d3c6e14dd3827605a26e8c34906960de26e7c643038615626e1c04b1b85373602581a500dd372e0cd82a29b9306fc2b58dc786ca15626e2c7810d69370e0c28029065d37061a583a49b7f01341a7806e9b7b129431f86090bad36ee085827e9b73044c13f4db785ea0be4671469b8f021a6a6d7c04b1b5d36ce0d08db29b6b0bd46634db3809604ec0c24db1841a36b26d7c185002601ba6d6c04b0346061a379c77f0de536ae31f86031b511b5e15e81330dae1e0c34a4da98b1a0bb432a4da785b602540984da5855e01ba6d1c6390bf60b943274da18eda1dec36c4d9f8f0e1b526cec639049217ec15e8d850c91366e6c584949b331e1c39a4d978cc21e2228ec51d089d35de3218d769aff12742f1855f1afd3656126827e9b27128c25e4d7d8c8235f26c8c2ab04f5363e1a9862a9b1b03ec15e4d8b8f0a1cd26c4c3170055361e0af806e9b0b1e246c1c7830dad360612382b89aff052c2594d7d86ca11326bdc09103e135e632182c09aef070c1624d75853a18726b9c7830ea535c612482ba9adf0c0c1a485e706351e163c387849adb198c3c74d6b889a17541634d69889a14761da83b70055146e28d806d0a39) (q (ReplayFast.packedGroup 6 0x1dee39584348ef3103c30c4549805a15223b9c6411ccd07e62c081f88daf18f436b4771893e1fba3b7c2d71cc11476320851c8ed70b846f244bd894612f23b4c5fd1c850b0631f82c08ecb18f46c6476385b236723adc5c717d91d6631e8ac28eaf15943b5474585aa37aa39cc6390e7112be24e84ae819f00bc06744cb893e132a0a9c03102a5053e018814e82a300c40a8414d80620532188c03306210c3e019830e862700cc1894089805a0222042c02d0109021e0168086811700b404540e180820382069c02f01a5025e01f809682ef010c0bb40d5805e035218ac03306290556018815481a300bc068473f8c7a35c2191c04506450c8602283208c9718e432544cd893e133239dc7830e7d19ce3c386728e1b1e1c3a247058f0e1c32360c7870d811bbe3ad86ee8d431d6c350469d8eb61a7233cc75b0cf11bb63ad87048dcf1dcc37646858ee61a12365c6e70d951c5639d87148e171cec38546978e761a5a3aac7650ea904e63b281388e9f1d943b147418ef61de235ec77b0d791c263bd87088e631dec3a046e58dca1cc2378c6e50de11c8637287208def1b9437b47338e661d3a371c7330dc51ade39986b68d3f1ccc34f400d8f020032397c7810e5d1bae3c086ea8cbb1dfc32e45b78ee216da34cc76f0b6d19ce3b485b68a771d6429d46718eae14ea09cc6990271018633980608cd719c403046698cd6018232fc66900c1003632f800c9d0705242594e298c7238a215cc63d05710af631e82bc857718f415d464f8c72193a21cc63b087110f631d843c886b18ec21a44378c7610da21dc63b087512c624e84b0896712742594307809a0c1a6d0c4a71b412e7e31f8b9e899f18fc26746fb894a1bea717c56b1c5d39ae0df8e6a9c4f18fc7134e378c7e38da71ac63f1c69134e0d184d29bc7012c6f14e1d894638726f0c0371bc1376e0268dda9c4b01247124dd98c8637626e9c1a11ba5370e0d38dc29b5318fc6d44181809606020c1c04b0305061602581848313012c0c4432f809a0cba196c04d06590cae026832a8663013419846578c7e195a32ac63f0ca9196631f86588ca718fc329465b8c7e196a0c3c04b030d05a601c81688897190422544498c821122164c6430591113e320844e888f1904223444d8c8211320a3c4a9028d0c2e253830a89c3129427040e78092039a072c04901c9027e023809e8133011c04c409b808e026a06cc03701b1038e02480e2897f128c25f44c38946130a26fc4a509bd137625284dc89b7129426d44d9894a13620b3c03902cd05be01c816e82d700e40b5416d807205b218dc03b06350b0e32182c28983128c26044c58946131273bc0471ced360601c8d808aa715842a94e478c82391a70dc04b1c3535be01d8d6e96bf07640ea8b5e9aa30c7c6a8465d8cba0032740ccd50b22333273fc41318cd39f667a8ced0c2e336a73dc551039e07342eb8d6d87620ecc01546ff8c7215f41c8864f1ada1bfa183c307065939e62de85c50c5539de040809a9ceb011c025821c9ce718ec31e89849bcb15fc24180951b4637941034e71890612044d24e6f8abe052c0ee4e518c7618e44ff4d8f979607f466344bd8bce363c25e46358c6a37ce2358461135118d64d6847713e918ce31985b90c6936861a6835306153606032801b02d532663c2873c992f127c2bd85ff02ea133264ac0ef1bbd2fb62df83e90c5d1ab63568202951712945454b9f8c06133a5b0c6bf0d4f1d943534b479962306412f8cfa958706f46c04a8b8a0a181437d47518a0a1bf62c185a08dab1d9437e41ef8022003c2228108813b0f9c2eb4063813a141442c84e30076154c42580370072018c2c381ef0f2e08dc6d5886f15161d242bb85f70c72157c24e85e309621cf43c386d50e8a1d442668171043606dc0e487f9048e0b2c7284a8b806e00e40a587488ed708f40fa475185d21f743fc81bb059637b2357c03700721aba3a5c037007236523a1c2630b9f1d0c3b286be83df00d401c8231037e07ba031c09d0a0a00dc0318013007201a43d481830b9e1d2404e850510b215ec271803b0aa6212c24e80370072178c3ee85ff02ea09145618c9717da13343a387830ed616dc1e1881e8b9f00dc01c85cf0e931ef4357c2ab04ed173e01d85531096052c2e787968d5315342d246619b4216da2e1c7870d51027604e803915a6027401d855310962c7c2568b448b772a2c030454980c22a2c04544cf8b0a195204ec7dd107a02742f487bd0b7200ec2a9884b093a003c0318013007201a42a486370f52060437d885902ea17fc2bd809905c21d24437863908de193c3c687650d5e1d2c33084cf0b760c743cb81b90abe052c2e1880c8e9300e42c285a10caa08f417587970ff20b2c0a58c948df7160c26d409d8a92027443786030b0a18b42d082f30ca9027604e880c8cc315dc1128637047a1ea43cb82e302ea06e4101409d813a11ac41e409d813a18de2c382370b41027604e85cf847a16ea04ec03b0aa6212c031801300d21e5c04e88590c0a160c0c084da813b157c0078063013a1ea40098069098e060c3ee806b002a018c263832d0bee06e42be8639006a00e417181750b8637cc0ea81d716c1170e2fb857d0c720b8c0ba8b9f19320e2c33045538946154a2ddc035007207d22aac7490ef61bea2a9c5e70a1a12f22a4c5c3006a) (ReplayFast.packedGroup 6 0x1e447004229814e08a404287250d693fde7ec86189feb186438684ca9fe7380429982b8877b1af43a0876d04ca0ef430e4ff18e821d827f7c60d09b13fb62c28e349fd706b40b74fe9848a19ca7f3c5010c611dc618f87709fcb06ec15c4fe3827606027f0c5710bde13d47028e009fab3f543c64fdf82ca15a40f6473b8e761d7a7c1cf830f153f7627a84b11fb2186a7edc4f5095d3f6639d87769faf094406b827a9fab1d3c2ca4fd38b8e18c27e8cd8b0c8d3a0e1868e829f9f090c07a82bc9f9b041c7e5c3af1da53c6e2b48f1a9e7f190c79f4e059c0a164a7e4c8a51132114c44f4fc78a32018c037414d84be05327e2c0c30182175a7e1c3c9015e034a1c1c53d0a960df21bdc3830a860dea7e0c253039a385a7dfc0cf1f7b0a8c36986889f770cd417e80d11f733ea41874fb7834a0ac2268c4d106593ed62a2855706fd3ece1e482fd061d3ec62c4865a8cfb0c3c378867c9f5f3ea40684fad88b23b7a7d5c53d0a960dfa7d4c6f10d151a6e2c88d6689df00c427784e50d353e9e03683a49f4b0cec3364fa381be03946334fa1832e00c402080eb1bb93e7e25a831a9f3b394c34c40c5818a175a34fc0af01a1017602e805b00be053434f86890cf6001e067800701093e6e34f867a9f333d8c0684f9789720c6a7cac0b101a13e4e1fc832a9f231a0c0684f8f9ec6021a7c6c60b0ca9025e03980968b6701e404d45ab8b5616cc7c5ce011b0a0ae27c4c1f103e63e1e0d4816a9f0b09ec13f81ab02d11d4e01d87529f071d0430d4f81875a0ea44df4f7f8bea17cc4a94f7d8ce61dd25fac02f006600c45fa4adf964a2b7c2648b369ef70f1c0684f79837a08123bfc3490efd3dde3a0878a9eeb04dc0a64f7383ca05a27b8c03b006a0df224cc64d1b1612627b6c6071ed93dbe0ba876a9edb190c12685e91c2e15442eb468f819e1a0c3474ea188b23a827b5c2eb1ecd3da61d48f249ecf0b0c71185c90a9a19527b1c6790d0d246e6ee8f629147246c501814b11453d962f7864a9ddb0bbc7764f638e3a106a2d6c5ad0a6210d27b0c245051d3d7e0dc8f049ebb037c1474f4f8e5a1cac72c878f1e9d3d6e0a585e309613d6617287389eaf09143b64f558a720af27a9c0fb1e853d46173864a9e9f0b7c326864b0a6616bc15e4f4d85ce15fc3264f4b85b606f43b24f49837e087a7a3c0fb05753d160a582629e870eac21b4f418b1a0bbc32d4f3f849a39ec6ec4f3d86be16041ca466582ea391229dc6650a753cee01c803704ed3ce673d8e169e6f18342eb4f358bd6364a70ec5e71c3937e629a84348cb30bac32b86590b9237e2799c6030cad3cc603c802a9dcf16347734f2f8aee3c543c58da29e5b0ba47854f2b8c0e3c82794c57d1b453c9e3018f209e4b037c791c40f07bd3c862f482ab0c5d3c7e06f831f07c53c761268e169d433a842454f1b82ca12fa78cc5fb0e4e1cac3b6878f0a5e368a705ce0b192d3c5e30684da9cab39541464f15893e17fc3b64f13849a0b0a788c2d713251e0e2c087829e1f073c7114f0d85ae0924727c0fb057a14e47274f0b83923762784c0df18a93c1e3a0861c9e0b02542c082049e0702442b581bf045e07c2370c6e10d0a033a750cea113f53c061248e449df701b42154ef982ea331a750c63b1df6397c22889671e02092407d8ef911e6275c50f8dab0756127c2ff8a29086e17747504f019df6397c22889671322275c50f85ff1e0228a42ee8e5f143e127c1d5863b090e3c0c4da4f018c0619542a68f009e07182c6b886550e4e15343b682431af13c060878e229df73bec4fd4eff8b6e0f7a77ec0df0c02101e1d484069c7f037c71f4efb85d60bb4228896711e6264477cc9d7037a0eac3b74d918bd2364277bc55703e13bd606f86011c7d3bce1af80950b020e42778c1a5030d3bbe2dc85c11bf21952776c58d03920b02775c1cd1af13ba6126827a9dcf0bb432d4ee582ca3b8e2b484c49dc3159c18d4edf86ca3b1a76ec1071da53b6e0dd824705753b6630e8ed78e821b6276ac1c31af13b4e1b2845908993b4612685d68e071c0c1d04ecf80fe0262766c1c31bb138763028e1c9d9718242c486529d930ba474a4ec78ad602441bf4ec5855618b2710ce2107bd3b0e3c284350a62191a760c4e3063a136270ec5011c393afe39584369d6f041c70b4e1d89b2137c29e858b1c3a3adc0c04ebd8b16136275dc13f02cd3ae608382c69d6f04ec25f4eb586060caa2dbc7150b6d3ace2c48609069a3ac61ad84d89d5f162430484e109b2069c29246f585da397a188c2fd06461bd437583109d5b069c0c04eab87923092754c30f0de20182386c70d0ee93a9e1558632897b144c25e4ea58ace0c646c94ea38c720b7c123864f165a1e22750c72b0b6d3a7e05b80e29d3b176c273861a9d37070c70b4e99843e08840e381849d2f01f404c46b78cd61adc11547818f02359a74ac1c91af13a4e070868d0cbd3a461b284469d1f01f404d4e8d8c06194a745c23300dd3a26176858d0cb13a1e07d8c8a9d0b1c8c24b4e6788b23572730c60b1b51390e36a87289bd7104c6af4de5882a114c24a4d9d8336377a6c6c1b10a3d35c61d58bed86be10d2561c23900dd1c261e787090e4d02fe05f80e28fdf177420a8618845b19ac35b822c8f0f06f415e478383721d523c0cd150c2e357a3bfc303065d))) (q (q (ReplayFast.packedGroup 6 0x13461a784d09bcb15e46f24f9386963e4a04bc0a1012d3dce0d48f729e53120c79447458c7a1d123ddc1a11fc5014601f805086930d243dd50ad86a63eda7d8c6091f613b962f58ee4860f0d2c1834ddb8692376a6e9c0391ba53fe616c8ff91bd942ae0dd82d90571423630490149ccb09448464e0d9c1e398c70643f781e20fda3b9c09109460d943b983810ab2040408283171cc93bce23c8ef2a153180c71b50118a1e3a920b2c5eb02ca37bc80881c5038200ac12880d704fd112e1b2845908950b060e182eb0581429e11e8e2ea14b365c32750a3812a160417384830c9e1e346f386d5040e14e41ca50a186b610aa84fc5c7089942760d481668e3b03b417e83d906261c7420d509b965a1b0c14650998c2e0a9279ac04101da19b20a7c1671e6a05a209bc137029d425e2f384bea12b12e40b54f7b816203c47bd509381e619b2848c0f30c2e107a002c0330dce19b4002830e9d5f3abc28d508f8c0e1022846c24f0055422e2b18558a113182c2674ed18c863b42843c10301fe38223adc5bf0b8e18ba1ffc4010c0e1d6c1ff422186960cb210cc2210a9a0862842c5750409420e3c8864ca103112c22683af091941fe1268d909cd33b841bf41319cd204c283ec3af090a111a734c6970f1d354e11b8e689a9306f43b14bd797ae354c1c38d488d3f03a434f507b87f2039a83cc725209926ee25689ba818b031c062507780e6028404350758ace12fa0f1c1e30ab141ce019833d1bb941c61a6806ea0df162c2ac506d80ea413a835c34d07d6108a834c677010d419e03a80a90b76413a832c25f054d418e34486d3054d07d61ad903c83d707ac2a281f49f2f009c7cb5061804a06027c8c41b1f221c6a82fc629056141760c28de309b1416e26a8184a0b30d5418d505786b6109a82ac3c91f75414e1a98422a0a3163472f901b0435413e0548086a09b01d4043504b836601ba824c09f05da1232823c50d0ac21682822c34d0655410e05b80e6a0830d5c2144fa5808a3e92138c13f04ad09ae138826b0bad40fe02282fd1d513e5e1aa8f96a033068480c466f805e19ba81ec03500dd082e10582150ab13e6e05883cb1f7502260448f9b1ee940ee058825f019d19ae33586d3054540e60368b218636009c06c43f781a22c8420c40c387ee030c0734151831a04dc0a85037836606ac25f5035874a40ce2b183809d6b0d2475a5031841e40be0c18021013140b6019833f1bb929e653c84c9150140ae1ec8aa6938715444e14a7da0522b1457c826114f9270e0f98a6503e1248e27689c29243097407780ce923f128c252891f124613b44904f8784c23dd2532c4a309523e1a498c0ab01462992495c931125524461308910a05340a453f825b14ed40a612e825f158d001e33686690cee1a0c003502780f202627f0cff10b293c6e1a68f1a940f2a041ec8a72939f156c7f049c7938e13944e7493189ca24c2501c4a309521e4a500ca03140213d45034a0389ce13b450150259b3e1ae2811c5c50ba21294253832d080940861e5891096072d1459d86171605407e29c843aa03b128c25481ad02d53ee658f83c916753ede25184a706351cce399866a9e37129425383eb065d08ee11d81b30b4101ee01b807a9c7b2b44543825f16012cd61ab83a495fb0d4418d46b58946129403380650a3d003600686b494e300d45384aa5958a12b457e4a718a9e00ec1c04849830a086a140c2810435209e73a8e089037145c2cf4817869a18aa3c9c1ab02d51dfe5938b3507b22a9238fc2310b4101ee05c807b1c1112ee1af8438896f0d642ce83a487fb0414080802a84eb15c42f78e0084e717ac78d4051808201445c840d3854a1c7c20d4053869a109a028c3fd008a2f4407283f317b21dfc1398b8100a22f346b783030f7617ac25b84bb17c101461398b810efe01145e880e507e62f640218bab07921e4c02887b3009201bc6e681a1177a097c5d3405187920014001805100a609647dc80d284e71dfc0228bd101ca0fcc5ec83fd00862eac6f0827504e617a42f58ba7177a1eec5e6881717c2069c71e48178c2e12b442447bb86060c6a3bfc04517a203941f98bd907f22f7c1e9804317560c9c1a7834b069236cc5f08bd5179a2e9c24884ad0efe0f241e28b81022a2f723bfc00500a2014c20c83130e3b1bbc38e44bb87fa010c5d58fb7177a185c40d87bb0792097c5e68ba709760c6a1fec043175601145e88a7114de0ff41f9834d01ce009c7e284d7065d0ff60228bd114e229bc3bf83fd1f8a038a3bfc043175601145e8877f09ae29bc5388fc501cd1dfe5ec8043175601145e8877f179a40746d98dc3174e130c5f084ad102e209c2078848a03b039c6e180250c66406e0d28184a03304ec0b35017834606c426f4eeb84a63baa80ac4e11d5a1362809c4c5035a364a808c567062e13127edc56b03e532be2ed8fda96df2dbc65781d719bd403e0838459058d3f4620a85ef1fa2125a806c7330d110dae2ea836a8a3b155c0e681cf0a393c1e783878aa0170bac71350099b4a01bc28c8632a00f17ec70050058c1a3cfa801c7750c3916a673685a78b5214f42d34de5893e1da26b4c5d5087e110c6b482c88e471c8c6f25001848a18043394fff890a196a708cff10b250dae227836b1c213ff622182c69ff713d430c4eab9a8a3aac6af4ff99cb2) (ReplayFast.packedGroup 6 0x17748cc85f5233a22941d585dd0bea1db436c8f031e96237a8cec3ab0bba1db436c919b83761d928ccc49f14123ec422d91929fef0efc27a8ff7195d465e1248986a2a317748c78b1722a146566c282bc899b05d4266519385ae092431e83ab01f6302c21e91918a7214d4330876498170b5c12480fb1815463e2f78e3a9bf318ec323878b1bf21e228c6c4a50a362d12812c2470376052c15d902504d1462e16f8fe49c7308dc71c4f8b85ba15fc0de8f8aa31304341bf51878eda1c9c21a43bb89ea12742f786390bba1e343c58dc50e820eec3b651859b3e1cf287dc0fb0c7a3d2c60586d921f610f227fc4ff0b41460e2c386410ac644e288ac35f222946062438656a2ff08dc10c517d8a9a07c28bdc4591d2145e62b08d92a2ef103c69c51759d6245ce18b830aa2e315f42418646a2c308bc0f885b31e9139ae11e85651cd606fc8b04ec181ea3b4a741c3811d061d5a3bcc5f3081e0ea4388874107ba3b043bc516f88b2430a8b6c0b11f7d435e6cf8f46a1ab059c86a90d6a063068c818516ba1aa449403751698b7a128c6e98278a2cf06ec16d82271e0945966f8910aa2c716cc10e47398f161ce28b0c5b303e1457e6938d2d0c2e33ea8acc54b22b13fb62428feca2bb182c2eb515b851e1b2c38b4a71894e12a47238a7107f945661d78485089d455e01c803704fd3ffe2c6860b1ffd45563068f38a2a703ec23d8f4f086d350e6118d5d0792350a6fcc76d1c2a37e27f9c57f1c01372632085871b9116ae36c878b1fe514de29b85aaa2a336243c4514f81f63d3c8854e338b0e38ca453cd271a3e0f2460c489d914e11ec44e514d8c6a283a85cc5872171452e1a9842aa29316fc20451478c7e16347195145820e3c4a8a1c36508b241f28a0c60b090a195a7abc91d1eae255a89fc4851c6944f66958bc10252314a89dc4ff0b4544e61b2845922133b4c72383b5076e44242ac4f7180d600ec01a90351ee13c262078f08a26f1b7c7a15135849a3a52899c231037e35ea898ceb1202944be2298e851e8544b61cc872388be1c8c891512ba1ee0e0274ac2ef1d293fa62fa8fe8a247114c89151298b121362893cdd70849449601d80390989448e22f8d709fc315d47f05121876e3b4a791c3a91e45447e1b2837ea23705c437d43cfa2360f3a88ec6070bd2093473d8f1c9c27093c70950b7875242da809c5e720253f4e2df8fd29ebb18047ae511b89c60c346c951198c0a136288bc567212d2f6e08d8bdaa22b16043aa43bb8c320eec657511380960134270511188f235c21dec5f5048a0ef2266c56f09da17c4266510f9d1e087a886c5eb1e71442e07d90eaa16f127c85b51098396071c015510781960f42808c5eb20213ed60488fb51af544161d785d6a20700a418b90128ef317743bc50df8bba437a880c31b06f51de62f98778a1ff13d430c877d1b8a1d3c657859b061a0e5c1bc50fd8db210ec87dc5350ed943e620789eea16f17f43b64fe18ab613d47f090b69a03162430484da981718f4393872d0eda396429b82bc877b17741de4c099816302468050f78a86155c0f950d1a1a2042287ac039006a07aa791c5f31e4543ce0138108a1e305fc8774dc78ac6371a7abc5f51ead43be30686faa1db103c4f946ab8d5635c267fcf0521d61aae70a86aa82b7056c0f94c0b9a020f1c1e58cfe981330241e28c0aa1d70eac23c835f0879434e0ba90d28a3b0724711436b8a3a0dac70b415d8bd6057284dc49f0bfe05d484d4fdd8ab63f72874c28f0d821dd239dc55b09ea32bc39d8594a1cf14f42a58378a1cb0d4c18d50e38a02181426d415d8ace364c0ae84bea1c3179c2809074a1bf17cc207861c9d630134194802a80a7109c0298eb0a1bb139451350db9d1e0862685c4ed142534066858c0d0792340286cc0230135435e29184bea1ab404c036835502ce12fa869c5f10ade13b4266870d0c35434601183b89b1318ec1d58b2c82bb05746c45013898a404c0b34e1f9ca6387a867c23d0aca1692101c1bd049205d41468203219b379c36350cb996a076c5b950c99faa42bc7c144b19b8a1d3c25881d50b29431e74b90c5813201fc70b4e138baa0944709844e86d30ed41b48446a1870d94048856b070143060148309211942c61268e9a8a770d7c29d8f049f0713d47c182748d5b05d435690b0a17f3f0474d81689fab15c42ad827509ea3f5285ec6030ca939560ba8e552177139c64b50b9837e15942ac50b78bc613d427841318afe120c04a81310c9d3e262b58f88a16b14f42dc86549fb3157c2f184f509e23f647ad50b385c613c47bb8274a163139464b4fe5848e0b2c7f250af844a0a5c17d492389ea248a278c29d0bea186a069c0f301a513be27884ee9f8f145c7e34f398c863ce27c8c0f11f2140fe19a903e811306340444fbf81de3efa792c6011e493c6631c8f189e5f18e47974e7b8c8639ea7fcc5fb1ff11c7619c871ca13303cc84c4ffd887e3ff22d5c52f0b553da63008f68a1570924855508d8b124232803c571200d42461a39090a12b0124037503b81de40ea7c3c18d1f0d08ee2b2823a94e314fc5384fb386723eca7e1c0ed1f8505360cb814c9d43116c7504e9d88de3d62250c5f11d3904e625081388ed315e43b4505f835a425282dc1b320bd3f8e0d3905a9eeb06347ba4caf8ab632ba4e1c53f1385)) (q (ReplayFast.packedGroup 6 0x6ec44c42958086010414a4f559eaa10f287fc2d921fe38028cac7891b06466a8c9c249233512c62ed82d904ea1e246c1878d0ae2157425851778a960e028b0c5f50bba45828bac63d0afe06f43aa44f18bbe13c27c1c63d037615743aa42a185b209d43c68dc50f1617d4124863d093a176c7ea8f83139e32bc3b680ab05420a7c1cd82ff1d514586124863d08a611841d5919c896312c48554ffb8bb63fea7b8cff3082a17742fa8611049218f41e98467075210947b88d98a2b3227c7f28918a2ab092415e874522a306ec43a514581be226a898c1bf03d944862378d98a23715f44cf510f8afa11dc327447d8afa11f432750ff8afe43fa86fd0df122d44362a1854b0b41079e306858b09b507860f081e70ab143fe2be88cca1fb0bc417d44dd8b061372874cf2913513e7624f8f9d192d35262bf8d48a1bf0b947b750d59ada383c8ba802a9ebf089c7af50d3811e0d9c1bf4e1f8bea0a741228e1ea0fb02542418bc89fe70f744ab4fef853a3d827abd159227d2d06252853693c7162c7f7473984920af21eec9e307ba0bac507907d075618ec21689e307ba0ba417585f505a617747f98841107a1ce446f863514163cdc3c6878b1ca61334504860d21aa437c50290d31eae122c5a050df893a3f547ab82272162229286ac8df0bea3cdc3c48e1501ea45827f9d07d075618ec4f183dd05d217d416985dd214e20f486a873911be229479b878d0f161b143a090df140a43a448e8f57053a0914278849f1fe543a6420824d0bd645545048b151359437e46f81b90c7612742af91151359435607a88df22ee3cda869c24d221941f64f183dd13ea0bac083901f86ca1164840500b803203627f0c2490c7603ec60590fd203d3f7611e8d7b0a9a361a6f7c563047a361c6f744ff8b0613fa78ccc0b2215278e4f189870bea17748c984791359278e4f189f49b0f159411e85a1219e0d640488d870ead278e30889e3084a27942078fa29c3f43a486f49e3a286278a39cc9e507ba0b4c39c8e1e93c73c644f14f718f163c2659c876c93c7278c8a18611084a3c244f24e1f9c3e27921dec2cb0779278e1ee82d3130e229450789e313ca3dbe70f873989021c4439c4f1987ba3c0c1784f09881e037c6338e6381ce389489044b189ea12c26f7c5a1047a11640488d7b21861d5c67fc1c120bd228e2b18f708e77160c3bc443788b20d94899907d05e10f764ab83dd086e3b34451891d053a3b542e484cf1416177439d8fb11e82282486988de8e770f7421b8d7702063b34451891d053a3b542e484cf14161cec12a8eeb0bba33fc46f8def21a62822725c53d1c95395e2c68e569c973eac3a3c747070137be0e18589090e44c401c8dee99ff0f7421b8d771146070c2c6822f221d1cee1ee8e4b086f1cec21b83dd0c223c2478c8cff0ace3bac71182c30a9a073c2e085c904aa398a67fcf6f0e7603d445288df13ea282c11381b905c233fc4d64f199e121cec21b88a511be2814505891d044e3f82784c73b086e0f7477588a30bea17743088e95058a17042e482550206465c50588a5140a247414e814b1fb91cee1ee88a3201642247b58107090d10de1ee91451e2603d421b8f0907ba09348ab88a310821cec3058f3e9e130f7479688de8e770b84784443787ba37642a68f2d114617d42dc85eb099e196c22d88df141615d44fa83ab114a1574113873b08a210da39dc3ab0aea1574113873b086f10dc394874f0b2a13d4502473b8aae15142ee8a050e760f1487f4e63a24a440c7314b1788f63c62451ca0f1146465488d83ab0c7617742fa88df05c63cdc58b8f570f15398e8a890d49c6707242c382371cea158c7648e631efd228e8ca83dd0c223bac1628ec9020603fc2e085c9114638cc8cbcf030ace440c86a91250b164546889802a91470f7476482431dd6465488d85f51e0605b471982e508f632d48a888a29c670f7476485d31dd6072411b85871cea38ca78ccf19086d38ce0e486430ac620f47068e32a32b446c1ee824d058603d421685f505ca18d432591778f1238548b0d0eb135943562b3912521aa440c032802a9e1318442128e251e12279288dcf6f13e93fe621584049fe7282414684e30c1a446a7bfc6431d92174c7194f6f87ba041c16185d51db93cde1718ff29c4f08bc71345ab837e458229bc3af1e6d0ef614e82d9049217bc31e85ab0a6e0ef2223c2d90492111c226845b01ea465432543bb877609d27b4c1bb1ff108ee0d58dfb047539ae0dd82cb1ff1387e2408f6887bb255c1ee82d7130d1c4e70f8712927b0b9449e43dd87ba261a6c4c10b04ed2c560dc8f6e87bb2c541ee917689ff158427f43dd87ba283c4f188a51b121da622c87689b130f74735895693c7465c4ab4769a1863b7c3a3c35107490f766c4863d0bba397c8a089e312ae28244f28f7f07522cb4387874707ba282c2768769135939ae50789ad1e521e246c19197114a39ac46f8745233303d47e55197935a15f41d781bb1fbf3b043b14e27837e3f7a6c4c24912ad2c566c4898687bb397c50485f52112389c4f2845b081e0f7418f89ac93c71844212849f162a103c4f14d8992ae17d48cb85dd162e27d46c487892332283c8a68d98a33327d44ab91971ce646628bbc61113ca10948bb5197a32e255a80fd01f057946766cc8df90f1614bc3b651998bea) (ReplayFast.packedGroup 6 0xefe102843707160ebc2ee817d0bea092431e83dd082a21bc43982d71da619c407a8a1d093a3f7445c81bb0abe0af436d86d91b8a1d043b6861d077e0a5c25981491b1110de21b820505660f7420a877305ae209a21bc38b040a184421b83dd082a1164808842b1ab91dce2ee86b182fa17d449c88b9053a0b5c76c8fe48ce321cc769816501ea041408088b902ba06ec27182bd1dae1fba21bc3dd0716081422c8365114608141d7917b08b611646be8101020a03d41c5856306ca10540be85f504920acc4398a1d1c120b5c21b88b903760af436c86dd0e82198c3f7849509c6139c1cb8a2706f2160c306834909b110de22c89b9075e35f41b28e8f0c8242e421b88fb012a2f1a223c3c518390e2e16b820507ba352420a83af0c8205f42fa82490c7a11641b28ed301ea0414080838b0e1a21bc43989b9143a159c223855d117214de0488e4b0ee5111e1cc817d10e621bc7048415040a17742fa82490d62289c86a853712720a7430e877d0eee1dd43a78d830d8213343a2828d09c6111c47d45378c8217ac127853687170ebc8bd845b08b23b4c20a82b3104e357459e83eb1a9a3a3c5ee863d137222e42b9838b0376157424b86630ce135260be8a2a904f116478182f11a751e562ad876b89ea3fec7f884cc8d6315bc2768794899b15cc1cc859289630b544604205896213341ee84150b0a1dac30585f50c22133c16982ed11ba26a42b181bd012a160410283a3013e10ac5ec42058b3e169427182250fde08142e18774899b12c43b5860b0bea27ec1ee882711ba0b540de8575099a27e44d4839908da025435884e30fde1df436a874f072214ac2c946b18b12136c8948171063a081c1c98e5d0d61209e73084b08e1b17747fb8634899b17d427684cd0e1a1fba3b5c76b08a63fca3cace110fdd1dae1d585dd0e3f17d438f44b182fa12c44ff471f85ae3f82258c5dd02fa17d425889b8879f19cc3bb8707079e1fba31ac49d1efa3fea15cc1bd057112c61d58f18888f05c40f344339b0638547aa443181be26f2150c413137909ce2b285870e3d05f68cd82a1086205f416c8249232a111a0bec17d0492111c0dd878b0e821e3472982a1233617d431e88dd137e17743f784e304e627dc24e84b121761db44fd89f91f02277c87789a902e21daa139c2d90f12360c150827322b217ac2fa919b0f161d044df87ef09c6159c25f81631d4a20dc419806e82fb092416c87891b06111c0dd82bd0f161d043c682a1233617d431e8635093a176c258855f0eda3e040be91610866446c3aa417d906620dc4fd8587046e158c4df89df0fde138c27385a313f20e8c0f3817d00dd18d612482d90f12360c22381bb054209cc8cd85f50eca1e246c1878b0e8220cc41b915913ee26fc2f585670fde138c75284bf02c601ba223c27323360a8444f916111310a862fa82a121fe0b643c48d8304e60a848aa80f508b20d943229080877727a44178917137a057427187ee86bb0e642cb42a1a336448431e82490f160d7424e85f50bb61db41d382d90d8a0a5432082a10b0e08dc22c83651da6111c4518105020206dc4138dc685430e9c139919b05b217d4124845906ca111c0dd879511620eec150435d8f161d04139919b0bea0d743f7919706ca11643c48d830f1a394c16c8249057a111c07a83af0c6a26f46f2899e968315c42c9435d8f12360c320827305b21914124845906ca0d742c3908101ea0af40db81bb1b8e128c454435d86ca1904139835d036e06ec45888a909da128c2b3906f11590d76308919b0bea138c22c83650f12360c3c5864105b2092431e82bd088e03d42df83a70baa1744225835d224e13b431a85dd082a3c2231ac3650c82272440f882313a2159c2c59108877b0764114435da336190413985f5049218f445889d7142a218c43083bd0bba10547b889331e2a1db44f785eb143e2ce45a089e307d6384a139c2730bb617744e482730bbe17742ec8569224a37cc48a427386ba19042fa8f0321fe09cc22c80910ad60d948618edf06a23edc18d8305088e06dc6bd8559047a392a139cf0306ba466c2fa878b0e8218d46a482731dca138c01d8619082a37ca6a4cf0306ba22fc48a8d4901ea3f2c86f46358f161d048cd85f5053a187420a841311aa26f48cc8d4886bb466c1ae85d90bb617742ef89bf08c236643c48d831e0618d42b491251aea37ce41181649aeb09247a588be8c6b09247a588e6886337cc6cc435da33617d47818f370f161e243a08e151b060d746ba84310c6935d61ae85f523363c0c79b87891b0638543c587410f1a394c04882d9049218f421889f711ba26fc24e90bb082a0eec3b689f90c3227ec7c084e30eae277c3dd90ee88633c348cd435d8bea466c7818f370f12360c3c5874106ba10c431ac833106e26fc0b284151aea2462218d19b049245847a588d486bb17d48cd8f031e6e1e246c1878b05b21914124863d05660d742968529057a1db421888dd0c6a46744d4435d88a217d48cd8f031e6e1e346e287890ad6024416c90c913ee237424e827522ea27ec1ae8e829e6f366479b846111b943266c18f0305b20924864823d1af606dc3b250c985b217d4124864505663d2c17888f32192239a89dc5832275467604a848b05e2027c5e449cf8122046213ac2750f161d044e784931ff5466e1ee89c0a32f)))) (q (q (ReplayFast.packedGroup 6 0x17ac24e85d908b6121476f8a0c8a6717a41189135145908c62f4853311ee0b9c2f485af046222d22d7c5e9136e27644e389fd0b5e265485880f51dfe43aa118c5e9136e271c4fe853311ee08c431c85eb093a157c88a878d1db13ade2fd864e938f17a42d78e4b132916be2f4853311ee276475b89fd08f603ec76b8f510b5e3d2c36e872b138d3b5e2f489d90f1238544e34eb78bd208c429988f70b7e3b048bd845b1d6e3d443c48d830e8a25aa75bc5af057a39643c88f4c9b931e347a6468f815e03a434745338b7e17a4299899513b208c44db8ed713fa3b0416f8dc91cb21e4476c4dc98bd20af4124896a8a67072404985870bd227642de8743136e27f42be835f07563ada118c5e913b206dc29985391b9227f41d58231116a06ec0dc899511ee3ade7858f1d05a603d44b5847b087a17ec8524231812617a475b88f7046206dc6bd4eb78bd206f44ca90b101ea27646e489fd075614e423d843d0e561e3c7a64dc98bd237244ca85c1036e3ada6e4c5e9012616f40de81bb11ee372445a47138e260f8a330c639049219846f64f09845e07aa049c5e910ca219c7848093201e26524e6c40d13e1024e78480931e3217a42b885bf1da603d44e6876312d53c2678485e913f93c9607a8d7c9e3317a45144f098bd2276404985eb093a17a42e08a29136e156c76b89951e5a23dc2b9863905ce3bfc87580f52162385c45a81b7044e14ea77fc72b0f1e3b66794896a9daf11dc8a74e578ae219323aac3a9081a3b62049c7550bd612742f485d913b228a404989fd141a3b5c4db846d1cae3cb47ff89951dbf27c41d4840d12d63b6631e824901be180477f4e578bd216fc47b8e571dba265272bc5e9136e16fc16d8e5712d53b5e2f485bf012627f416982eb05da265447b896b136e395e12481bd141a11b404a917b1da6121407a89f101be1b5a049c5eb0ab617a44ec849d0b7218ec4db857306be36a447b809305d626540de91648127156c24e8a0d0ae60e6404947558bd228b2049c63b06be448c22f87290daa1d541c881b7012637644ca81bd037623dc72b88b49d07161c3a14e678b7236a2731c2ed099d397639486d51e79394e1cb90ce9c9716fc76e4e3b82ea0b84663465b85d637642a6865a9c3f17042df81071c2e155c2274e118b1a19522d1c3970ac6168a50cce431de517ae2f585e91432272470f8a1d0b7238ec2678a151c22397c32a88e71422146c2a684ed1bb234fc16d898a9c23163432a82ef1c2138ee1758e109c3f17ac2f48a1913923fcc2378e1f11ce15fc4af80cb13163f44426884b08a6403c4fb4e1f8bd617a450c89c912be032c796898a8c8f15f423b86469c270bac7774e119316032c4af49d5819625ba4e6c1bd037623dc78188b4938f43ac4db496192c2032c4c649c5938a275427389cc9247248c4e34e058a1a169a399c73309f937ce2b88e051c7512f62b0850d208e12f472d862c9bdf01f40844dc7890638a26ccc38718c936262d98bc09b0f0d648254d7588ce17e471d4d5d8bde191a6a6c2450bca2cb2104c1a3028208240c043958daa0e526a4c0e501c6181c7e24b3d99da30141e48ce6859309541644b39815e19ba598c4a3231927a62e99168904f159c88147438c82371a38fc19f21311c362b0913a88fb17e423e46bb8abe3d6a102c2a904091ac611791308a6f157c7ad814b0e850f762b185a08783139c50b42659cba1b7211dc609225108160d68276819708142ee85f50c22092431e83dd084a105459c86b107ba10543088205084a2ce4065871f077617742fa82490c7a245c14e861d1a1e1ddc35d8b2d07820994165882711360ac429b823d047514de1b280cb07ba105431f83bb08a208142ee85f5049218f4417882d122e27bc16b829d0e1a18744f487770eea159c6c186c11fca0a3c29b914493db0b2c45c49e181be387a1ddc3dd082a184410284250e3e096459c88271cc6319c06f83dd082a184410284251672209c16b8d3905da236c1dd89a5012a41245ec43bb837a081416b85dd0bea092431e8ecb22f60eec4f683a709ce3e72413c0cb08a608142ee85f5049218f435889de877720b48bd844b076e03d408283bb1dae0af238fc2050bba05f42fa8611049218f41ee8425082a2ce44f986b18752278231ac7bb20e9032e06583a90756081430883dd084a10546ae845913bd0f3e0a08188877f161486740cb840a17742fa8611049218f43b980cb07ba109459c89e10e3d032e1e783bf0ee608142ee85f50c22092431e83dd084a2ce459686730e1e1ddc383861d0c320f4414b80cb04ee18d4451803909c6161441789e909ce27b46c386091ba61bea31ac5610d610f3e10285dd0c221dcc1ee8425079e1c7c59c86348e3f17d4124863d122e0a7430e877716722cb21e7c7730c22081421283dd0bea092431e8b390e3e0f3c4f7471f87ba18d62ee85f5049218f44f043cf8bba18d44f485eb0ace0f3a1dfc17d040a0efc3b988271fe61c7c22c8b308e3f17740be871f13fd2cc63088205084a17742fa82490c7a2cc44f0cb2d0e1e228e2348f24904f05f410289f28ee710547f943bf877e0f7420a8611084a399a358c5eb079f10542ee8b2d079d19c616b82bc877f0eac1d489e0871715cc4dc4205840a450c1c582050bba05f41df83dd082a21bc43986b1086f08f46bd854d1bdd) (q (ReplayFast.packedGroup 6 0x384e033842a9bfb019c308842a9bef181428084de9bdb162430491129a4b141488c4c97992e263a13ac5e70a0209d268ec2df1ea236143c3413185ce04c268dc3d507b231b260ac04d20e12f1e0718ff89753391486682069337347460b83c91a49250e3c48d830f161af43c686a71b8a157c0dd82470596178c0a586bb1bda0774131878304d212cc1a0819d1929228e16b8f008f2b026474b8f0e8eef0b541248dfd215e0a323b5c34b065d136e2fe84da8e7717dc3274737811e0e02382c5b10879148625284a30a41196e16c9006889f0d94227463583660ac230cc0930f7606040d282788bd706b40b444db8af237da24bc175175110c63209104881f024c01c803704f90eee049824d22ae401213ac6090b1218d426d4093812610c432d840f077617cc2ec82750c321dd438284751c7e1ddc70a899b127e442c4a342758bd6024c27a83bb085a196c1e982750b721e5470943bb892e1cdc2dc82750e76162488980930862203480789750776251a39dc65b012610c47f9840f075217cc2f585d91366139c30c87750e0a228c4a347379352125e32d82750b721dac24b8bc68bd330541e58d1a892f196c04984311fe617a41e984250cb611942ec85eb012610c4207894307a616e47d1873b0e6e196c23280930862103c2df8497093611441cb856306ca46247694bc787a61e562c284870ca51dae04984311fe617ac04984310cb6103c2f9879513f62184431900f1ccd1d9e72f84cf143d196e04984311fe63a1472582750bd6196c0658947019614cc3b389551fda259a32dc09308623fcc13a85eb0b72196c49f85af1cba259a32dc5eb012610c47258e8504ea16e43b5865b1ca6399a32dcec3012610c47f98e851c9607dc13a85c10b7216bc32d82eb1d42121486382e1012a27ec2298bc69d8709d42dc85af13691dae04985f508621dcc7f98e4b04ea17ac2ad84f50aea1dac7fd877d0e9e1654113897505d63b3444a4e85812610c44cd8e329ca7161489f8ff30b5e394c06589550a66251a729ce7312ea2614891835f0e521b5424a8ef31ca62232709c43104ea024c7098e669c6738cc4a94e6792ce032c4c84e5d8ece251a725c43104ea024c2dc8da9118e032c70988c89c67032c4c042318c7a08c23b3c46d082a13d43b34e1f8ad644aa6d3c3ad01f610f2118c47901f60d7c11886db0e52365e6d38f4a8863267c218899b12fa09d42df85b91b2e3b9c46a4d97938214cc8bd89be8a6711b434a44319382266c4be8275012617ac2df85b908b6365c4df8485133e26f42f984130f2a275c267894b05a60bb421882490a6623526cbc45b133625f46cb88d5133e1a5616d86949b4f16d421e4d979cce09d234ac0fb06be369c34a8e151b0610f42da8786928717cc18f8579128527560838f6a9337384c13ac275133627724e3c095222211e472e4495893a12523b3c55b099a0e643b386630935266e13a80930b7e266c76e8970935704f40e8499b84ea27fc4d5809308f23fcc3b9899a935709d44dc499ba246114c742497193aa265a49dc46d135509d60498275127611bc7f9494389ce3fd249dc275127609d422d80930906250c0be8e1f12e124ee23d848313351e0e0ef80a703b91de64ba817d128d1cee4b2873b12a51cfe7168ec28df7259c0be89908c8f448c6cb8646892b157c3c14275812609d47f984948b4715ac1bc44bb82fa252a24ac9c104eb168c25d80930bd617bc37d88d505ce09d44eb8f4d0f1a1254411881f08a218e424e8eb9137e429c44c855f037244544cf46fb9e5a125225dc4951e5a12542d188d51e9a1e2470a86fb01ea1cfc08384bb137d1cfe2d1899e8df712542d188d51e9a1e342f58639093a17042df90b11c2e22640db855f133e445476e89be8b471cfc37d84951e5a024c2f784150ef2168c325477985ce231a39fc6fb092a114c72589548df7024c20a84950bde17ac2ec8f590f161d043f78ffb0c3a138c27382970e7e114422987791e76024c2f785bf0b723b744fd85830df638cc26c817111ba26a418e90a28ef3216c42c8eb913f11cfe04984151eb2168e3c78663092d125604985ef0bd616fc2dc873f1eb20b940be878b0f121e3c3a08e150cc61de420a8f6f0fde3fec4c8898109c6139c4c785830df613640b88975063a0ca489190a3130a232411b90f11276168c24a493b8ff61fe4228893a8ef3024c39f817d12f91cfe4a5873f0f1238543c58741012617bc2f584150fde3fec273893f138e3b5c3bc84531ea53b5e76088ef0b0e287a760c5830b1623ca3bcc0930bd61d042f787ef09ce138c20a8ffb0b722594889877909b2259c3ee895312aa231c194918321e20ff24e3c5b901261cfc3c585eb0bde1d0420a8ffb0fde138c273893f05be1e346f3857f037a251c04a820702e2271c26d8964938f25942c1896692770ff46be473f812617bc325917105be24ea36fc46f1e991b5e0dd873e8a6706f404a8ec10dad08c60de9114812714cc04985e9046228b42c289d90bd612742ec85b90b5e38dc89f896b132a283422d875513e114ce2f4853311ee27644fe89c7132a03ec4b589b70e8a1b7c88549c78bd2024c1188a2d0b7216be17584ce8a6717a44ec80930a6626542d789fd141a25ac1d5845308c61dbc0dd9133116916be2f48231145a16e477385e90a6626541188a2d13b2) (ReplayFast.packedGroup 6 0x18a477f43c180120212101c5d30b7a09ec532417783220a240bb408d89ce1394514407b80f625bc428808d05a6154429f82d705c2232c3f28203045e07b2101c07b05a60234428896f05c20b5c46587e51216128c42e8203111e052c1e084e890bb0b5c4c6485180f60b4c2a885d31af1213e023804b04451f962a38551094a36cc532821a811b217425284a9031201ec4b7808d05060a1454880490fca22cc47847e592de0b8403d408d9156154403d82d31bb21294254885d0312080c4b78ad710a202344578f6e811b2174252855100f60b4c6ec896f095206241018ad710a2151c29f808d109e1684474408d894a2174254818904062b5c3f2808c9157080c2e985bd04f1217603d82d30406151c2a885d3094a16f442e821b1b6609e242ec07b05a6080c117885c90d70a2c54a485d8a8e15442e985bd13d209e47b7821a909f2c041418ae289d32b14568828309d22b023e0c53f1f8d01ee03d896e8f5b129425481a303090f0610185c50a7e16f427186370c5a0f02274c4a50952069c0c2407b909e3ee43d68b070406174c2de84e9152e01ec74f827a80f701ec49c44e980f6080c57c85d30946129425485bd00820a240758ad9030a062410b8db11b66062c0d38a6115d609e458780a30f82249c79b84e90d6d01ee1018af910ba1294254829910d62b640c482171b6236cc5308aeb158e29f474f8a9702362acc03d8a3f03ae01cc114486b84062be41448a9701c609641018af90946129425484a7016e40a480e816b161e01b4264832d16112176024804b11551eb6435884f0a8e154429f84a50f5a270c47d822f10ba07b23d6c5510ba623d476487ad1c2d23d64cb89ed127121ae7dc884f0406174c2de827910d622ce25484a30b7a080c2e98279116605a403685eb11ea12942de82030ba609e46d9827b081e17142e884a71e7e3f5c74f832d11f2037c4c1862d178d23e65488aa709922a6a47ac5bd0406174c13d810b0406174c2de827b1d3e080c25285bd0ba609e46d988f50ba203ec76989fe9167080c2a8853f115e22cc0f848f5955a2a341448ab09167174c20785bd1e0122be11788fa90d712946d985470aa2128c2548065008e1ebc0b4822f043921766d99162909f129425481f703122b944278175094a21740fb87e51e7d213e43584a5095207dc0c4884f15c922ae54b828915b121ae10182b303ee43f42de85c5040622ac316862f06b621ac25284a903ee06242e984a31b1a08f47b78279115e05d479e8ac0915f128c2528a13115e3dc449748ab83ee129445988ab01962532459c4a5095207dc0c48ae490d7129425481f703122b942e285bd0406138c31681f7094a22ac06589ca90a30b54427c98f02ea232a11fc97113b9080e49a8b45143624d42a38551094614fc2528aed11ea080c2d083c1144225a4155817514062b040f688b2840723d457682970aa2174c252822505e635e4427823f144225a44c985ff0af60b54101423f835e08fc158853f126a151c2cf806306ae2142427c1af047e24d42a385d3094614fc25285bd0556455c1e0859f06ae39b4435884e91eb08fc49a85470ba614fc2de88f5035e23e415591570782167c31b83570f5e01ba47cc5d30aa20bcc6bc8a6513a523d629f89350a8e16845768a2a91d3128c25288f111ea1394474423f926a17142de862b047e29e2455ca2512da05d447c423f8952128c49a853f0a8e168411f823d02d2174c2a882f31af216f42cf85c50c562b4c5a288ab13962c440ed8a5112c20dc456d4a7987822d12524ca79150d0f0668584a3094a28a41e08a2090bf217c5a24a1b894a12a480d496192c2286a521cb1d095a2b2a4edca4314920f2451849cb894612944ed89ca90bf2b942648b2a8fcb1f9442f81750f5d2bb625184a51e992b6e5a28b1f095a2b4a50bcaed15e524d656d8f9d055640742a8853f03da3d4a459ca17116624d27a9c4a31f453cfe2a885d31ea52b6e0d98f9d0556407425184a5095206142a885d305e635e479f8ac115b63cf41178fd192de23ec16a8996896312c44854f3f92de3cfc7dcc4a5144d3cfe2e985511af205d44e9c4a311f624e44cb822f1e7d25364e9817512993e8e79e8ad29f3b1294251851b03663bfc2a3853f1efb0be42d24f718d7646147f248b783663bfa455c4a3094a22dc4554f6f894612a47874f3d9e7a24e2544cfb915111eb63d687af210d2ba65748ac503ae28f27adc5c50b7a18ba57fcad709922bfa56ecac1095a2b727aac441091522de45b84e7115d21ae42f84e710d5276e4e984e713b53d4e8438e169e9b437450e4f3f9e7a22e41658ac6811b174c2078551094614fc25485bd04f23f5c2f58e09011a07c279eca1d029622e279bc4a3094a3cda79dc25f1f7d1cde2a7853f0e6d3c6625484a71e313cde49384e5125d2bb653d83c915d92bd65698af503ae2942685c4a51a153c661fe8e469a17342c27a84e51449342e25184a51a16286a787c1a902d122ce0a588b29e17091c2f181bb029639bc5b082629e033f5c0468e08995b097412f8cac9dff0d642904edf8a8a15342d04edd8126455c79f4ed986ae10aa76bcff314193b0e7f988149d0b17bc23084530bba1dcc39f90028a33145c28c806e9a8f2f541c68d469cbb35646a7838717bd394e1d78e909c97181c2154e3f80ce108a6aec57d1ab9))) (q (q (ReplayFast.packedGroup 6 0x32454b83cb0b96295405183d515262a9c7b98a8f1b7212b448843d580ae02940518a9d0b3a2a4a069c61701a5015e1108113044204342e885d301920f54110803500ae153c25184a90b7a045c226840f014a028c20e869f1ee616743d68db90d42046c55e46a183320c34252888f0e6e38240268a49009a066405783cb1f761ed4584826115951a7e08d8aae881f045c0cc85cb00ae294c5348a57015e0f2c7dd811f12c10f561108035033217442e984a30952129c2de83d51ee61a8408680c91b72103c5338a5314c229641e482610f6a023c015440f8ba608841ea810d022e16f425484a31ee636e40cc80a5083a16742078b3715062b345858b33095a0984810441d82362ae2207c4a90442128c7b981990d3e10742ce840f150a29dc5038a87078a26ea207c199061a128c1e4840f16522c245658a431221103e057840e8d4308842e885d30b96043406443d5844217442e9810d0192172c1ea86a114ce0f643d846a187a602940518af115e610741ec8aee87ab1a843d880a501462bc434f83d48f63297453187e512611a862e885c5063a10141ea80a314a602bc2078a668b9700d425484a70d41103e02b905503310f560cc830d142e26f2110c05703320c342e580a70442103c34f841d07aa2bbc5498971022a29ec50b80af1f750f5617c840f0b3a088434f841d0b9602842e284a50b7a18c43d687b107aa2a845538a9511f21eda1eac7ad0b8a16742de86310d3e10741ea8b03094612944ae896312a225a444947b78c2e258a1eac2030f5a17142ce85bd0c621a7c20e84a51606258c4a88adf07b20f544948a628f631eb43d88aa905122b923d8c7ad05ee21aa34fc5c50ba21a7c202440f8b9602a459742218b9602a459785cb014e02841ab822114ba011c1d2842b081e003c04d440f8a8e14fc28c85a08443172c050822105f21ee42ce87ad11f2103c4a68a6d14c6132452d440f8f5a174c2518039006e103c3d8896915fe40a43db47b18ba6103c01b803915c638f458082890f611ee62ce83570ba6128c25287ad05f223a44a68039006e211420787d30f7238f40cc830d095a2b745528289151d2536023835700de25347d348e98332128c2528a5514da296c52f82890faa256c3e984ad00de06a452c485d83320c342a7853f06f91f9620e869f8696408a2e5c5cb148a28cc0cc830d0a9e14fc34f87e514691a7e08e811b148228bc1108a47013e02ac1098a3a8b9728cc2e5811f025228d47478a2e8b97260c519869f145e172c52380ab1476217451c8a31015e016417c8203147a29f41cf45cb949a1a7c51780471306015c2e285470b9614fc747809b013e003c4748357074a398c89c848a91d328cc51880af03320c344ed8fba8d3f260c518819905fa28cc02d80a50146291c51d859d149e23a4525869f095a28dc17c82028d3f06641e583130de21a2c34f48e9814628ec08788e91469260e08a897183320c344b6c54f0a7e0e02494c047006e066418685c50a9e174408a90351e320d5c494496983320c3452184c915b9088625284a7044116761ac859c86430bf4190496194c63c6c535492f9ec64132495c33b1bb924a62028486923f41e43344893966e40ac594486b95ae21ac57d407d80f201f408c4889894a247c495808d09ea24a2152c0a70a9106660cc82a487af06cc6ea42a5963e42b458f8889112629bc1eb82a492571294495891e87af027c74785c5125e36a424542a58a7e151c2cf8e79168a0f5c152489391262c7a4a6c0471cd924be22c8e468333066458f8fb706a212946ed8b2b070e2cba3bfc5c50a8e0bdc32a472f831e07640fe822888af02bc1cfc2891f7d06661cf8b1f11262c7c444872f125e153c2e884a3094a1dfc5948a810332045c086844d156e26c44d9802f068a029401f84e509d61c0c07480f115362c940918457164d06663bf8199165124d633c8084833324bc1a280a5033124be2528ddb16450e7e58f839f125d1cbe08981150e5d24be4498b2e91e303a459c48e982420bdc520459d894612942ce48b38672424a449c3511f6d16762ce8d8c9113128c2539058873f0e7c58f8397066e029445981998ba61cbc08785511c2e116408a90ad094612a42538fb720b201b44748169033229d45188a7f14ee076c44980fb111123a62a885d30b7a270c6bd82f904f50666017803f094612a40b488e9156628fc5858b0f158e01dc04380f1033216ea474c5bd0ba609fc4868a7d04c22aac09082f5159122ce2a785d3094612a42de811702262c345428ec71f0a128c254816d11d22b3a1cfc54f072e0cdc052803f163e14fc228839f0e5e04340898a7521a63b1c4598fb691d3098448648b38076128c25484a700ce01b41aa8353005605a455f8abb015a2aac07883c7033219ba457c58f0a3d1cbe2a7853f06fd0e7e22885d10a9e03d422689a9073e114c4cf445787de121a1cfc0f5066e02942a885d3073e1c043978e1708ae03ec4ba477f894a376a1ebcb2f1686124459d43d58efe22bc1ea83d7153522be59283db154122ae2e285d100920134202476b8a9e14fc3b5488f9412274422989f8854b0a94506476b82260e02350c0471e610a9625184a5140105de075828902ee0a9435086d0883b1294253876a883310643b9841c90bb068c1078e1a90a301d405380848fcb043c1c044e98366) (ReplayFast.packedGroup 6 0x9f2292c3ef01c90fee07180e507f63f12283c5070df9147e0ec88508997003c6d244c59cee027c04d83a500fe161c84544c1801e361a189c2fd066a0c4a187c2fd07960c3a207c02d0142197a197c02d0cda19dc83b42f3899615541c742d5801e171c315904b0eb509e62b9839909da17c47f885988113076c04441dd8aba06e411381dc83df091414e87968307024c13c406b867e0c3a034c0a3014e2d3a031c09304a209fa01dc7731dae10344bf403983d607c409e816a806f162c871901921c100d62b0850d212d00567798e4321d5004e011836721a62bf41c0401180660cf4754400f801e024c350801110c2158c39b87f900c61f7443280cb103d00460f787a9098a212c2c7806900d6004429281ef0f5215d4179886f001e004c03487370ff206043ee81bd05aa3404356885880231abc007c7b103de004401b8035002a003c3d44035807200ec26190b50981003e01b801300d207bc3d880111cbe060c01a800e806f1ec40088e5f081e004c01d806900d6147c291832f217a14f480940359a7e080466a40158f62004472f8757081e16dc00a885709ca211a00ac0110f62103c3dc400f83de003c04c87bd006e00e45d28b7f04c22efa008c1ef0f520044035840f074a1ec4175803500760e0c89f880d107a1fe42998832802301ac3d887dd0022038c0f78013002a0cac846806b002a0cb442c800f03de0264406882d012a0c7c06f8b888f7300d401d806b217a0e941c14757881e2182197c039007601a4035832f0ad2148c260440f881e21943de806905621d5c03482b100d610ac67d829d0f961dcc69347b185e621ba3abc7e50fc516de3ab85b68f2f178c7a2475789ea139c429474986be37c4891441d99461f4c5b442f3806e00e43ec87bd083a00dc01c874905e62fe23a4c75703de01a43a482410f861f742fd87cf0f721fe2179c749083a1f0c01c825d0fc60bcc3ee82e319691d263a4841d0072328a3a4c75710c213143e1441d8eae21843e1841d098b08943e6441d898a00dc01c87490eae2184262841d0f2e0cbc425855b006e00ec3f3875d0f6212b460e82611a3d1f9e3e187850c921f7220ec4c50296107442544c5806a21942628b6921ea1e5c3e9c1db19c113163ab88610f8613144258fd505c61f72262c75703de01a412088610f8600e401d85691dca131426087bd0bb2138c85987dc8f9b089c87a87968eaf1f4c3ab80350fce1f340eb8b708f9b1d5c3e987cd0fcf00d401c8b5e8fcb00dc01c825b04ba2fe23f1c037007232a41308c0e8fb3024c13b8d950fba0aac3fc817d10c91f4e3e1875703720b9c41e86df0f1a379c782880c8f9f091c7c547cd807232c23abc03500721d5c3cb47c383de1ea23dcc0350072070c7ed474b8b06349239bc0930e9511de1228440883b179c350440f8ac6018a0f7c4771c9a20cc40f83ab08ee103c3cb8f2d0f7a1074425814b0bca0ba40f78037007200ec1628ec901ea1f741218b1705ca2fcc1e58cb2883b207c23b8f2d0f7a179420e81ef007200ec2f384c30a02216439b883307563b243ee824308f63cba39bce4d08ef1fe423b87dc8cc31e343a78b4088ef103c3e18797103e1cdc2f0849d08ee07bc2fd8037007206ec3de82cb029619843dc83c317e11cde39b841c8f8f024c76247c3881e1e5c23b81ef0ae239ac3de47b98f2e1ef485591851afd1ec62b88594865f00e401d832e8e6f00ec425855310c11a7e02088f088ef1abc20ec41d006a00e47848796883b21943d887bd103e07bc01a803900d21cdc3fc864303921f0c3c587b905621a7c20e8587046e2ba43a18476883b01a403587dd03de21847ec884b094610742b3858b0ab20d9423b47c38e82207c43287b103de17bc2ee869f0ee6187239bc2b30e6d1ee66ae880c8f6f17ec33047b5843e378c10c47b183de3cb43fc817d0fb917460208e928b9711ac6ae45b789da2112220c49d15a9109e1d685b71de90f360ec8ca083df07bc6d5886e865f179c77141ef8ba2172c2e8832f0b1a0044007806b0f6a07bc3fa87d901c6042489f842710563b5c06f8037007611a42068a9f17ce316c1e6875483df1ed42c68011001e042489f87b100d61634008800f021244fc21387b5006a00ec76187b703de110481a837a8f6f11a401b803b1d551ed62c68011001e01ac3f587cb02120b5c89f842710261ed440a432f8ba20cbc3f5881500d610ac3e582d70f6a398440947b58022038c3e588190826037c1768c54865f21947f9801500d610ac19787b507a60cac3dc80cb0f8e1edc37a87d28f6f10543db47b980d600541e9832b082a1f9c1768e5f0fe61ede18f8d4a8f6b1ed473087ec8f6b10542c680cb0f9a44fc74387ce8f631f3406587ec865f1f64008801500d201ac1768da91cbe182c6d78857065e039c415840d10120c7c6648c5d051634c23b7c4530edd1eb618f8de88e6f1f7406587f88be317c427687ee8d43159c89245d19dda174234fc7dd0f7a0a7443245d18fc621a44128f2d0f860a7403482b1006e00ec03585d1085630222e8c10f0589172e3f1882510d2032c3fe4477901a11dc419441d807200ec2b391250982179c291440f845e43d21eac04b008e155c2a58222844311ec24188028103020404c40c98b220d1435b4057833217442e984a3095216f41108057022e044c0868aa314e6)) (q (ReplayFast.packedGroup 6 0x5b425485d6812f103c33f809691fb132447e4a498096068c0374a47948e30d41308c48948f097412f8c36948b00fc5c64a439b2217247904a3d947a31d40938c28947f2ecc63b811b188d28f6090811b188528ee2a281c7037e053a51cc0ef01e2343a51bc021004a042251acc9117be048469e4a339b52027a518c04700dd166e0af82a904ed166605080a9176111560d481af04ed10be21784548a4f166c2938598945f1d742c94a2581d62fa2510c58b2225286e4b48db304fd285e0ec808a942700fc5c44a07815e0382495c0451255280e10b87ba940303bc7de80d48ad315a44f6c5e71b2520a61ec88288a6b0aa429a493b88c624ea19ec33d20cd27a631f8641091119f619e82fd0cf909b6049826d0bad276e660818f19b5274e12e82611949272e7d483129387211c1ad8ebc9377065c83249b3834606024d3c3a9096717e425947bd88261ef24c9c3ab1d09192e1d5864a92c3183420241d783ae2eb45a581db17411dc6077866e871339741c4838517a11d860cb819b1945000619e8000883b1074278cb5f09e119265c08beb02362fa229cc45312c114c62988df882a705d423f831f02a5134e3b084cc878315e43b8430b8b92170431685130a2a01ba03cc04700f21f9c185802a872b06fc25185690ab10556705864882a702542c08e4517521b1c29c839480b3001434386790d3a05540a980590781001e01780068657436419541e18276134c02584b91ba61f9c0f0498d8b16438a4c1c40d1aea119c6cd497f8752180478f4971893e17f420683a9063e2cb43878de892d3050c0c2496389723faa4b0c46301f644dc7a3495d863a38720d3c04b034e01ba4adc16f1fd60abc3194959827e05b239cc1bb0e7125060dd82bc924f17842f28926879b2dbc1e681d503b62d9a1e6c3cd16b91bfe04a86fe91970b7c46545cf8f2e173c6bf488385ca220a256c1db095a22a23eecc771912164464941d78fba2e8c0eb8b4c9197256416b8988909f151429e884e91770b9417388ba91870b8416d82e71281205e46582e511851f960c387e50c0a142440b84d892a311b423489a6929b01b4211493188de395a494ccab19ee097c6084911849e05a245ec773225d033e27a80ce896306b40d9827c8883091c220430586aa0c1418d40bd889a02f406c42d989620b6417188bc91f302c479d48f18306093c0c048e9815e2482459c02d014e3772298c5310a5e461a33ec67d209d193625185e70bad192e39d84611d7d16b6230873b0c96193439585ac912715a484b40c9833a0322327c4531e8514d617d81a90305087e0e482e9043d10d62fd873b0e56118431c8453075610d429885350c9e35343c4486f8c0a14042f3862c8bb30a5c2ec862c8e7711843c7864b0f1e17ec2308e29128d15de2bb873a90d712dc75283a490d3024487b8ec690cb159c32185591b9e073c413802a90c3180c31744b38902037c71084b2817702ec06c44b38902368a018c0310066178c259485184d22d840ef45bb814e063c2dd885090b33e1c130869d10af1a1c0024853831e0a2412e8fbe9097061c0c4806d00520cb2007c00f1e7d14660078518908f003c60a45a9801e16a221bc00f086d21160078fdc86d7003c1b5483d801e4472419c00f1d610576007815c905b003c84a482b801e38320b2c00f02c920960078e64903f003c75c4819801e403a1fec00f07f9205600790089027003c6b4480d801e3ff2404c00f1e711ff60078d6c8ff3003c74547f5801e39ea3f9c00f15851fb60078e5a8fd7003c73642c7801e0b1a3f3c00f1c1d1f960078dcc8fc7003c6df402b801e00aa037c00f00dd08b601681d904591f760ec81d5169113c65b881d71961033e27880cf0ee91f6631f915c8fab061c77881a70c651f4e24e85e3048a2cb23e7c00f06ae01ba3aac4690ea919961708664897b12f43dd47cd808a22ca0bbc19102ed1f2e1268edc8f870b2c78547bd88ea3bd2350c2cb0d411ee60498dba800b03a400247b181622482190c33506411ea60498ee88f33024c768475b812640e23abc0931fad09fe049827e84f7024c13d4737808231b229dc63b0a751bf616d90fa8bff17fc72a46af812636e229bc5e30a6d1ab6173907c8d43178c812461d8c764452067c5df1fd10046019903e8017003c1ad81b100dd001605780ce8003001433b80870002002c00845f19c923d643ea45cb98d6046c5ee423da31e32646574221906e114c411401d90e608f4110836521020074033810d220108f611e822106ca041c840423d908208f4407846b044201343fd82df0fc205f4794824910ce1e2470e8d8310b6172c1d78f250f0e0af43d581bb1c4e1e622e5c80f009a0124246882f01be0c7c62f4257809a01242f8423d8b96219c2f38841101e128c110801b00ca095c431850d006a169c11e816684af11ac32080190036011c02483991ab231945ea848d012a049c1d786070f5634dc2eb82e904ad17c61d785b68b97203c42085cb0f161d04362846b0bde1844110804d009201943df85df0be20ebc6fe84050c1a1f84158885b05ca0a7427882450c3a0a342648d03092634122f8c611009a011c033848d105e10a42098bd68b6f181c2024555809a01241d7908e844321cc245804d008e088472e880e897b003c2c38db30c0a141413990191ba6024c25e427d8126) (ReplayFast.packedGroup 6 0x1426284850a93a7274c5f9825b180d2d3e1a48404969b06b40b34b4b834a378a5a4c8d5118e032c4644b439cce275a470c4ed09ea238201cc56b00712d060a5855f03bd1eb62fe87ac89a737fc29584d28827103420942dd9b36392215cc2dd15aa0ae2381c3370e052ce63f582fa9667179c2898ea4965f180423b4b27853a091484d4b239ac630941e58d4493e327c471989bc897712ec4ec47798ef226da58fc06f0fd6141a587c5e70c5514062808b0f1c39077635381dc83c715ac0f1837c963b172431742f3863e0bca58bc587046e411a587ceb50ad12c3630285e71fcd2c2630082490ed907360e68253028d2c1e049827b160717243164a858b7e171c31647779bce1b143bb4a6f94de338a52ac999082a268a397c0730e5d27360c8819b19791dc60cd80a30ee126761a781a6902f205c4eb42a1854210544e640c7818e2a12136ca5504da07aa150c2a113b125ee017802d16a5104e4ce8413133125de4bd841312ed1446583851118aa046c5e24511823a04845c54395960626bc08e8b8e85030e540df828082df06b40b7450f8a22143c037407780ea01dc5a846758cea3242583cb971902049c61646758cea33ca581c121135d19d65bd8c251a562c0c68a451f83b219d428f4b038f623d8c28f49e7808a00fc5e749af9792320c08d8c56933734dc2498d3a8c4b0d540d3461f8c4a187c2eb4989922a103448b45e98bd2266a49ece7113ce11fc4d748cb919624f44c44b01923a229416589868bd317a41e283c718252bfe1e58c2095fb079454e4afb85ba1e1a4d5c3510701240646c89008cc3198472b49019e22259a46cc2e512cd234e24e85e10ea90b6645d82d9120123464688415081a2362468c8d3082623420e8c1c905d2354a0a2c9ab03a205140c1415782ae060a57cc2df05ca24fa579c0cb12c908fe11f8a2c82ab21d444381551159186e16f82e71191176e2ed861a888318f42204af1874601ba224c48d08912bbe0ce8ddc95b7261c56d8a0e95db0664186809112d92ba623782df15d114c623084530a612ba67f28d851ec914c61d5853095cb31a45ed8c8c95c7318463784c918812b7e1ad83570b4d2a4e1a98a9295bb17bc2ef8e9d053a3c1a56dc17d12ad2b6676b89c095af177c2ee891495ab39648414235846a01ba156c2ad00dd1c261d587092245205e22989fa841739dc1054215842a027a32bc285181d0b8e305865683ff0b5c171881683f7363c0fd81ff17552b46095812d17212ae655c8acf959e04740908b90959f2e740938c3295732f2c62c811b190928f651e8ab8959b0bf419a8322959703ec3254ac58b1e3e9a561c3af1af92b0608e8c8e957734ec635812717b9000605480008027023c0094aa19de22a82325c4530c9526ee07789ba92a311bc4a84a0785ae464a25ec04b09790c3e19a830e8d2b11e434a489381d2281a09bc18d026d0d8e1b1917290571454449432f81420cba29dc5810a750bce2bc82f2819302ac06445578aae20aa55ccbaf170a04745c94ab7931e13944c54a6f94de34da559d14d127711bc49d44b180de20942584aa7954e2352558c5e70a2a18b2556c1ad028d0c163038aab0c5a14541828aac844308844204aaf8b724522552cc25154a3452556c34908112aae30385bf1ade1022553c8df08a62372552c25f197124be054892e8d37356434d8cf2843714f42a2821a95431eec0c4824f03052a760d4816e9537305c606825b17ed224e0b08892952300bc64a4a798ab61574454416f922205ba0eec14903b92996013831a94b733bc5488b6486f3039453c837905ee3ccc212437994f23a241bc904114b6409c086905714c90de652d8a790b1e3a3459a853d0a96045c829837887130e246a38e5c94b7296c2124599814e1662546ca8d1995296e53c8e8d0b1e152c29e905314b52a56829842315270d5c1bd4a9199ba327c2568ce4949b22a427288ac9427284c5264a7994f22a3e2c78b34951b0a246304a85888643420a9c2e102a529e653c810d021e414c1bd4a8185ea18b23e8ce5f0fa129e62c78b35084a180c71f8a791502132c1a982f5022e439c32a4a81884a29e4301894d1c7e10940fa81170c5a16fc6be848694f329e42434a7b81d203bc6274a7988b235f41bd911f076a0d4c7704a77822e439a509ca1317fe096c5f74a758ad607c2539cc6f188e16446324a6f8b2234fa536c28b051233f2535cc5918820a0c6274a678556060a532c7dd14c628fc2c88c6f02362f82531cbd51912046c63246fd875a1bf22e5c5cb191d29865b48b7d0b222dd24b4cc05184e164460f48539aae33c42c88d648a17142c0374367815e214a011c37b00460d9c734408386ce020a13ecdb312d209f20a1c4e1211a050c6de4a5f8a7e153c1bc491184f6244413b4a5d904a09ea509ca4d04c2097464d43698082284a04bc369012d296e59a837c94b301b42144a31836228c252bc1a312d107ce29f855103e5295629f855103e1150e2a18ef6869b14f48be4331869a0cc2529c56b06fd103e207823a949f312c5da811b18f1293664e8cd704be3002424c02100fe21223e8c58d1d31103e1f58fb084e3103c138864c83d31f441cc87c883c707a40f14a4b834a25a2509c0451425256624281088cff14f48bb4097804643ca042c03f00e600b433680970cee089c042440f92b2))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c7c88e7d053a12c448a415182a203921ffc0570e3e328c0d68cf482a321ac63b83d319da012447c8ceb00de062c49586870d3a0a5c74f8c05016200bc1ff855707f233a40228ddd11e233c41e38f911cfa06b40d38ca3197a097c0a884ab14ca038a478caf711c6045c4788bb287ff33b467983ff15b2123c1b68cf087ff181c3178d6f07fd21ae024806f031631dc49586890da63a7c602842b0c2221ac153492b9d3e30143d88ce091f324ac74f8c0505ea336c67080bf18ee1ec407288f907de33b4345872107f233a419c83d301de10642498cf10d0e19e408b906d16d123e605f8c7701c6007c679812311f124ae05f8c771247038c00f8ce3024223e604d8bb2850307ac1a68543050123c60508b6891db067c49548e59f3241da471c351098921ae12e8ce08aaf0cfc19c8ce719d20c0c7c9437d8926357a1b1c3631dd60bdc71743639c5e02442b588e303863e242ab88e5214e040c015831706fa21ac2df8dc106c521ae18b856b10d60df2472ce2f05ee35da471c25501fe3a6a470c9dd0aee2742467c8cf05c2252245bcdb30276378c88c48ab87920002447c58b1bb522261ad820500dd21e65d58289172121965a488f68c2b1ad44df43df88661c3a147c28f0c2a0f7a34fc0df0d3d217e1a8916e8dfb11d437e459d8b3a038a42ec0fb08f20d7c6cb470982ea31ca0d1c1a30e1121267f989c09053146454047e5930a227c16589188fb31674073439187221b546e447c186f23c9a3dfc60708611eb607d83ab08f610ca007cecf001d1e660dd8247059614e23bfc5ef1eca3ddc3f7476b88422ce23a1c70f07c51c263dd88f08ccf15cc333408d8e12023447584f511d91c4e3c58f588e13239447088e2843b1aa410e46ff9bea1eb235ac95513fa032c4c2469f8bea3fba338c0df15c517f676f8e1685e717f4179408185ce1bfa007c00f01010276007809c83c7003c0f1461f801e187a2f5c00f1d05078600781e08177003c05d45d7801e21921fdc00f07f5131600784c48ba7003c3ec4431801e10c22e2c00f1a9116f600791468b77003c3a1459f801e1e62062c00f018909ae007826a8b3b003c7e24559801e375a2a8c00f0ab1153e00785d68a8f01ec6fa8de486470bf4191453f968628a2290c5b503e5082e007820a8a3f43e4514451b928e243414e89b6895b28b487689dc8953170458e44a788ce37aa15cc57f05710e5607a8394894b114c38444a3852e2892213c2490ce10cbe2348efc807f00fc19743c583d6296a19ec1a50fc90cb6300842685b300b42dd42d590923a62101c02f067907ce2fe871283db16fc16a419980da270a03dc47f12fd015e0cb88f8801f015c0078067085607cc007c00f00ae3b640f6819900f507b65418b35001d066602b81ed001f146c2548203078a003c5388199061a153c251853f094a129c447896d021a0cb428f84ad05b1147e0cc8b37150e2afc59480f11f35146e0078199061a1daa254c203078a003c02b8199061a174c25184a915da297c4b685eb116e1abc53e891489d3029c28f44ad89ce272216cc05713b1080e59f800f801e015c033842b001e07ce455805716fa01340258049094a2cec554885f10522caa03dc5470a7e167a007c07b001e045408b82f9040607cc2ce84ac801f01ec02b85470ba614fc08a800f05f2080c13d8a7d0efe0bdc16c859f11122d1216cc20314fa174c13d80570946129428d823705b22c6203dc11500f6045c02b8ed910b907b61ad8efb0a4101ee2a3853f00f6003c29f80570a8e15442e984a3094a146c2d28b531dfe09ec0d681ed14fa045c57a887880f7168402b8199061a2a245988057094612944918057094612944e240578a9e0664186853f00ae0e0402b87c1008e012403d40578f8204542e984a300ae09ec6c08a7d0f7d015e08b8a5100ae13a417c853f0f8201942a884a3095207c40b484ac80af1f04023804903320c3402b896d00f704347238221157a2a8c08d8a6880af1f042e285bd0c561ad42c7862f009a2c94024805700ca06642a385510ba6128c29f84a9021e045408b8e1715a616740f8816905ea195403d8a3d16162bac5638a7f152e06541e4869e947b019425484a302d215442a38e750092015c023861b147a2b2455a8a41032a147a569c53f0b7a1f042e2862b0d6a18bc2a38f7c8f832b4c5888a8306ae17142de862d0f820e92588cf5b15a72a0c569835709952b4e54184c11cf12a0e5418a51822e21721e2c3c5033112b60cc84a316222d1452884ad15a52a0e0cc830d14bd0f161e283cb15052e261fc80e4964b2c940cc4b85835a060a5bfcadf08512d4e2a3853f16a616825bec06700ca14825a9c8b70b4929567e18fa91f651c0e1c3870293b729ac142887e8fd715342a287eb0a1e167c1a89178897712ec4be4413882629524e6c9cd13b50206040855887e30fc45a985d094db331c5368c5896df34a469384931a452c9619a833f1649266e4cd8d38969f43945a74b6794b20ac25b2cf8d090d2d860f58cff03e10cb66e8832c90f721ec6aa4a2594f628925aec02f006630725a9ccfd10ff0a2c660487b8b2235821f8c0eb07e107ee0fd8ce3197a08045d946a98a8a1aa2201c40310f61754404487b8b7216fc201415982b241d21f8c2850ba102761f8809c90f321e443d887f019621da285c42100dd) (q (ReplayFast.packedGroup 6 0x298c17a82f7139a19240a88a7b0222011c02c80a5009620143cf839b03fa02145b14111812a0e643d0403d8ae20074228804700b20134024810f159e0b1455c8a6305ea07a42fd8e010f1238546c1803d09ba0f6c1448822807b20143f48f0d203e200a00cc01d008e0124421810f14c60e6440840178036012c0238ded007a063400b8e89100e07943cf87c900b205d40948cd2802f044401e8ded0096006400b8047100e01640f2811b0f92037c4008e6112b21c243cf41e58f9237b4403804b0092316462082ed02ea1e7a0c6c01b007a0134023805909ba0f6c1c3809505ea0bb43f8882282230bac088803d03ca06343d08e070f3d06360f282eb007a37b4023818d1072201c04a839917850636175818d007a012c77c41e585d604440c6803d1bda012c42a8ef90f4d063617587d7007a04443cd80470f9202540f48bc2807b00f402382e110d61f2201ec2d3007a1eac088c3d5109e16f201ec03d0222063416b879a831b00f416d81118f3a0b843e24065844e054201ec2d31bda013403280671c22182c301852310c6216c407882f10ce13b46a8401b843a128400d88590f920b843cf401b894208742c7804d008e012402c8c591a6e34cc19b801b0222306a00dc01b04b2087469b804d1a660cdc0238059014a012462c84a10b1e001434386ed0741006e10e8d37009a34cc19b804700b202940258cc700923164250858f007a006c0328647183600bc07483a10e061c040c7818d0e4a054465a907702ce07945b94647843a34dc0268d33066e011c02c804918b212842c78111814a0e843808725023641dc642811116e50f6e0238059009a01241ed44a1843a0134023804900b20e1c09383db9b3231821c3cd37070e34ca10ec04d008e087422d838907b642a4408880508c2119c34743db809a011c22d83891016116c026804900ce1ffc21587730802319c6a583db10010876250821d0b0a0bdc2b185a489bb011c02c804d0096332c1c38ccc843b20440238059009602543d782f70b0e0872250c647008e01640258049101e21e425084dd070e319466682890fc11376026804b00922a343f044a185a638a43c5874110ce17bc026804b109a176c25084e309ba216a43cc04700b2158471c80950f5521ae04a8058904734241c38d068c8f1914323882290b3012c023917e8ec3122c7e6848c8c8f21cc026874b10b617dc420880f0c8e1d8441b482585be371a2aac55508551d8622c801c8e3f159c88f468f9002155440146358b0a37b40238065046e0bb474c461f8c3e18d21aec57306b9182622f8bec8b570ebc32086070c9916762b389ec828718240a1403b807625da2cac093104a153a156c56b038215420abc021104a0ab40ab45698bca42da2abc5850b750e46241857d012a0e4225cce9f02310f2612485fb1a3907467bf8e7703a10c8e2c682ed0b5509be0cd819f0b29094630d8fd0832716741fa80e482d312141bc40e1849a299a044c25104f501665e08059021a03845de804900ef0bd455c405980b2042c5ce807716a203845de804b175605a412c826f01122e9a0b4d00b00b32d440708bbd00962eac0248b91003601945c080e907922e9c02c816902ce36040e983230d1d05a60248b9100962eac5c083c9174e03845de801b00ca096400286870cf2064c0b481d301160c8e053855683272e040248b9104b20014343804b17560f245d380e1177a03a40268bd100a212e45f08193067622cc2ab405996a2016412c83228aaf0be40a8405980922e440258bab07922e9c02c8d80864701345e88bcd00922e4400286810de60c8c52a8bd8864701345e88049172203a40578fbb009a2f4419a80e1177a012c5d585571c7e2f841e984c906450f260ed885880b32f340248b9101d202bc0708bbd009a2f4400d806500ce12ac02c8ba702ce1a4c1e48bd9085618a42b4469393960342347c04d17a2012c5d5805109722f840c9833b0a9103860258049172221e43b0871f01c21a3c5c040e18e3e1d84025804910f22e44075810b173a02d407086930da6372c435471f91e21c7c5c048f184b2402a435c11d02a20bdc5e5476180922e440268bd100ce0f4c1ec842317b11c7e12e8bc08d1f1a3c449455787922f64258c629214101660ed826100b105be13d85c903463af413e415182a2311c2588c77147e047408f8ce319e639dc0b78115073f027c1769081091505be0a884b1147e311c63b811d19c60bd466d80b5180a05bc5b4902719c2085c12e8cbd139a0e7a0b7cc0502a212c46238c77023a338c17a8cdb016a338412e855702de3efa2abc151096228fc6238c77023a338c17a8cdb051232f410b809e82df30140a884b1147e311c63b811d19c60bd466d8ce111d21a1c33c8047031627343b0819f00aa01bc10b8cf503a640bc281816e896304345b48ce102a2311c0858c051d1e2ecc0938073014236dc66d8f8f11d10ffe0109050871b097483188e882a302fc74f8c0502a203bc1c6415182a20e3666d8c7705ea248a0a8ce9f180a31dc05888f919d60a5c0a8833306ae0d641a88ced167a39f47c883d301c9054663b892b0d021bcc47c8ceb00922bdc037815119ce0ffc4a683d307e60fbc6748cf306420e342628bb287ff0544673804900de31dc49586890da60a5c74f8c05016233b459e833f07fe038c0728027003e) (ReplayFast.packedGroup 6 0x2dc405080a9014e2f046918ce11cee08540ef82f7089a2d94245404f805a01440278d2080a316cc83d8bc1004e029409b404f809e347c1b78cfb017e045c0898c7f1832349c69480f31f35013e1b78cfb017e00b408b811318fe30640588d271a520f1c0278ce11ef61a2c39083711a462dbc0529091178234b41aa8a30809f3064027805b0ee22f0403e809a805b349c0168b710226045c6948c19078e02fc63f8c1901620dbc67d80f300a2348402283390cde066c0cb81e119c232c468f8afd09561a4a028c0bf18fe02c41b78cfb01e616cc10680510cde062c0cf87e31a5900b61b78cfb1a4e03cc05f8c7f005a34841fc907b2086009c60c8f931a46098c20dceb5114d00b605f8c7f00ea00b41b78cfb1a4e106c3e69068883702fc63f807506de33ec0cd819f1d3e07846708d2d067612dc691438b8316067c01e83591a590dbe17a836f1a310dce1fd80930b8216e406181a501c62e2430f802520b90dbe1898bc1017e048463f436185f2338219dcd1f114e19f2189c09b003e038a0f0ccfb032e0784658420d8686083409bcf931a4503b607683d91a3e34b419d802d008204dc670836f06261c7437486f10de62b3426384c909e633141b0806086df01046968d1f07b203b409b8ce108160cec1b786f30e32106c17c915e86df04dc670833b005a2b3426384c909ce13ac662891b06c340c40508bc0826f0cec01680a7033a19a432f891b0dd61bcc18984e71599044667d869d16e200b45898151014e066c4768ddd1a5a0cd419c8d1f1a4e044431281ad198a32c420e81371eea12ac12c8b470eb6452c829860701750a961448a031989078667d8b130322066c0cf8cc519c234b47cb81e0832b13145e0414981d201040a4804b02a204340ca8b71083a0a9218acc19029233ec5a38fa110ad0c1e085811f18fd0aee0878c7e850f3a3c5e0420d86720cfc69083031a3d02e605c828705f233ea05cc1a9016e02e4830820f041a2ae2143c00b1a4e03cc14b833f015a007c013813b061a06a460c8437114e05ac2558faf0629098e4978f9484bf06a401e42319c96108a0a0c30309a20dbc7f184d502820c1c2a841b183620442105c357084504f61a9800b20be258c0d6813d04ae29d20efc09f06e6082a0e8c9af02a7054c091811f170d054e5ca81291855033e30380930556143c317405d8ae20e2a004c15301be11fc18f8520800f01040cb825f000e001402e8687001224d2043c3d301be38945238be504b62f8a018c9b913ba00c4067842d156635c40438728819f114c50740878ac618ec50789b906be021c1b188b9092a074447d4087810e265c781853311f5021e49c8087132d00c6067803106c6265a07ec63b0e91033e45c855f019e127451588fb0372089c4b782e10a7626e2067c031132e24e451589b913ba0eac24e863b12de03f40678a2c81fb277407e8a2706c622e40ef9123141d077e2c5857306be1ca46e286d50d76138c88c831d03be11e41c741df8732283a07ec96f048a0eac2558927093a18ec58284e50ce61cf435d8363117100c60188938819b18ec1af8666806328ac07e82b30956277449388f51172091c0dd90d70061021e3cc88b8806306ec0a5855b048e1cf435186b900621aec3c1826910e213dc27c80cd010d03f65158f03093a156c47d82311371021e0dd82cb048e052c2af83ab0bc619b433b80fd010e077c35286a30d7a11046cf82631fca184c1438a90810f0aec04340fd83760b2c123814b0abe178c350885101fa021a15dc2cb00ea0d8415d443b88ea369a15dc3ab0376091c35082bb0db61b746e2872b1afe0f2c21d464791a2025420941cf839e040c7114635a3160b7c56a45f7873217dc2358df283830a5c4c9415b8382056a2f8c77b0e75175e2c787688b7b3d0417781e48b6b027c5ea45a9a2a616d416f8e4e82c714540b190968b2b15ac19145558d52130476f4017802e16520abc01702ad148e00b88888a33005c4144363802e0d8a287c0170ed5142e00b87ea8983005c2604509802e142226ec0170a15100e00b84028997005c58f44a1802e143a233c01715e108d600b8234886f005c52e430b802e0c2a200c0170bad07b600b81ec87fb005c3e7400b802e002a1ebc01707ad0fb600b85188777005c1dd43db802e16a21eac017086d0e8600b884486d7005c1b54387802e45aa16ec01710790b1e00b881882bb005c0ae4165802e059212bc017207907d600b81f48443005c40f421d802e0ff20f4c0171029079600b8812831b005c4064111802e1d4a042c017101101be00b87fc80cf005c3fc4059802e1fd2026c0170fe5012e00b87ec8093005c1634047802e1f9a015c017005500f600b806e803b005c265401b802e1f2a00cc1271861005e42080170032191471f801b08ce123400e401b905e005e026804900ce00f4200855510820134024803d0802102c00c8017072e20dc23080470036216c11082dc808f0134024803d1c26100201ec0190c8a011c24580191f96095c083803c808f210422d8019002e0e5c20583ed0936011c39a87ab0f0a28842f840478936362c36f403d8fc21fec0be8866803b01340248d5f1a36353a00dc04d00ce1d2c1d2401990e6011c02c801700ce0e9440780950c6a1eaa00bc01b10c6005c00c803d003a011c02c804b0092043c08a81171572))) (q (q (ReplayFast.packedGroup 6 0x26cc17088c11ece02fc62040a985ae0b844644089811202a417c8283181d02265fe82f71836009c04480bf17d60ad417b82091c460b8409088c9041e2e02054c2f7183502963dd822f2031022617b8c1b17d20be432b405b80b6316203fccfd1a72185c69f407d85860954071406193a624a202fce9f0112038a02dc289198d01462898632809f038c07283b30182174a025c09103d621a470f8351009900fe107809e805f0d6c0d34027805e009c629803f1782028408d805b16e100fe74785b3005e02b45898b71023202a40538d2303be3382017c005009600fc5b7802f1782009c629811b057500fe027802f1782009c62980ad183202bc07480d102361a1c63f867920ee00fa027c0051a4e02b460c88a7078e0db4694402f800a349c5898061009e34840288d23000a349c0138c5307b202b460c809b013e16cc0388b710676017c017818b007900be0178f3520d1017e0fb802718a602b460c80af01d200bc02083551a5a032467082f90426083c0f083f11a3101460028d27004e314c0568b130b6613145b8835106b2229c076404f962616cc747809b1cee2dc404f8c7f00fe013c1a584c4809f012c0028b131a462dbc027888f06ea1542027c005004e314c0568c1901d2229c131404b8096009c62980ad18320014693804f114e0f1c694836d1a460d0c1bb8b7101d21064087871b20f231fa027c0051a4e009c62980ad183202bc0748b1307ee03441a1833f068e0ce43408d231a3e34b4690868d112605046628289098233ea025c0051a4e009c62980ad183202bc074804107a60f64690804b01a21a1c027902d00a1013e0138c53015a306405780e9009603443458721000a349c1ec8d2107a6017c20f804f19f6457c0c8899d1989013e0c5804f1a5a06741b0404f804e314c0568c19015e03a41a7832b04ae013a025c0051a4e009c62983d91a420f4c056841a807f04345b84005807e009c62980ad183202bc074800500963a5c086804f978223945b8404b98fe00140138c530236027c5e04005807e0014691802718a602b460c80af01d201040258c7f023604745e08d1905ee0bd410b815119f633144e680ab051219bc0688a01066601f4343404b821a2dc40138c53015a306405780e9007e2394143403f800a348c0568c19009e34a41e58d1f06a6108c215804b007e02a405580a516e233845e08067204d012e1a98027007a0074182403f815a30640278d290796347c1a9842307a610ac0028d23004e314c05780e9005e41ac6908337007e224c2e886910096078201fc0051a4641ac6908337015a30640278d290796347c1a982310856009c62980b7021a2dc401f8cb102920c5201fc33706a6009c62980ad183203a4017804104be054401f8d1905c20a140648cfb0c5234b201fc2f5004e314c0568c1901d233ec0f082a5007e2f0205bc0051a46348419b80ad004e314c63f81190236095c00e80b9178233ec18a82a51961013e0028d23004e314c0568c1901d200bc020810f022e31fc5b8811f023604740548d2b1782346483582f705ea34840a88cfb066e066c18a8ddd009e32c434883d3054a224a025c02718a602b460c80e9005e0104025862902a234b4055834515dd01f612c802718a602b460c80e9005e010467d8b4704be0544055819b1bba41cc1a28d1f027a34b2002c357000a31fc0138c53162602da002c10d16e2082c1ab803d0316009c62980ad183203a40178e8f178244f4050812720ee0fac68c86771a420bd43428fa5000a01f469640c3883a3f22056c027015a34ac1838c52816f046c0ca40ad821631fc0138c53023604745e08d19022a39dc1cf406186660d0c2628d2280b7043463f40519d6a347a016c4dd0c0e2abc20480bb0762055c03740279d3e009c6938c1901e201446918343005a34ac248805b07a6106438d872500c231fc0868e8f16e241dc5e040619a4e306407883d31a460d0c695849108321c6c39280f500c2045c8368b7080a302b405f8c7f00b60f4c0138d27005a34ac08a811718322dc407880b101c603041b68d1f114e3e54061833f1f221a1c67d805104f602dc8af829d096e1ecc4598150816f009c69380ad022a3064078811712f62dc405f8c7f00b60f4c67d838b00ae32c405b882d06660d641a88d2d114e034a05bccfb1a4e06840d481ad198a0544696915f0086029c1a38d9c815b02fc013802d1d3e018660c8c7f1a4e34ac694848f078e3dec34586e5085d009e589805b07e60fd41f48d21008a02fc63f806106ae20b40c580e3004e009400f80ad018202dc00b81371832347c5ae833506de33ec07780b905ee0544088903b01a232c41e581a1085634a4662864d022e05b45b881d305b104460a88335008a1a1c6ee81110146362205ccd1901720bea061c2f5018502e669081af00161154524825f202e33ec6968cc5168e0a0c47e4061805a34ac02d83f31a42348c1c28337017e01141f483f507a62c4c0718e9f004e030460c802f01720bdc0a880ab026e347c19086f705ea33ec02880ef00c104de1a990e50c9a10aa05cc0b91a55030e0928d18817334640928c7e80b7016c073407d835a2d1a02dce2518fe00b4695801f0136048c5e0402d8a4a00b2028ccfb0322066c0cf819703c233146708d2d196202e468f404f8406414c68f402d817e030c589802d009e) (ReplayFast.packedGroup 6 0x67e47b8a2d116a288c4db8b1512d5065e08587b9035609ea0cac1b31709063e86d851c830b0fb42d34153833a063c66a412d87561184229873f0eea1c1c2ee87730196264c3f7804d07a2067c123824b1f7d04960a9812b025a04945c1417d973204a4617416f8b6608620abc1bf03e21504140414d8302378c10f4149995a329c1308cf8828731a466882891a210506083836a827b066c0c88cba826f30946368d1506ce334a090c4bb047d044637082cc81db03b46a140ff80822912076c3c7088d03560f2859e81a702ac0538b748183183c2cf40bd8b5a1e246c1873b0e5616a205cc34b0a2e169a05bc603161d02be2378da281530fb42c2800107b901161788056808701140218cca814b1704581405b8122016a050c63d161102262c4814280fb0b7c3d6406786aa3e7a030c1a1116d017e2e385bc80af000417d40558c760cb2026c63b0a61011e0238400807f287401889fe800300fc000895712aa019c02b403f85f200fc0268093015e017c02a82f71cbe0004112895712ca25ac030807d128e042c13d85c91296133c13c8e6680fb00fc17b8ab91cee427c519405780c20be4026805f0eae015401f82f700ae2aec5198e8f1cee427a030c2f9009a017c01f82f7022a043c13d8ab90b9228ca02bcd3b157631ac6f78ac0809b013401f802700020be417b80611dd63d9c4ea909d02160434087895712aa015c033c4531295018602680270002014e443893f059623fa026c02700020be417b822f00ce013447f806119fa097460d8e9f00f90136026803f05ee3bac7b389d500a603fc0818ed5058200ac2e485d50a9636848c0807f864a1012033c00105ee00fc72f822f1b5a009c17c825900aa017c03f8061927e0b6c463405780ae2de465b81db10ed00fe01f805506c60bdc01f8eeb004e000417c895712de11bc02a909d11fe018417388c71d920b1472680b701ea25544b588bd1295018667e825b196900fe01f800105f20bdc112806104b2022411b822f12ce019c19980a119fa316402080eb0fb6255c4b788870ae224c42ae878d0e9e165c137839d0cd5028649f82df12dd022612c80270346094403fccfd18b2331c075819105461b3c34188e9183601f6085807e80c300fc013800105ee25bc0308115021601f4117807f813e2ae203ecaf91572321473b80bd0fca03ec49f40618002009c4b782f905ee2be467e8c1b04ba23fa02ac09305f20bdc7758f2d1d9a37641268535030609042858f0e807f0be402f8055017e009c029800105f20bdc47a8af91bc2321467e8c1b007e02c412e8fbf203206446634055817e009c029800105f20bdc1178e9f00aa11444e7405583a601547e8861b00ab33f469d8c85022a045c60d8b730f6209748b686870cf2015202dc56b008e26ac763405798460974689405385ee002a01fcc1b19fa32d402b8c848003000474f810b05f20bdc029803f1571014e4ed8a6c8003022417c82f700a600043d48eeb0016009c67e8a7b18b229b410489b3041e02947118bcb196a04345b990cb0142001a005c0bf00f9000600080a900ce08cc029808905f20bdc0138cfd01de09740058061126e017c62c805b11d209f434485030da634fc0cf82a680c333f458d85130bce01440c98353108e016c45b84c28017014c17c82f719fa009c0548233045e00040448a9d1222018465a80b9160226ec2378e9d0d9e1e3c34186970f6223a409740018152019c119805301120be417b800b00fe0d4c42383fd004e33f469b8d2f1a6603bc14f825d008a00041e58d3b021e045c642820316e5000606a80010181002e054823300a6022417c82f7001612dc0d887e3004e33f451c8d391a6e34bc699829f04ba1dcc45580d501832dcc34381170dde0c3c69d4061953a244403089368153014c17c82f719fa009c029808905f20bdc05480c1015b097448440a98112097407780a900a60bdc05680d301da1eec4d98cb5004a04d40cb80e318b223a434386890d3a1b4c0a682a703a605f447a40ed84ba03bc663805b032202fc0718c85003e1ec404c868917961b4c153817d012a243a069ce5f1b5a331c0ba892c815b014c17c82f7018102a6029808905f20bdc0548027015a03060d1805f00b502b612e88be8153014c17c82f719f9014e17c82f700a602a4056802701a602fc071801f018202641618cc118fa2ef415a82011191034e17b82f900a602a405680d2815f180c057886081a721fc62740ad936636b47758e5f03fe3f42054c02700a60be4056805f015102b6117805301120be405682611952029484e8cc1004a0a2c0718c4e817308bc17c8dab11ea3b2405bc4a90b821724057c00b0c5902b617c80af0153313c1458cc1041e049c5de405381120be417b8285015208bc013825d015e014c3d48eeb058a3bb484e810d110630ec0ed8b5a80a70be40548089004e09740578237050a014c7308dab1b52172413d893705ae2414483890306f239fa029c2f901520224013825d015e08bc1198285119602b413d8277122204fc16b80b70b9208cc17c82f714d608440c2886f00a600ec63340b7815208bc013808904ba02b411982f9122209dc13d813f015e0a1417b8a6b030a019c193850302dd02be05f80e500be0b1473080ad85ca0b5c48540a9811202a412e802681530a0c14282f905ee02a43d48eeb1176)) (q (ReplayFast.packedGroup 6 0x34c0cd80c904ba03bc15386cf0da21a0c6ee8003124103260a88beb12d213a45aa40c79302226c16589168157263c49682cb115901e64a6818680c70ba403180791f820236086810f152901e64a6818080c70bac03180e504c20004010808d00f204dc002408d85d6123203cccd91806311466f8cbb027a097422b406388b6050423940618042148c58340439a7a2f7c0938c6c804300841ab801d1df600f2010c06300421092020c48908e61a6a010c00500f20084000815100c6098425882f50c22189c15582af007a211c199835316ba02340d780410086409c3ca80d304a20a1469f8a6f183636d469980e9099205e2020c0e502a2169c0fd804100c229cc740828b118d02363dd8181067a37ec775848d11ea053c580846f1a7901e6031837905ea397c01084b10002169c04f833100c30394778896703f623ac33888d68043018c130800109620bd40108e5f1c221724301842914b22d9c1a987d1143601e2010c063084a0aac00281f700020544031826109620bd4030821904360abc01e818f06a62d7401080410d6223d4172805280c3018c07286210c4e07dc000815104c212c42d382f5034a02ac01e884703320184525835317ea023448080408157069477582c51d1e0532020c2851a6e34fc60d8041019102365378a7302560ad434d80c713d2153a03cc02104fd018e03c82ab0126018c00084b105ea001404680db0156397c77881528157230c05540db87763c4c7788280815700040a885a7163634dc69f8a6f032602ac1a2819d12ce3164020800102a2036c04e822d16e502760869027157102360a880930b4e023404e8b1b1a6e34fc537819301560d140ce89670f461e9462c80db0d6d027604982510c863c4c1268559013a3a5c1c488c505ca233a046c0930c7e397c171860b0caa013c1f2809f0a7a09ac25f808d1a7e31bc0938be082a7027c0fd414f8c3623d2031c06300f301c403682af085501c626e82b080c707dc25880010b4e0bd415582a91e5a054413c803d108e0d4c4f1832102a6086c19280210d6209fc03185d5049e01e404d841d00e206cc1148a608043086c51d816f03e2053c010809a864b04540898a928643292c50d8db30d5e045454942798552000425882f50432211c4f1827914350c5606f860122b60f82188c2a115b10c3e0c180010d523c746ec810b05ea1ea2183ca7707050c16049800115be08c428c421788d6085a17dc5090c650bde05f8f5685b30aac02b41a18c66256c02881a0837f2c04013417d95ca06fc0be4237893a08da0eec1dd0db50ade132838e819b38b41af860908be10e42d882b701990b361d584630edd04be06f8469025d0b0e16188b485930b2c4ca42c3936e23dc1138a0d0aba0d743ae85c31ebe0b844b542c1850616ba15dc46f09310ad63ee811d14e50a96000815085470b6c07d8bcb1d2e321214fc0bf0592038a144c9ef12ce23cc4da8009143d0a1e4b58a2311ee00244db428581ca3162141c60b0b920bac1618107090e1962140ce9703f509f60009046801305d42bd800884f3098402b82790842007213cc1150226452c1bd425784ae27ca13bcc9118da046c5ef42618226045454a423580020fb405285fc841b06145bf41fd865225820e5c1fd17b9071e4c8824912cd069e12a802a82f306743994149991e358c0918bdc828f103406f820c810b24dc48a8909019623fa037c149153501662c383ed046a1682016ca2315e6263a011c421003a00f4011802d00b201bc0d38a8480df0f942ea8a85035a015c0a382f10a9a38d202cc5d50b7e108400e803d0c0e0164542802f155900b6016802307d20f942ea85bf0842007401e860700de015c1828085021a043c08182f10cfe38d2042c08505e238d42a68260805b027c011c421003a00f401185b30baa05e40e540238baa3b241f483e707ca0ebc2e68421003a000413b80230396008451b802c82f3071c0bc8147035a2a1213bc3af07ca181c7738ab308420454087801d000219d2016c02d0231008e210803d07d216fc2ea85cd013a0f941d983af004601bc0168179023237bc17490da8047131401141cb80de072c21085c70b7e023c02b8277007a14647d3802284ef043c04142618a9635aa12fcd6306fa356212bc0df12dd092e4a8893c84831bfc26d423787521784050423380ae0004157874b017200f210fc46512e1085610a8f70842f0e6433042158296157c2f181bb0596091c36d86d91b8a1a9c35e8d7f1cde1e0c3cb82690682066c54841d18c760742109c3551d5d08464d1899912e6032c4a240ed81da350c57f8d40841f079c4f1817f106508262fc83a90411083654f87548413179475142038be6177c12386fc840315ac04881190002012c7da854307020d4401e815f02c22c820ffc0bf0971079619a831083c31bec51541df86b200f203ec07d0f11074612482d7075a464421d83ad181500661ca81d100322e6a0edc58d0d6506fe08f8123171906ce51488971116032c44241b18eae05720d7c60509bd025e0878096809b1dcc229804c819303a4064404d8bba17bc230804d0756264c121873f052e09ec3839106835722a401888a0835325e448982cb112d068e16b869e832f00f41eb8b84830709340c1853508cd060e12681971c2e000417a8edf03060d640d0c1ad0079065e126819708cd) (ReplayFast.packedGroup 6 0xb0400fc2c7003604ac023809d003e23dc46688dd225a235204ec01f15b1011e17581cf0136011a027c4b50425011e74a85c1009e3a542c681c905d6088c04e8a57039e053428e810704aa17047758f2d1c62007c24380d51066103c75980471d5d053612981a6827b152c29e8dd11bb60e9487341338b66055a095c28305d619540fb8f6b00ae3bac74b8b4b05f207ea06dc2f5000a18ba040c483010102f616f80bc81ab0ec40fe40c980021d4204ec2ef03b501ee06489e6800f03ac003405588ea0152031c6070bce18bc55884dc80bf0d94763916f06a2007402b40258ad61d1c529401f85d600aa00dc05f13f6006c4c880fb1416018c4eb88171e86007c1698a0b00be27ec395873b14561cb472c801b132203ec4b382ed0e8a23ca00fc01f003614fa00fc025003e28ac00d89911416017c4fd80fb05be027200dc07b12ce009430582eb003624cc12289b51416017c4fd863b13ae0eac89185e50e4e3c543b3407b92ce28ac505805f13f6009403d80d501ea0b74514804d13ad03565158a0b00be27ec46c809d8c96275a03dca2b1416017c4fd88d9126610d44eb406380be27ec23c89b480bf282c02f846d1369017e03180f500be28ac4da857d12ce0b946d187891b0602744c88739079222c478188f280c7407c02fd143004b00944b34037846e1e2a012c025145600dc77682eb1cbe0a2201bc99101b604ac51440258c8a009409e8990804b27bc2408601006e23cc7a8878b0e22037c4eb83a9004a0f8a01bc9ef090200dc4c8807b0e2500de796805e804b00dc32289ef136a009418f8a1e80bf00dc4f7893313ae091417284810c72037c30083a90bca3cbc02f8a1f11e63b0403181711c8a1b0c3628d4d0f1614bc75b40638c0a18044c684e1142a0c743e98742806f0b944f78481145200dc499869f0d8a1e2c0314037806e28a479686fa806f27bc51488f3090218047a8878b01be00da02fc245090218e406f86011ea21e2c3628711165e19941f18a1512ba287a01bc7111e46275a012c9b514563ca43c5871113ae18144f780df136a11fc30083a9004a0f8c18e8e1d09c2285424e85e1026500964f789b508fe275c1d4896701be18040b8805f143e009450a803714560b94794857d0f1612cc362840b0a3e0a4c14b8b0c806f009450a89ef12ce037c4eb83a9136a11fc0b8805f143e0a0c0a6814f1452140413a803705de38c406a8486829f05c406f8f230e2e1b2c722869f048624cc79682eb1dd618620a6c2d305c20532012c9ef12ce037c4eb83a9136a11fc0b8805f143e009416982e505c228ac0a6c8f31f623934243402593de275c4da896701be0ea423f817100be287c0128e450d921c541978a0a80bf0c7c2bc81f2804b259c12289330126090c4eb85e1093a05c44f789b508fe190c1d480df0c0204cc012831d09ae370c1f1854f0fb21c5c38883090d961e2c822829308fa0a5c51586310a3e0bac62a402592ce09144998093048605345158dbd004a38c402f8486804b024c32182830fb227bc4da847f12ce037c4799015013e430404a8025171e06341dc414d92ce0914499809302e227bc4da89d70752037c3008f290afa1e2c25986c50816147c1498605052e18ba099c47f0752259c06f86010a9a16247608a2b1ea20b9c04a86390f121e3c596869704863864099407b92ce275c4f782b30a7e26d423f807a827b0acc0f08a2913de28ac2408967136a3ca43c589d700f71b1445181710e22037c30083a900f608dc1f18a1f142a0c746fb412b85662d0a081c2d708d20eb43de80fb07bd036e4f78a0b08d2180c4c8896705ae071c31e810300563b2c24382ed01b5040e50589b512ce27bc50f89d7063e10342a3821f062a138c2ec40db92ce2644479853f0c0626d404a80db1eae121417b83af1d2e3b2c5058409143e11b4425849681b7275c4b389ef051209d450a88d31415034e0d88910805b00b44e840cd859625f2062c7a905e102de57d9151057901e603c88b4813b08840838ea106d501e616489368057397c5cf86031c22007c015809d06f2235c4f5894f00f238ea04ec6031c22397c00087d50056007c04f81fb11b500ae00f80050c06397c0158e110faa00040a9402b8c06384446f801f00560de43018f3308b6384472f809d11de031427184e5016e239a062c39905e6134c6f2409d8c063844466402b8c0638445cf88f2803f0b6400f802b2282180c32a8e111cbe015c77882af013e02740008ab903f60d340a88a3710ea059c278401f818a18fc3018f3307f6179c01591410caa15b47088e5f004e007c4648aa711ce23bc46688dd11be156c2728399019a28ba00fcf330c7e180c708805706e6038c00f8099000207ea062c603005645047088b9f11e626444da89fb012a0a8a015c02b0c0619542a6829e8057180c32a854d0c7e3dac7778eeb00ae35e40628103003a00842ea807f00550326189873680c7395c7b28a288083029c50b4005800a008402b400580420234212800508460d6c5428ed3090d001621280030152180c3298423166a0d4c183400384c21094030808d00c6000401080050006045c4a6820b084607d41068353150a112424484730082024459181a8800700140008151084a184404682610042082c211833306b60d4c5ae80031a12345c63e8b6d033a1644274400382a2)))) (q (q (ReplayFast.packedGroup 6 0x2c40884049831e011c1b58ab2805f00040a884f10cea24ec44e4023831e0dac00582e9008e3a7c04f8ab304ed00660c7814100323a7c0c782f300160004174810b022a008c12682b1024a05f40178150804700640858fc11d3e063c1798001169a059c03680230506047a011c00b0032042c7e082f302ce01b45a6816d022a044c00082e9013a08b4111809f206a385c0418317029900660c7814100160bd4023818f000200640878117156619d200cc00b004e00040a882e905ea011c06287bb031e006401180bf156604da011c2f302a23f0408c816d169a059c8138567029200bc77d822915661e040cf401980160bd400082e9008e190c00c8fc1009218cc0528a850006108470b86071eda15340e1864d02da008c83584d9079e06d401e40238016006417a8049014a385c023800104460dac55980228093006400582f50092093483f819501c20b740cb90bf000a0142024c0690032012400582f5046a0004717836b05d2011c0468e9f0176001403784a9024902ee32186070806188c05d408d82320544813802f029101be12580e504ed01a600c804900160bd40008e2f06d63f041748047022a045c0628151169a1424271806f0bce14542b38386809300640348459009101be2788155035501a6023848a805f2a9c1138fc8803302fc00582bf05ea000417480470c860064083810f02160434062848b005e094c0c28633150a08b41ab9035011a08c4555854e805f122c5598e2f00462d3475683cd110e3f240a140238c662a3c34d4019821600640e6800b05d20bd402380c5026a00a474b80bf0002041c087810d03d602640468421046200bc26e806302f601a40118b4e80d303ac07f83c500d201bc116827280df01bc2788cb71a26128c6b284ef10f903ae5538fc90cfe019410d409985f61f5200cc00b05d20bd409a80291d2e02fc30880010276043c08680990032041c005800105d22a9c71780651f9100660a8801901d62dac5dc8cbf0e5e33e200ccb5900323142075c19b01d605dc5fd838d198505de0e5817681330434087800b05ea02fc0008253030a18cc1168a8506ae02343038063169e40d200ccb8d0e5e30fa005c00b05f2015a005c12900160bcc0868b7302a2009c0ec8107021e3f2469d400b80160b140e780990032063e02387608253063c0238128831f0004169818f0392069402b41c99dd60b140e48e8f0f69098644382e5117107c653c88ad149a22542fb88a4825307c44b782e111f5010e0218ad1179604a462c41f185ce0b9446341e993be255424e85e30eaa26fa0e8cef304ca3d2a0a7c47501f60eb42f9824903a2037c16b84330d861c3c1474103828a2b6407e8077003e27c4097912d12960924081414581fa01dc56c812f073244b40a288d51de61be470a8d8310b9051656c8077003e39cc2c6835f225a15cc23180fb0c163c0c44c855d037605143af8e150e0a35ca0a2c55d225a0e642b9835f08c6133427184ed13a213644a5831d056e281a097c99f0196251a07ec01f0c2901de07e89fd003e26544db8a0d1e0601da07ec0fd0dea0b0a07ec9fd144604bc4ec8a0d003e26542b7849f0b2a22d42ae81bb01fa26da097ca0d13fa007c4ca89b700ef23dc07d8399002a2762009c02700ee0bb416980470002098400980f5090a0a4c0db854504460a142718359021604340ef828103fa06b4102812e80ef063402b829f03e1004e00981e90b8e3b4a009c261090a0c1402380a90c7e00040c6816f029e086c1ac84c501ca138c149807708b60bb413c81fd08b23b4c1408013074e051418889f1005a0c1c1e0851a801327c449f800912e901de130848501ca01dc000809f05ea0a7c1ff809a8613319c645809f02362f6214fc2f9053d0c1e6268bb7023631ea130c30704c2171c2274307821e09842e38e90860b063489f80a9084904be5808053060a1a5c097841d11350c1636e874d084e325c46442f7a06a0272131c60700461022092c2e9218903c607882628033049400c411f8d361f7408f8a7285e7000471742ef91be02544d641d783aa07641e681d702522d5a175c92d09ca2492171c96901390b260d688ae85830d6426240458152011215ecf6912ad0ad645c822711f500de01b865a8257138c273812b02ae257a067c3290439006e067801b1e55007e2c7801e809f163c027413d8b1e04f2012c58f0049006e182801a85630c3c00d42a3a112006a11ac23500350326064801a846708cc00d405980b2006a14fc5550035060e0c1801a8527155c00d4185830a006a145c3bf0035033e067801a815302a400d40b98172006a144cb1700350a16354801a8507163c1d242818996006a13ec27d003509e6250801a84eb17ac00d4273a066006a135c4670035098671b801a84ab2b7c00d425387da006a127ce05003508de25e801a845b443400d4035806a006a114c5070035088e76f801a84370f7400d421384e6006a106c3db0035082e386801a83fb0f5400d41fb8742006a0fad0ef003507ce27f801a83e316ec00d41e9899e006a0f0c81b0035076e0f4801a838f154c00d41b39516006a0d8c637003506a62c78dc0834f143400d41998a0a006a0c9c587003506362c2801a8303160c00d41798aca006a0b7c5630035055e2b0801a82a70e8c00d414f8b4a006a095c5a1003502762d3801a808f) (q (ReplayFast.packedGroup 6 0xc7e58009001e28344e082ab0eae283c00d857112ae09242fd8259107620fc4f280051ce2039c06f8e451eba269c20883a9161a2a640c882a707c628247c186cd060205cc32e40038012003c00e8adb141a0aac0318003061618cc5218051032d0076004801500362b6200ac009141e04a44ab85fb003d003e0048a0f12ae17ec0078571002a229400e8129003f002c70188df0f1a089c0dc8de705de421200ec009141e261c580808c802b0bcc7818009130e283c4ab85fb001e0b9470187891b06247412288df1e9627d400488df123a261c1238a0f135a120c15c85d71601004e0048ab301f63472007c1570002255c56c827d0192071c504824f135a0dc41a688a5001e0a2446f400f80122c545074009801e0f4c004400f801e00b40bc8013002a26fc054804705160c8c00e897d072e219457381d1133d005600a800f005a05e4009802f12d60bcc4fe899505160c8c124839710ca07444db40158c22005401682f3001e004c30a4015803e00b4179800f12a624fc151828b01f604bc02783970029007e016861105e6003c0bc801f0026032c35a828b0646114c1d5846312ea0e5c4328a1917d900b600f800f002602a40238e730c2a00241e982a31cc20b4c432802d007626544be8975111a1dcc22985dd22460d7c04a85810372271c25287291bce1254103817503c900ee01d8695133d00b64a38695127d00260078013008e02a44f88f81003e0a8430a8463000206342438e891d96219401682870012053c097812b078100ee04381bb0599007e007801e805f003c054401f81522b6200ec00f03f5006645f82271101003e013800f005e03943e08019003e2b64000803b009209dc7448ecb0086054455082f500390126234846d0421007604b810b086e04dc082801c80773a2404f402fa286003c00c80930c7e00bc7938e8d0b8a3b2c0308263022a04f2015c0df1295006600780190092015c0158e61090d00ae0158379007500ae015802e8077397c154818700562b6400f8103119200ec4c78ccf02ea24fa024c019090e19441768001001e024c31f804907de0fac1f28089005e0aac3e38421013e018403182c9022a042c089826d0186172a024cf27005f00bc56c4019801e006424281690f822b6402982ed0092355432385b4809303941888ac50612041408582f5004601240694053801e12143e080e502d20064000831100a62b1414181a900aa0d64288823b021a042c50d8ccf054a2f643978b7680ab18fc04f809b0b1a0b0411d82d480a734d4034806e8093217c141400f80a6175c029800f0092007c4fa898700e22792024c01f001e014c024890912fa007c4c089850bca103400f898106f224fc06f824500aa039454f404981220de431f806713be24644df85e501fa01240f4895513ee051c2f383fa80cf019c78180fb00e2245c46d824705b61e1c36e872b0c9e26f2038cf0300e201dc0a788c7040623fa038c091090e0126746800106990076234846308da2682007c0530122014c2b5801d0092074c31f802f005600041a681eb0a863a34007802500e2078c5b08a610b32022c33d86e305a20b3c17a8115021e18cc17187dd07de097407d8a4f00f30e644d44071855a2b14038816a805f007c0178077028a25f4896898480e32ccc141401d80a6012456c800100f207ac1a68e8d0a8620ec308863f013e0ab4012801d00c60454087803903162b140d681e30c661f7453082e321ca0c0c1f78599209a0da45398677023603a43368bd5071a0d145dd401d855e01c400e879280f30244029c01f1602026400f80b1003e10b42318079005636ac1698053014a02ec446897d12ea23243558f5e81772b9c05d8765059a1b6c46a8899133e379c2ba8095044e3de205dc1bb037a21d203cc099003e01e4216801f005e44b40a2801f12f902c68a187e48133007c58080c706f2039402980df1cfe01e40158dab05ea0bec04c81a1015602c42068989019a2262058cc4d187a30e40ba825b117d029658087e508a63f244be82cb1229028e4ee897d122a22644e4894311c1023615e88a4810f221c06588b481070eac23084530be1007630385e700c618ac289801c80df03946314069823a049c6438e8f17a5019e033847108ba26b2033c9e508be2692027c2ed118d01262c682ed045e04cc7a4401b85b2006c12980031d4d00be081897480472b140ef400b85d2002a00cd143072e008c017843f076a16fc2e3801306f2012456c862b003227041b2801f0226013c2d185e91e4e2c02027c02f0b7e171c009837900922b64315835503d901260098399005e0edc01184430b8e16fc1bc80e31b52027c55c80db08260c22017c013072e0d947d684591da604341bf837b0e3e0004017810b021a0e6475a8379003e0e5c024804f02a2214c249887a8093009c521802b12b60bd448680531426021c5af8890805f004c1cb8fad1da6042c1bc801f15b2290c0df4023a2f60e5c2e3844b08b204347d5865280330d941bf806706f5001e005800105d20bd40c7801902a2009c01180bf1d2e043408581d7005e2f7c68a8b7b18da309465c80a3000d00be0118107008e2aca011c00b004e00040a88019031e0bcc17a82e9008e0dac011802f204e01240ea8cb918e2048c5d340498046063c005802700320bd41598049192234546128aa501de) (ReplayFast.packedGroup 6 0x11bc2b880110c22103419784071a1a03741378dde8073006402d803313be000c01280790006016c4c189be8067000c0328571006600947d68397057500ce00c800300ca24c43c48d830f1a1d3c2378571002200b401984e3058e45ec06185d5021636440358399099a149c294855d0096223444c8209110100ce00c802d000a00ac0088fd322f5006600c8fcd0032016c01982f3113d00ce00c800b00b62374001806512621e346f3803280330194001846f007201b433084e3003101b601c806d0022181c001806512621e246c1805b0a5a14ac2ad855d00f601cc2eb85e7115101ee44f89a91e060e4446e40739f963f3c218403980da000c03289310f12360c02d8397073226a47e58fad01ea225439c89468033000c0328571057601b400886070006019449887891b06016c0128019113e3f2c08280f5020200e4049815d086207c4121820f016d00e602d889f1f96040407a8105075e190403680110c0e000c03289310f12360c4408247016e083c0f885e704e2445a00cc02500da000c03289310f12360c3c6874f08de016c2b880110aba18d42cb866100e600e400c8fcb020a03d4080820f12820bac12185aa80e7004430387c680db000c03289310f1a379c02d898500da23244ba8f5f0bae2232036c06d0aba3c0c446406d8022016c4c2806d0b56000c0328975042e138c7e591170b3a0c5c09f821c80db000c03289310f1a1d3c4c5855b00da2adc266897480db016c4c28011000601942c58975042e138c0f391191f9605fc067402b805601960948af8805701941e980050bf2000c498878b0d8a004415582970056103417a8d38805700ac4a58f611229019617a806480d701ac4ba406580da019400882ab00060a9402583af044a1164061807314de416c4cd4073802202fc01081a90b6d019600882ab000611bc02d8571113e00e4005806511b9012e001846f0ae2245c44d8635044e012a036c05b00da175c4d4406d80b601b42eb895480db000c1cc89310f1a1d3c36a8de7002211bc02d85710bf63c0c0368081012a07e429582070726085c2eb817102ea0c7427181af13f101b602d85d711b901ae486918b1129016e003805b08f615c44a3899f12ea368c124807c80cb0004032405b86be000c1cc839100b6002c094808311a9016e02d897d00060d7c57c808280b7000c1af847b0ae20b7c07d80bd104a3d3c041878d087a16c40128f831131012e4c0800b11b5010609480a88073246431a898480673d7c4d4402393fa2464574889e8023000c01c804b00ce0264000800705062a3c01181a902a20ccc1a88d5f1ace01ec6a78d45033a0bf4008802705ea00cc5bd85b3021a28d2019c0a703b201042a48677082e1b9c035401185060d446a28033000205440118d67033a06a46a7807b151e357c1998d1501e601b45bd80a700b60044648810b1d5501b60118ac5022e0244089808f1ac6009c06980a480b7029c48f404b88b200e454780c302160a0c1a880ed058e031a01cc00300720e6402d84590186043438f837b136e26c4186804b08b608f4027404b88b2000c72980c50095016e01c80670132012e000869b00060e644db804b2142097a025c117021e04548508b7b192230946af877301e100e601c80c31f5a11640008e8f021a05440138bd50e3e0dec5ba80730e5e076466688a90c4a356c0ce84f5077a07dc161403980ce02646ac402b805626f2012c05b08a202441b1803900da08e40258d7b0a8605840e280a301b20464084802503f9028e2b580910a8629941c0403988a200e42b58091000200f42a18319070100e6048805b000200e202dc451012215ac0ad80a301ae012c02d815f0079028e2b580910b36000401e8fb50a8626aa004c0090145006e004801a81bf002413040db80120ad2066c00904ad032e0048f3c818f002409040c580122542060c00901810176004805c807f002401f4031801200c2061c009203d02ee00484ac816300247a640a98012094204ec009047d02660048ab2812f002447a408d80124202045c0091ca102260048b04810f0024438407780122872038c00910d901be00482f080d3002424440678012122a031c00913b90186004896e80bf00245164059801223ea02ac00913e5014e004899680a30024513404f801226e2024c0091171011e00489fe806f002449c402f82de016200fc009203e09d407a81b7084d00560048f548007002400a8037005e007c728800315b2270400d83ab0062261c4ab891d001617ec3e988df08f61e247154015805e261c00a82f3114900de00f89f4805f007c4fa89c10012255c50785fb0566232c00f8e510756092400185e1093a1db43c5910f1359007e4ab802f13ca00244e08003006e011c00f81bb00860acc12c8b010bc612741d487b7141d011e02188a4806f002456c891d00362704017801f0006283c4f2803712ad010e2eb81fc805f2b6400f82b3005e00ee00484591e060bc402f402f80122b641d7801f141e255c45281bb005e006c2b88fde805f00244528a0f107620fc424801f000624744a18f29135900b6004848c803f0b1c4c3401d852e0014319400f8002069c04e85e70c0e18b4157826a800728140078165114a002450789570bf6003c00e88cb15b6283400d8e030f161c443628987037615c43b180f50f1a03ec07c80f713ea))) (q (q (ReplayFast.packedGroup 6 0x5600585ef00060eac2298415025a264c05683d08023001400680010132002c001898513fa26fc16f80230efe138c1098067013e26a472088dc801b0014000800300320ac4006400f8016265456589d8801b002c57c86150976013432580fb13290006002800d0016000c0008011084a0c4400782b113e212ec3bc857d005a269c253896a801f0004001800d001e002a008c00b0032003e48a8989122e243447f857d134d00061d7917b1f96111400a8105020e03d400783af00020034320800b013604340858011010a1de400b85c90bda183413f827b026236cc17a821910c9005e00281ff00220214000801b002e101401e80d51bb6081417b401b810a07fc03f801680230014000860703b607fc05c8404801f001400082551f96041c0108011085500361638005001a1844001800b08de000400d8af9001e1f7c49f918b1cb208543c8895f0aee07cc4b2400f8016074c12c800f0db21e2c794806a801f00140058af9000611bc00081d304b2190400e87891b063f9400f81c70512093c00788e300de2324035802d0d59007e36286bd0e62002c2fd8af903a618e44c5814b08ee35fc00f8297000a00460088044803f00144c585e30fee002c2fd8245052a184412c828d04ce05c41e181b30011007600286c50d7a091400585fb15f2000c23781d304b202bc2bb856d04fa00741468171036602ac3cb8a10803b0014001800b015e15b413e846f15f215dc79485fb0d7a1cc412286110c720a6c14c801d1362178c0a584770d7635fc1348341078602cc27e900d01a100761658974801b006c1638003001611bc57c800d0f12360c7f28995127e2b743b9897c8037007402180050002006c45681810332086a00ec043116a002c001888715ba1dcc44c401b910e09140028003001611bc06f85770f12360c44382c70186223407a801f016d00360058f651c5226da005c005001600340d385e702ae2ccc00d86070c5a40dc135820c80370014006800b034e013c0018063006a08dc0d9805102ae018402a840d08ca09040ba81b100b1002e02f806100360154014805100c6027405d83a90bba002c094805902ea0074110810706d610fc2128fc10182062401b8ae1164d0076002809d00160164094805f00c6177400d8055075200a4028806101160072014c005001a0004105801b00aa017c0308063013a04a40c189e1006d006e002809d00160164094805f00c617740308fcd0116011c1d5801b00a2007659382b1006d006e0028001001a082c02783970e46000a006c005001a07ec0fe803e801b0014006801b0562027200dc00d0033001400d4011800a064c0b7802f02a60782006c005003201540068037009201dc0308063007e05bc22c8fcd15860324029809701ea014431e86d70d42022436d86d91b8a11dc1e18d7e801b006402a8061006e091406580770092157c24e805f053a17d40068097001604a402c81b9002205c414686c7009e18747e680468023001401b806100be0a7400680970016016412281290bfe01440c085f500923c5c27186bb1b8a1df42ed400d800a018402f85f5006e0a742f182450092157c24e808700e207bc2e785370d7e1ae427184fb09ce1a9c3608d9f00a207d40b88291051a04a40208053002207dc31e81bb0f8602d43398b410f0604e411582ff00ea003200cc077005200740308049006e017c0f786b90d8200640d18052805300c402382c7012d007603b8031008e00dc0248029003a18f4163805280530ea4031401d80c218041e985e3048a127434c90011b8a1ae435d879709c6007200cc1290d3d004601b80530092025c76d4005803200cc02a802900c60044001840d05561d5c0738005019a319a014c0190072011c163801900c600640298029009200dc01586d91fca0b5c030402b803200dc01980550056014c1d485e3093a02840304029803200dc02982470c7a00e402384590056178c01980550ab612ac008916f1f5a3c0c048820100c60c341a4835100b203d418d82db0f0e00a436d86d91f1237142b4854d095e0144271911880730064018802a8067006401c80530066011c07d806300060264327872d1cb200ec0248f0300b21d14030403b803200cc023803900a603ec03180030132193c3968e59003200cc023803900a6281c0304039803200cc023802b0ab61274005812900b20004717804901b606e429d804e8067006400882c7006600ec024403380320b1c029806105ae000c027839900ba3f2c082810101ea00ac2ad87390db6379c3a7916700b2164c01584ab0032138c10780b08057004400c80771666159c01590970a2a00f2015c01900ee159c0088b33005600dc0b1803c805700640158f03002201dc12c9019131a01440198ebb0032001c781804900a6004403b85e7000600e43df80470f32018a01cc003003201540318019000e014c123863d0bca087c02740338056006403b80070022145403185e702b23c0c12c882700a6012416582470376000c29c804708b20d9410e808c8057006403b80070ace004459980530bce016401e882b0a2a058c16d8049012e41d401b81dd0eb10066015803300b600644ef800300ca24c43c7866308de26fc206849a805700cc02d8039113e157400c800300d2277c41a8831000a0194498878b0e221e343a7802b137e000c1cd839d0bf2) (ReplayFast.packedGroup 2 0x3c308800d000202640058831106a24644aa8007130a00441448f0313ee227c4a190e8802300144c2800b12aa17ec03788dd046615fc7a889f90f1a1e2c0ba8776801f001c00580030022003c16982df00ae26540e0897c801f0044006800b00061cec007870b15ae009c00a897d122a2ba405e80251131)) (q (ReplayFast.packedGroup 1 0x144848acb122900260058af9127e2b2c4a54005800a000c0058af90c2202642fd8435048a25f4410881d002623541448f0302de03240044011800a) (ReplayFast.packedGroup 0 0x1a00040078011000e002c0018af90012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25369 : (runProg 6 (evenMask 217) (s25369,get4 s25369 0) p25369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h80 h91 h94 h96 h102 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u80 Z758 80)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25369 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4520 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,(R Z5838 u112 112),Z1146,Z1146⟩,⟨Z2237,(R Z7108 u94 94),Z2237,Z2237⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z214 65),(R (R Z5086 u62 62) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1340 u94 94),Z6142,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u15 Z2420 15),Z7365,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3412⟩,⟨⟨(R u78 Z632 78),(R Z5326 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u1 Z1672 1),Z6526,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z7708,Z2694,Z2694⟩,Z3690⟩,⟨⟨(R Z964 u91 91),(R (R Z5557 u62 62) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z1975 102),(R (R Z6900 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u53 Z2822 53),Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4583 u62 62) u106 106) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1180,Z5865,Z1180,Z1180⟩,⟨Z2276,(R (R Z7166 u64 64) u128 128),Z2276,Z2276⟩,Z3088⟩,⟨⟨(R u4 Z335 4),Z5171,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1404,Z6214,Z1404,Z1404⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7509,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3503⟩,⟨⟨(R u15 Z719 15),Z5404,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1787,(R (R Z6628 u64 64) u128 128),Z1787,Z1787⟩,⟨Z2716,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2716,Z2716⟩,Z3732⟩,⟨⟨(R u68 Z999 68),(R Z5717 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2053 u38 38),Z6947,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R Z2907 u128 128),(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4668 u62 62) u112 112) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1231 u72 72),Z5994,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨Z2325,(R (R Z7226 u64 64) u128 128),Z2325,Z2325⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z427 65),Z5207,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u94 94),Z6350,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2609,(R (R Z7587 u64 64) u128 128),Z2609,Z2609⟩,Z3572⟩,⟨⟨(R u65 Z849 65),(R Z5430 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R (R Z6705 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),(R (R Z7811 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3778⟩,⟨⟨(R u117 Z1056 117),(R (R (R (R Z5772 u62 62) u106 106) u112 112) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2143,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2143,Z2143⟩,(R u121 Z2934 121),Z4309⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4714 u62 62) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1305,(R Z6062 u94 94),Z1305,Z1305⟩,⟨Z2404,(R (R Z7277 u64 64) u128 128),Z2404,Z2404⟩,Z3331⟩,⟨⟨Z517,Z5298,Z517,Z517⟩,⟨(R u15 Z1570 15),Z6431,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2665,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2665,Z2665⟩,Z3601⟩,⟨⟨Z903,(R Z5498 u91 91),Z903,Z903⟩,⟨(R u53 Z1891 53),(R Z6808 u94 94),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2780 117),(R (R Z7848 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3828⟩,⟨⟨Z1103,Z5795,Z1103,Z1103⟩,⟨Z2214,(R (R Z7036 u64 64) u128 128),Z2214,Z2214⟩,(R u57 Z2954 57),(R (R (R Z4364 u62 62) u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4542 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1156,(R (R (R Z5845 u62 62) u112 112) u126 126),Z1156,Z1156⟩,⟨Z2241,Z7120,Z2241,Z2241⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z5104 u103 103),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1349,(R (R Z6166 u64 64) u128 128),Z1349,Z1349⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z7387 u64 64) u128 128),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3418⟩,⟨⟨(R Z651 u79 79),(R (R Z5338 u62 62) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1700 65),(R Z6542 u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2700,(R (R Z7722 u64 64) u128 128),Z2700,Z2700⟩,Z3710⟩,⟨⟨(R Z969 u91 91),(R Z5571 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1986,Z6910,Z1986,Z1986⟩,(R u117 Z2843 117),Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4604,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1203 u32 32),(R (R Z5869 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7176,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3098⟩,⟨⟨(R u4 Z347 4),(R (R Z5181 u62 62) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1431 96),(R (R Z6230 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7521 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3536⟩,⟨⟨(R u15 Z723 15),Z5408,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1805,Z6646,Z1805,Z1805⟩,⟨(R u53 Z2722 53),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3738⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5730 u62 62) u103 103) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2086 57),Z6968,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2911 u128 128),(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4683,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1248 57),Z6010,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,(R Z7238 u94 94),Z2344,Z2344⟩,(R Z3233 u64 64)⟩,⟨⟨Z436,(R (R Z5233 u62 62) u126 126),Z436,Z436⟩,⟨Z1499,Z6366,Z1499,Z1499⟩,⟨Z2623,Z7613,Z2623,Z2623⟩,Z3578⟩,⟨⟨Z864,(R (R Z5463 u91 91) u103 103),Z864,Z864⟩,⟨(R u68 Z1848 68),Z6717,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z7824,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3787⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2151,Z7006,Z2151,Z2151⟩,(R u121 Z2938 121),(R (R Z4328 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4726,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1313,Z6086,Z1313,Z1313⟩,⟨(R u15 Z2408 15),Z7287,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3351⟩,⟨⟨(R u4 Z548 4),Z5302,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1581 96),Z6450,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2669,(R (R Z7672 u64 64) u128 128),Z2669,Z2669⟩,Z3632⟩,⟨⟨Z913,(R Z5505 u91 91),Z913,Z913⟩,⟨(R u117 Z1914 117),(R (R Z6828 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2786 117),Z3833⟩,⟨⟨Z1121,(R (R Z5805 u62 62) u126 126),Z1121,Z1121⟩,⟨Z2219,(R (R Z7052 u64 64) u128 128),Z2219,Z2219⟩,(R u121 Z2976 121),(R Z4380 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4552 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1162,(R (R Z5855 u62 62) u126 126),Z1162,Z1162⟩,⟨Z2246,(R Z7128 u94 94),Z2246,Z2246⟩,Z3052⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z5139 u103 103),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1365,Z6182,Z1365,Z1365⟩,⟨Z2459,(R (R Z7396 u64 64) u128 128),Z2459,Z2459⟩,Z3427⟩,⟨⟨(R u78 Z683 78),(R Z5376 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1735 u38 38),(R (R (R Z6566 u64 64) u94 94) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2705,Z7727,Z2705,Z2705⟩,Z3719⟩,⟨⟨(R u4 Z978 4),(R (R Z5582 u62 62) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2001,(R (R Z6916 u64 64) u128 128),Z2001,Z2001⟩,Z2878,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4641 u62 62) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1212,Z5958,Z1212,Z1212⟩,⟨Z2302,Z7185,Z2302,Z2302⟩,Z3102⟩,⟨⟨(R u1 Z392 1),(R (R Z5188 u62 62) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1444 u76 76) u91 91),Z6250,(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,⟨Z2582,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2582,Z2582⟩,Z3542⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z5412,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨(R Z1816 u103 103),Z6673,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2728 53),Z7777,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3749⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5741 u62 62) u103 103) u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2123 121),Z6976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2926 57),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4692,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1271 121),(R (R Z6026 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2348,(R Z7253 u94 94),Z2348,Z2348⟩,Z3256⟩,⟨⟨(R Z462 u14 14),(R Z5268 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6394,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2645,Z7627,Z2645,Z2645⟩,Z3585⟩,⟨⟨Z888,(R Z5478 u91 91),Z888,Z888⟩,⟨(R u68 Z1857 68),(R (R Z6730 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3801⟩,⟨⟨Z1070,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1070,Z1070⟩,⟨Z2159,(R (R Z7021 u64 64) u128 128),Z2159,Z2159⟩,(R u121 Z2942 121),(R (R Z4344 u91 91) u112 112)⟩⟩,⟨⟨⟨Z175,(R (R Z4731 u62 62) u126 126),Z175,Z175⟩,⟨Z1329,(R (R Z6100 u64 64) u128 128),Z1329,Z1329⟩,⟨Z2412,(R (R Z7319 u64 64) u128 128),Z2412,Z2412⟩,Z3357⟩,⟨⟨(R u4 Z561 4),Z5306,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6470,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2673,(R (R Z7684 u64 64) u128 128),Z2673,Z2673⟩,Z3641⟩,⟨⟨Z917,(R (R Z5532 u103 103) u106 106),Z917,Z917⟩,⟨(R u102 Z1963 102),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u53 Z2808 53),Z3840⟩,⟨⟨(R Z1126 u94 94),(R (R Z5814 u62 62) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,(R Z7085 u94 94),Z2223,Z2223⟩,(R u57 Z3001 57),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4578 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1176,(R (R Z5860 u62 62) u126 126),Z1176,Z1176⟩,⟨Z2264,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2264,Z2264⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z328 u72 72) u79 79),(R (R (R Z5155 u62 62) u106 106) u126 126),(R (R Z328 u72 72) u79 79),(R (R Z328 u72 72) u79 79)⟩,⟨Z1396,Z6197,Z1396,Z1396⟩,⟨(R (R Z2478 u16 16) u64 64),Z7494,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3483⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5395 u62 62) u126 126),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u102 Z1750 102),(R (R Z6598 u64 64) u128 128),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2710,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2710,Z2710⟩,Z3725⟩,⟨⟨(R u4 Z986 4),(R (R Z5708 u103 103) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2038,Z6928,Z2038,Z2038⟩,(R Z2884 u64 64),(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4656 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1219 96),Z5978,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2319,Z7210,Z2319,Z2319⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5192 u62 62) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1469,Z6270,Z1469,Z1469⟩,⟨Z2602,(R (R Z7565 u64 64) u128 128),Z2602,Z2602⟩,Z3563⟩,⟨⟨Z833,(R (R Z5417 u62 62) u126 126),Z833,Z833⟩,⟨(R u4 Z1827 4),(R (R Z6685 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3762⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5752 u62 62) u103 103) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2131 u106 106),Z6988,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2930 121),Z4294⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4702 u62 62) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1288,Z6046,Z1288,Z1288⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z7264 u64 64) u128 128),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5282,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1566,(R Z6410 u94 94),Z1566,Z1566⟩,⟨Z2660,Z7640,Z2660,Z2660⟩,Z3593⟩,⟨⟨Z894,(R (R Z5493 u91 91) u112 112),Z894,Z894⟩,⟨(R u68 Z1863 68),Z6760,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2752 117),(R (R Z7841 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3809⟩,⟨⟨Z1090,(R (R (R Z5786 u62 62) u106 106) u126 126),Z1090,Z1090⟩,⟨Z2198,(R (R Z7030 u64 64) u128 128),Z2198,Z2198⟩,Z2946,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5074,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1336 u94 94),Z6118,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u15 Z2416 15),Z7347,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3376⟩,⟨⟨(R u15 Z613 15),Z5311,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z6494 u94 94),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2679,(R Z7693 u94 94),Z2679,Z2679⟩,Z3682⟩,⟨⟨Z944,(R Z5547 u106 106),Z944,Z944⟩,⟨(R u102 Z1971 102),(R (R Z6880 u64 64) u128 128),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u53 Z2818 53),Z3860⟩,⟨⟨Z1132,(R (R Z5830 u62 62) u126 126),Z1132,Z1132⟩,⟨Z2233,(R (R Z7094 u64 64) u128 128),Z2233,Z2233⟩,(R u57 Z3011 57),(R (R Z4414 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4524 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1151,(R Z5839 u112 112),Z1151,Z1151⟩,⟨Z2238,Z7115,Z2238,Z2238⟩,(R u121 Z3026 121)⟩,⟨⟨Z225,Z5087,Z225,Z225⟩,⟨Z1346,Z6150,Z1346,Z1346⟩,⟨(R u15 Z2421 15),Z7367,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3413⟩,⟨⟨(R u78 Z633 78),Z5331,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1689 65),(R (R Z6530 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2695,Z7712,Z2695,Z2695⟩,Z3691⟩,⟨⟨Z966,Z5558,Z966,Z966⟩,⟨(R u102 Z1976 102),Z6901,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u117 Z2833 117),Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4584 u62 62) u106 106) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,(R (R Z5866 u62 62) u126 126),Z1181,Z1181⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z7169 u64 64) u128 128),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3092⟩,⟨⟨(R u4 Z340 4),(R Z5174 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1415 u32 32),Z6218,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7511 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3527⟩,⟨⟨(R u15 Z720 15),Z5405,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1789,Z6630,Z1789,Z1789⟩,⟨Z2717,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2717,Z2717⟩,Z3733⟩,⟨⟨(R u68 Z1002 68),(R Z5722 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z2068 102),(R Z6949 u94 94),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z2908,Z4237⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4672 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,Z5998,Z1235,Z1235⟩,⟨Z2334,Z7229,Z2334,Z2334⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z428 65),(R Z5208 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u94 94),Z6351,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2610,(R Z7593 u94 94),Z2610,Z2610⟩,Z3574⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5454 u91 91) u103 103) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R (R Z6706 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),(R (R Z7814 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3780⟩,⟨⟨(R u117 Z1058 117),(R Z5774 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2145,Z7003,Z2145,Z2145⟩,(R u121 Z2935 121),Z4310⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4716 u62 62) u126 126),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1310,Z6074,Z1310,Z1310⟩,⟨(R u15 Z2405 15),Z7278,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3337⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z5299,(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1571,Z6442,Z1571,Z1571⟩,⟨Z2666,(R (R Z7659 u64 64) u128 128),Z2666,Z2666⟩,Z3603⟩,⟨⟨Z905,(R Z5500 u91 91),Z905,Z905⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z6817 u64 64) u128 128),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7850 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3829⟩,⟨⟨Z1108,(R Z5797 u112 112),Z1108,Z1108⟩,⟨Z2215,Z7039,Z2215,Z2215⟩,(R u57 Z2955 57),(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4544 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1158,(R (R (R Z5848 u62 62) u112 112) u126 126),Z1158,Z1158⟩,⟨Z2242,Z7123,Z2242,Z2242⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z5111,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1358,(R (R Z6168 u64 64) u128 128),Z1358,Z1358⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R Z7391 u64 64) u128 128),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3420⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z5339,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1706,(R Z6550 u94 94),Z1706,Z1706⟩,⟨Z2701,Z7723,Z2701,Z2701⟩,Z3713⟩,⟨⟨Z970,(R (R Z5575 u62 62) u126 126),Z970,Z970⟩,⟨Z1990,Z6912,Z1990,Z1990⟩,(R u117 Z2845 117),Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4610,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1207 u32 32),(R (R Z5871 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z7179,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z353 4),Z5182,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1433 96),Z6238,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2560,(R Z7522 u94 94),Z2560,Z2560⟩,Z3538⟩,⟨⟨(R u15 Z724 15),Z5409,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1813 u103 103),(R (R Z6650 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2724 53),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩,⟨⟨(R u68 Z1010 68),(R Z5731 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2089 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2920 57),(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4686 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1254 57),Z6014,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2345,Z7242,Z2345,Z2345⟩,(R Z3234 u64 64)⟩,⟨⟨Z440,Z5234,Z440,Z440⟩,⟨Z1505,Z6374,Z1505,Z1505⟩,⟨Z2634,(R (R Z7617 u64 64) u128 128),Z2634,Z2634⟩,Z3579⟩,⟨⟨Z882,(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),Z882,Z882⟩,⟨(R u68 Z1851 68),Z6719,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩,⟨⟨(R u117 Z1065 117),(R Z5778 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2154,(R (R Z7008 u64 64) u128 128),Z2154,Z2154⟩,(R u121 Z2939 121),(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4728,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1316,Z6090,Z1316,Z1316⟩,⟨Z2409,(R (R Z7289 u64 64) u128 128),Z2409,Z2409⟩,Z3352⟩,⟨⟨(R u4 Z554 4),Z5303,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1583 96),(R Z6454 u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2670,(R (R Z7677 u64 64) u128 128),Z2670,Z2670⟩,Z3633⟩,⟨⟨Z914,(R (R (R Z5506 u62 62) u91 91) u126 126),Z914,Z914⟩,⟨(R u117 Z1917 117),Z6835,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 (R u102 Z2789 102) 117),Z3835⟩,⟨⟨(R Z1123 u94 94),Z5807,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2220,(R (R Z7067 u64 64) u128 128),Z2220,Z2220⟩,(R u121 Z2981 121),(R Z4382 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4554 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1163,Z5856,Z1163,Z1163⟩,⟨Z2248,(R Z7129 u94 94),Z2248,Z2248⟩,Z3061⟩,⟨⟨Z281,(R Z5140 u103 103),Z281,Z281⟩,⟨Z1366,Z6186,Z1366,Z1366⟩,⟨Z2465,(R (R Z7397 u64 64) u128 128),Z2465,Z2465⟩,Z3428⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5378 u106 106),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1736,(R (R (R Z6568 u64 64) u94 94) u128 128),Z1736,Z1736⟩,⟨Z2706,(R (R Z7729 u64 64) u128 128),Z2706,Z2706⟩,Z3721⟩,⟨⟨(R u4 Z980 4),Z5583,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2002,Z6920,Z2002,Z2002⟩,(R Z2880 u64 64),(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4642 u62 62) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1213 96),Z5962,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2313,(R (R Z7187 u64 64) u128 128),Z2313,Z2313⟩,(R Z3103 u128 128)⟩,⟨⟨(R u1 Z396 1),Z5189,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,(R Z6254 u94 94),Z1447,Z1447⟩,⟨Z2585,Z7531,Z2585,Z2585⟩,Z3543⟩,⟨⟨(R u15 Z731 15),(R (R Z5413 u62 62) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,Z6674,Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2125 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2927 57),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4694,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1279 121),Z6030,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2349,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2349,Z2349⟩,(R Z3258 u128 128)⟩,⟨⟨Z464,(R Z5274 u106 106),Z464,Z464⟩,⟨Z1553,(R (R Z6398 u64 64) u128 128),Z1553,Z1553⟩,⟨Z2646,(R (R Z7631 u64 64) u128 128),Z2646,Z2646⟩,Z3586⟩,⟨⟨Z889,(R (R (R Z5479 u62 62) u91 91) u126 126),Z889,Z889⟩,⟨(R u68 Z1859 68),(R Z6738 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),Z7834,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3803⟩,⟨⟨Z1076,(R Z5782 u106 106),Z1076,Z1076⟩,⟨Z2189,Z7022,Z2189,Z2189⟩,(R u121 Z2943 121),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4732 u62 62) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1330,Z6102,Z1330,Z1330⟩,⟨Z2413,(R (R Z7331 u64 64) u128 128),Z2413,Z2413⟩,Z3359⟩,⟨⟨(R u4 Z566 4),(R (R Z5308 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1637 96),Z6474,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2675,(R (R Z7686 u64 64) u128 128),Z2675,Z2675⟩,Z3642⟩,⟨⟨Z932,(R Z5533 u103 103),Z932,Z932⟩,⟨(R u102 Z1964 102),(R (R Z6855 u64 64) u128 128),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u53 Z2809 53),Z3854⟩,⟨⟨(R Z1127 u94 94),(R (R Z5816 u62 62) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,Z7086,Z2224,Z2224⟩,(R u57 Z3002 57),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4579 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1177,Z5861,Z1177,Z1177⟩,⟨Z2266,(R (R Z7144 u64 64) u128 128),Z2266,Z2266⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R (R Z329 u72 72) u79 79) u103 103),(R (R Z5163 u62 62) u126 126),(R (R (R Z329 u72 72) u79 79) u103 103),(R (R (R Z329 u72 72) u79 79) u103 103)⟩,⟨Z1397,Z6206,Z1397,Z1397⟩,⟨(R (R Z2479 u16 16) u64 64),Z7501,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3489⟩,⟨⟨(R u15 Z716 15),(R Z5399 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1762 u106 106),(R (R Z6600 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2713,(R Z7743 u94 94),Z2713,Z2713⟩,Z3726⟩,⟨⟨(R u4 Z987 4),(R (R Z5709 u103 103) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2047,Z6929,Z2047,Z2047⟩,(R Z2885 u64 64),(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4665 u62 62) u112 112) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1221,Z5982,Z1221,Z1221⟩,⟨Z2320,(R (R Z7214 u64 64) u128 128),Z2320,Z2320⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z421 65),(R Z5193 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1472,Z6274,Z1472,Z1472⟩,⟨Z2606,Z7575,Z2606,Z2606⟩,Z3564⟩,⟨⟨(R u65 Z840 65),(R (R Z5420 u91 91) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R (R Z6686 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2736 53),(R (R Z7793 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3763⟩,⟨⟨(R u53 Z1032 53),(R Z5755 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2138,Z6990,Z2138,Z2138⟩,(R u121 Z2931 121),Z4303⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4704 u62 62) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1299,Z6050,Z1299,Z1299⟩,⟨Z2401,Z7267,Z2401,Z2401⟩,Z3263⟩,⟨⟨(R u15 Z499 15),(R (R Z5283 u62 62) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u15 Z1567 15),Z6414,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2661,(R (R Z7642 u64 64) u128 128),Z2661,Z2661⟩,Z3594⟩,⟨⟨Z895,(R Z5494 u91 91),Z895,Z895⟩,⟨(R u68 Z1864 68),(R (R Z6763 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),(R (R Z7842 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3823⟩,⟨⟨Z1093,(R Z5787 u106 106),Z1093,Z1093⟩,⟨Z2207,Z7031,Z2207,Z2207⟩,(R u57 Z2948 57),(R (R (R Z4361 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5078 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1337 u94 94),Z6122,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u15 Z2417 15),Z7348,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3378⟩,⟨⟨(R u15 Z615 15),(R (R Z5312 u62 62) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6498,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2681,(R (R (R Z7696 u64 64) u94 94) u128 128),Z2681,Z2681⟩,Z3683⟩,⟨⟨Z947,(R Z5548 u106 106),Z947,Z947⟩,⟨(R u102 Z1972 102),(R (R Z6882 u64 64) u128 128),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u53 Z2819 53),Z3861⟩,⟨⟨Z1134,(R (R Z5833 u62 62) u126 126),Z1134,Z1134⟩,⟨Z2234,Z7103,Z2234,Z2234⟩,(R u57 Z3012 57),(R (R Z4416 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4528 u103 103) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1153,(R (R (R Z5841 u62 62) u112 112) u126 126),Z1153,Z1153⟩,⟨Z2239,(R (R Z7117 u64 64) u128 128),Z2239,Z2239⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z249 u14 14),(R Z5098 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1347,Z6154,Z1347,Z1347⟩,⟨Z2439,(R (R Z7369 u64 64) u128 128),Z2439,Z2439⟩,Z3415⟩,⟨⟨(R u78 Z634 78),(R Z5333 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1694 65),(R (R Z6532 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2697,Z7714,Z2697,Z2697⟩,Z3692⟩,⟨⟨(R Z967 u91 91),(R (R Z5564 u62 62) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1982,Z6905,Z1982,Z1982⟩,(R u117 Z2834 117),Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4586 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,Z5867,Z1182,Z1182⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z7171 u64 64) u128 128),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3093⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5176 u62 62) u112 112) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1419 u32 32),Z6222,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7513,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3530⟩,⟨⟨(R u15 Z721 15),(R (R Z5406 u62 62) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1793,Z6634,Z1793,Z1793⟩,⟨Z2718,(R Z7759 u94 94),Z2718,Z2718⟩,Z3735⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5723 u62 62) u103 103) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6957,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,(R Z2909 u128 128),Z4239⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4674,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),Z6002,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z7235,Z2336,Z2336⟩,Z3211⟩,⟨⟨(R u65 Z430 65),(R (R Z5211 u91 91) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u94 94),Z6358,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2611,(R (R (R Z7596 u64 64) u94 94) u128 128),Z2611,Z2611⟩,Z3575⟩,⟨⟨(R u65 Z854 65),(R (R Z5455 u91 91) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),(R (R Z6710 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R (R Z7816 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3784⟩,⟨⟨(R u117 Z1059 117),(R Z5775 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2147,Z7004,Z2147,Z2147⟩,(R u121 Z2936 121),(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4722 u62 62) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1311,Z6078,Z1311,Z1311⟩,⟨Z2406,(R (R Z7282 u64 64) u128 128),Z2406,Z2406⟩,Z3339⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z5300,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u15 Z1572 15),(R (R Z6446 u64 64) u128 128),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2667,Z7663,Z2667,Z2667⟩,Z3613⟩,⟨⟨Z908,(R (R (R Z5501 u62 62) u91 91) u126 126),Z908,Z908⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6825,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2783 117),(R (R Z7851 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3830⟩,⟨⟨Z1114,(R (R (R Z5800 u62 62) u112 112) u126 126),Z1114,Z1114⟩,⟨Z2216,Z7042,Z2216,Z2216⟩,(R u57 Z2956 57),(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4546 u62 62) u103 103) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,(R (R (R Z5850 u62 62) u112 112) u126 126),Z1160,Z1160⟩,⟨Z2243,Z7124,Z2243,Z2243⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z262 78),(R (R Z5113 u62 62) u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1363,Z6170,Z1363,Z1363⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z7392,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3422⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R (R Z5371 u62 62) u103 103) u126 126),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1712,(R Z6554 u94 94),Z1712,Z1712⟩,⟨Z2703,Z7724,Z2703,Z2703⟩,Z3716⟩,⟨⟨(R u4 Z973 4),Z5576,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1995,Z6913,Z1995,Z1995⟩,(R u117 Z2847 117),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4614 u62 62) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1208 u32 32),(R (R Z5872 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,Z7183,Z2295,Z2295⟩,(R Z3100 u128 128)⟩,⟨⟨Z387,(R (R Z5185 u62 62) u126 126),Z387,Z387⟩,⟨Z1435,Z6242,Z1435,Z1435⟩,⟨Z2576,(R Z7527 u94 94),Z2576,Z2576⟩,Z3539⟩,⟨⟨(R u15 Z725 15),(R (R Z5410 u62 62) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1814 u103 103),(R (R Z6652 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2725 53),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3741⟩,⟨⟨(R u68 Z1012 68),(R (R (R (R Z5736 u62 62) u103 103) u112 112) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2095 57),(R Z6972 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2921 57),Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4688 u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1268 121),Z6018,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2346,Z7243,Z2346,Z2346⟩,(R Z3235 u64 64)⟩,⟨⟨Z456,(R (R (R Z5266 u62 62) u103 103) u126 126),Z456,Z456⟩,⟨(R (R Z1521 u14 14) u32 32),Z6382,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2635,(R (R Z7622 u64 64) u128 128),Z2635,Z2635⟩,Z3581⟩,⟨⟨Z885,(R (R Z5472 u91 91) u106 106),Z885,Z885⟩,⟨(R u68 Z1853 68),(R Z6721 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R (R Z7829 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3791⟩,⟨⟨(R u117 Z1067 117),(R Z5779 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2156,(R (R Z7015 u64 64) u128 128),Z2156,Z2156⟩,(R u121 Z2940 121),(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4729 u62 62) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1322,Z6094,Z1322,Z1322⟩,⟨(R u15 Z2410 15),(R (R Z7291 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3353⟩,⟨⟨(R u4 Z555 4),Z5304,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1588 96),Z6462,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2671,(R (R Z7681 u64 64) u128 128),Z2671,Z2671⟩,Z3635⟩,⟨⟨Z915,(R Z5507 u91 91),Z915,Z915⟩,⟨(R u102 Z1961 102),(R (R Z6838 u64 64) u128 128),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2806,Z3837⟩,⟨⟨(R Z1124 u94 94),(R (R Z5809 u62 62) u126 126),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2221,Z7082,Z2221,Z2221⟩,Z2999,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4562 u106 106) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1165,(R (R Z5858 u62 62) u126 126),Z1165,Z1165⟩,⟨Z2254,(R Z7132 u94 94),Z2254,Z2254⟩,Z3068⟩,⟨⟨(R u15 Z301 15),(R (R (R Z5146 u62 62) u103 103) u126 126),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1367,Z6190,Z1367,Z1367⟩,⟨(R Z2475 u64 64),(R Z7491 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3462⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R (R (R Z5380 u62 62) u106 106) u126 126),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R Z1738 u38 38),Z6581,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2707,(R (R Z7731 u64 64) u128 128),Z2707,Z2707⟩,Z3722⟩,⟨⟨(R u4 Z982 4),(R (R Z5584 u62 62) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2003,Z6923,Z2003,Z2003⟩,(R Z2881 u64 64),(R (R Z4181 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4643 u62 62) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1215,Z5966,Z1215,Z1215⟩,⟨Z2316,Z7204,Z2316,Z2316⟩,(R Z3104 u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z5190 u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1450,Z6258,Z1450,Z1450⟩,⟨Z2598,(R (R Z7538 u64 64) u128 128),Z2598,Z2598⟩,Z3546⟩,⟨⟨Z811,Z5414,Z811,Z811⟩,⟨(R u4 Z1822 4),Z6678,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z7782,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3758⟩,⟨⟨Z1018,(R (R (R Z5748 u62 62) u103 103) u126 126),Z1018,Z1018⟩,⟨(R u121 Z2126 121),Z6986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2928 57),(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4696,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u121 Z1280 121),Z6034,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2370 u14 14) u38 38),Z7260,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z466 u14 14),(R (R (R Z5275 u62 62) u106 106) u126 126),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1564,(R (R Z6400 u64 64) u128 128),Z1564,Z1564⟩,⟨Z2649,(R (R Z7632 u64 64) u128 128),Z2649,Z2649⟩,Z3589⟩,⟨⟨Z890,(R (R (R Z5486 u62 62) u91 91) u126 126),Z890,Z890⟩,⟨(R u68 Z1860 68),(R (R Z6747 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3806⟩,⟨⟨Z1087,(R Z5783 u106 106),Z1087,Z1087⟩,⟨Z2194,(R (R Z7026 u64 64) u128 128),Z2194,Z2194⟩,(R u121 Z2944 121),(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5071 u62 62) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1334,Z6106,Z1334,Z1334⟩,⟨(R u15 Z2414 15),Z7334,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3373⟩,⟨⟨Z599,Z5309,Z599,Z599⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z6490 u64 64) u128 128),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2677,(R (R Z7687 u64 64) u128 128),Z2677,Z2677⟩,Z3644⟩,⟨⟨Z935,(R (R (R Z5540 u62 62) u103 103) u126 126),Z935,Z935⟩,⟨(R u102 Z1967 102),(R (R Z6873 u64 64) u128 128),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u53 Z2810 53),Z3858⟩,⟨⟨(R Z1128 u94 94),(R (R (R Z5821 u62 62) u112 112) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2225,Z7087,Z2225,Z2225⟩,(R u57 Z3003 57),Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4581 u62 62) u106 106) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1178,(R (R Z5862 u62 62) u126 126),Z1178,Z1178⟩,⟨Z2267,(R (R Z7151 u64 64) u128 128),Z2267,Z2267⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z330 u72 72) u103 103),(R Z5165 u112 112),(R (R Z330 u72 72) u103 103),(R (R Z330 u72 72) u103 103)⟩,⟨Z1398,Z6210,Z1398,Z1398⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7502 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3493⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5401 u62 62) u112 112) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1765,Z6602,Z1765,Z1765⟩,⟨Z2714,(R Z7744 u94 94),Z2714,Z2714⟩,Z3729⟩,⟨⟨(R u4 Z989 4),(R (R Z5714 u103 103) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2050,(R (R Z6931 u64 64) u128 128),Z2050,Z2050⟩,Z2904,Z4200⟩⟩,⟨⟨⟨Z88,(R (R (R Z4666 u62 62) u112 112) u126 126),Z88,Z88⟩,⟨(R u96 Z1223 96),Z5986,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2321,Z7222,Z2321,Z2321⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z422 65),Z5194,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1473,Z6278,Z1473,Z1473⟩,⟨Z2607,(R (R Z7577 u64 64) u128 128),Z2607,Z2607⟩,Z3566⟩,⟨⟨(R u65 Z843 65),(R (R Z5424 u91 91) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),(R (R Z6697 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),(R (R Z7795 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3775⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2140,(R (R Z6991 u64 64) u128 128),Z2140,Z2140⟩,(R u121 Z2932 121),(R (R Z4306 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4706,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1300,Z6054,Z1300,Z1300⟩,⟨Z2402,Z7273,Z2402,Z2402⟩,Z3317⟩,⟨⟨(R u15 Z500 15),(R (R Z5290 u62 62) u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1568,Z6418,Z1568,Z1568⟩,⟨Z2662,(R Z7648 u94 94),Z2662,Z2662⟩,Z3595⟩,⟨⟨Z899,(R Z5496 u91 91),Z899,Z899⟩,⟨Z1871,Z6803,Z1871,Z1871⟩,⟨(R u53 Z2757 53),(R (R Z7845 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3826⟩,⟨⟨Z1098,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1098,Z1098⟩,⟨Z2210,(R (R Z7033 u64 64) u128 128),Z2210,Z2210⟩,(R u57 Z2949 57),(R (R (R Z4362 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5083,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1338,Z6126,Z1338,Z1338⟩,⟨Z2418,(R (R Z7352 u64 64) u128 128),Z2418,Z2418⟩,Z3380⟩,⟨⟨Z619,(R Z5322 u91 91),Z619,Z619⟩,⟨(R u1 Z1663 1),Z6502,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2691,(R (R Z7704 u64 64) u128 128),Z2691,Z2691⟩,Z3684⟩,⟨⟨Z950,(R (R (R Z5549 u62 62) u106 106) u126 126),Z950,Z950⟩,⟨(R u102 Z1973 102),(R (R Z6883 u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u53 Z2820 53),Z3862⟩,⟨⟨Z1135,(R (R Z5835 u62 62) u126 126),Z1135,Z1135⟩,⟨Z2235,(R (R Z7106 u64 64) u128 128),Z2235,Z2235⟩,(R u57 Z3013 57),Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4536 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1155,(R Z5843 u112 112),Z1155,Z1155⟩,⟨Z2240,Z7119,Z2240,Z2240⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R (R Z5100 u62 62) u91 91) u126 126),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1348,Z6162,Z1348,Z1348⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7383,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3417⟩,⟨⟨(R u78 Z635 78),Z5336,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1698 65),(R Z6534 u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,(R (R Z7717 u64 64) u128 128),Z2699,Z2699⟩,Z3707⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5570 u62 62) u112 112) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1984,Z6908,Z1984,Z1984⟩,(R u117 Z2836 117),Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R (R Z5868 u62 62) u126 126),Z1186,Z1186⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7172 u64 64) u128 128),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3094⟩,⟨⟨(R u4 Z346 4),(R Z5177 u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1420 u32 32),Z6226,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7518,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3531⟩,⟨⟨(R u15 Z722 15),Z5407,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1799,Z6642,Z1799,Z1799⟩,⟨(R u53 Z2721 53),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3737⟩,⟨⟨(R u68 Z1006 68),(R Z5724 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2083,(R (R Z6958 u64 64) u128 128),Z2083,Z2083⟩,(R Z2910 u128 128),Z4240⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4682,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),Z6006,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,(R (R Z7237 u64 64) u128 128),Z2342,Z2342⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5220 u62 62) u91 91) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u94 94),(R Z6362 u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2613,(R (R Z7604 u64 64) u128 128),Z2613,Z2613⟩,Z3577⟩,⟨⟨Z859,(R (R (R (R Z5462 u62 62) u91 91) u103 103) u126 126),Z859,Z859⟩,⟨(R u4 Z1838 4),(R (R Z6712 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3786⟩,⟨⟨(R u117 Z1062 117),(R Z5776 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2149,Z7005,Z2149,Z2149⟩,(R u121 Z2937 121),(R (R Z4326 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4724 u62 62) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1312,Z6082,Z1312,Z1312⟩,⟨Z2407,(R (R Z7286 u64 64) u128 128),Z2407,Z2407⟩,Z3341⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5301 u62 62) u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u15 Z1573 15),(R (R Z6448 u64 64) u128 128),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2668,(R (R Z7666 u64 64) u128 128),Z2668,Z2668⟩,Z3620⟩,⟨⟨Z911,(R (R (R Z5504 u62 62) u91 91) u126 126),Z911,Z911⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6826,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7852 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3831⟩,⟨⟨Z1115,(R Z5801 u112 112),Z1115,Z1115⟩,⟨Z2217,Z7048,Z2217,Z2217⟩,(R u121 Z2974 121),(R Z4378 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4548 u62 62) u103 103) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1161,(R (R (R Z5852 u62 62) u112 112) u126 126),Z1161,Z1161⟩,⟨Z2245,(R (R Z7127 u64 64) u128 128),Z2245,Z2245⟩,(R Z3050 u91 91)⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z5114,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1364,Z6178,Z1364,Z1364⟩,⟨Z2455,(R (R Z7394 u64 64) u128 128),Z2455,Z2455⟩,Z3424⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z5372 u103 103),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R Z1734 u38 38),(R Z6562 u94 94),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2704,(R (R Z7726 u64 64) u128 128),Z2704,Z2704⟩,Z3718⟩,⟨⟨(R u4 Z976 4),(R (R Z5579 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1998,Z6914,Z1998,Z1998⟩,Z2859,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4616 u62 62) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1210 96),Z5954,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2299,Z7184,Z2299,Z2299⟩,(R Z3101 u128 128)⟩,⟨⟨(R u1 Z389 1),Z5186,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1438 96),Z6246,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2581,(R Z7528 u94 94),Z2581,Z2581⟩,Z3540⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z5411,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1815,(R (R Z6670 u64 64) u128 128),Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R (R Z7775 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3743⟩,⟨⟨(R u68 Z1013 68),(R (R Z5737 u103 103) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2121 121),Z6973,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2922 57),Z4252⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4690,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 Z1270 121),Z6022,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,(R (R Z7247 u64 64) u128 128),Z2347,Z2347⟩,Z3237⟩,⟨⟨(R Z461 u14 14),(R Z5267 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z6386,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨Z2639,(R (R Z7626 u64 64) u128 128),Z2639,Z2639⟩,Z3582⟩,⟨⟨Z887,(R Z5477 u91 91),Z887,Z887⟩,⟨(R u68 Z1854 68),Z6727,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R (R Z7831 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3799⟩,⟨⟨(R u117 Z1069 117),(R Z5780 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2157,Z7019,Z2157,Z2157⟩,(R u121 Z2941 121),(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),(R (R Z4730 u62 62) u126 126),(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,⟨Z1328,(R (R Z6098 u64 64) u128 128),Z1328,Z1328⟩,⟨(R u15 Z2411 15),(R (R Z7292 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3355⟩,⟨⟨(R u4 Z560 4),(R (R Z5305 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1594,Z6466,Z1594,Z1594⟩,⟨Z2672,Z7683,Z2672,Z2672⟩,Z3637⟩,⟨⟨Z916,(R (R (R Z5508 u62 62) u91 91) u126 126),Z916,Z916⟩,⟨(R u102 Z1962 102),(R Z6845 u94 94),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u53 Z2807 53),Z3839⟩,⟨⟨Z1125,(R (R Z5812 u62 62) u126 126),Z1125,Z1125⟩,⟨Z2222,Z7083,Z2222,Z2222⟩,(R u57 Z3000 57),Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4567 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1172,Z5859,Z1172,Z1172⟩,⟨Z2255,(R Z7133 u94 94),Z2255,Z2255⟩,Z3072⟩,⟨⟨Z304,(R Z5153 u106 106),Z304,Z304⟩,⟨Z1394,(R Z6194 u94 94),Z1394,Z1394⟩,⟨(R (R Z2477 u16 16) u64 64),Z7493,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3465⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R Z5388 u62 62) u126 126),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u102 Z1744 102),(R (R Z6597 u64 64) u128 128),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2709,(R (R Z7732 u64 64) u128 128),Z2709,Z2709⟩,Z3724⟩,⟨⟨(R u4 Z984 4),(R (R Z5586 u62 62) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2030,Z6927,Z2030,Z2030⟩,(R Z2883 u64 64),(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4644 u62 62) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1217 96),Z5974,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2318,(R Z7205 u94 94),Z2318,Z2318⟩,Z3105⟩,⟨⟨(R u65 Z415 65),Z5191,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1455,Z6266,Z1455,Z1455⟩,⟨Z2600,(R (R Z7563 u64 64) u128 128),Z2600,Z2600⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R (R Z5415 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),Z6682,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3760⟩,⟨⟨Z1023,(R (R (R Z5750 u62 62) u103 103) u126 126),Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z6987,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2929 57),Z4290⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4698,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1282 u91 91),Z6038,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2372 u14 14) u38 38) u62 62),Z7262,(R (R (R Z2372 u14 14) u38 38) u62 62),(R (R (R Z2372 u14 14) u38 38) u62 62)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z472 78),Z5281,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u15 Z1565 15),Z6406,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2659,(R Z7633 u94 94),Z2659,Z2659⟩,Z3591⟩,⟨⟨Z892,(R (R (R (R Z5492 u62 62) u91 91) u112 112) u126 126),Z892,Z892⟩,⟨(R u68 Z1862 68),Z6750,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R (R Z7839 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3808⟩,⟨⟨Z1088,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1088,Z1088⟩,⟨Z2196,Z7028,Z2196,Z2196⟩,(R u121 Z2945 121),(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5073 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1335 u94 94),Z6114,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2415,(R (R Z7342 u64 64) u128 128),Z2415,Z2415⟩,Z3375⟩,⟨⟨(R u15 Z611 15),(R (R Z5310 u62 62) u126 126),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z6492 u64 64) u128 128),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2678,(R Z7688 u94 94),Z2678,Z2678⟩,Z3651⟩,⟨⟨Z938,(R Z5542 u106 106),Z938,Z938⟩,⟨(R u102 Z1968 102),(R (R Z6877 u64 64) u128 128),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u53 Z2817 53),Z3859⟩,⟨⟨Z1129,(R (R Z5826 u62 62) u126 126),Z1129,Z1129⟩,⟨Z2228,Z7091,Z2228,Z2228⟩,(R u57 Z3010 57),(R (R Z4413 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1179,(R (R Z5864 u62 62) u126 126),Z1179,Z1179⟩,⟨Z2268,(R (R Z7162 u64 64) u128 128),Z2268,Z2268⟩,Z3087⟩,⟨⟨(R (R (R Z332 u72 72) u79 79) u103 103),(R (R Z5170 u62 62) u126 126),(R (R (R Z332 u72 72) u79 79) u103 103),(R (R (R Z332 u72 72) u79 79) u103 103)⟩,⟨Z1403,Z6213,Z1403,Z1403⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7508,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3495⟩,⟨⟨(R u15 Z718 15),Z5403,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1782,(R (R Z6626 u64 64) u128 128),Z1782,Z1782⟩,⟨Z2715,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2715,Z2715⟩,Z3730⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2052 u38 38),Z6946,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R Z2906 u128 128),(R Z4212 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4667 u62 62) u112 112) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1226 96),(R Z5990 u94 94),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2322,Z7223,Z2322,Z2322⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5206 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,Z6286,Z1485,Z1485⟩,⟨Z2608,Z7584,Z2608,Z2608⟩,Z3568⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5429 u62 62) u91 91) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R (R Z6698 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2738 117),(R (R Z7796 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3776⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2141,(R Z6999 u94 94),Z2141,Z2141⟩,(R u121 Z2933 121),(R (R Z4308 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4708,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1302,Z6058,Z1302,Z1302⟩,⟨Z2403,Z7275,Z2403,Z2403⟩,Z3319⟩,⟨⟨(R u15 Z512 15),(R (R (R Z5296 u62 62) u112 112) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u15 Z1569 15),Z6430,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2663,(R Z7649 u94 94),Z2663,Z2663⟩,Z3596⟩,⟨⟨Z901,(R (R (R Z5497 u62 62) u91 91) u126 126),Z901,Z901⟩,⟨(R u53 Z1885 53),(R (R Z6805 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),(R (R Z7847 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3827⟩,⟨⟨Z1101,(R (R Z5794 u62 62) u126 126),Z1101,Z1101⟩,⟨Z2212,(R (R Z7035 u64 64) u128 128),Z2212,Z2212⟩,(R u57 Z2950 57),(R (R (R Z4363 u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5085,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1339 u94 94),(R Z6130 u94 94),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u15 Z2419 15),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3382⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5325 u62 62) u91 91) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1668 1),Z6506,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2693,Z7707,Z2693,Z2693⟩,Z3686⟩,⟨⟨Z956,Z5556,Z956,Z956⟩,⟨(R u102 Z1974 102),Z6899,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u53 Z2821 53),Z3866⟩,⟨⟨Z1137,(R (R Z5837 u62 62) u126 126),Z1137,Z1137⟩,⟨Z2236,Z7107,Z2236,Z2236⟩,(R u57 Z3014 57),(R (R Z4516 u103 103) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25369 ok25369)
