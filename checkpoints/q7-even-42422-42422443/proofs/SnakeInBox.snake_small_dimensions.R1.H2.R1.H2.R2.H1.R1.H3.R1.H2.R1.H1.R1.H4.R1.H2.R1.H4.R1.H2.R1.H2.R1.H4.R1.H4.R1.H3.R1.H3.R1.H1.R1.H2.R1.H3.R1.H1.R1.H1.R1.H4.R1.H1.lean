import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s37040 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490135) (lf 15235530972) (lf 286725)) (node (lf 3288670245) (lf 981902375437156438) (lf 7969876233336327274528) (lf 3288670245)) (node (lf 14698504331) (lf 119854821228574) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 1144016568390189114) (lf 1958115) (lf 1958115))) (node (node (lf 1646725) (lf 95666437472284) (lf 7969840193544191967244) (lf 1646725)) (node (lf 11215841098488869093392) (lf 138547391594616) (lf 7010609521500759752752) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 16106766380) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 131956428701792) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 123154228576300) (lf 5903633724897170210836) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 102259816349724) (lf 1044957173300133968) (lf 94905178124558541550665770)) (node (lf 1558312547387064394) (lf 1144009971320078382) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1720444884832141374) (lf 1022421578950361108) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1279055281669775380) (lf 8926117942) (lf 999890386807996438) (lf 1279055281669775380)) (node (lf 13356277955) (lf 5234851870) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1008918473160097846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 846773493613166640) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597573) (lf 3490145) (lf 6789068428839538032652) (lf 1597573)) (node (lf 8560118009301034123428) (lf 131956026155098) (lf 8560036937906308562980) (lf 8560118009301034123428)) (node (lf 121510062301325) (lf 16107110430) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177957) (lf 1135039061183922252) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 125351036682247) (lf 999880490666328078) (lf 13624270987)) (node (lf 12550840499) (lf 139646432690204) (lf 999903583229427768) (lf 12550840499)) (node (lf 16443482261) (lf 1035953265466703916) (lf 16443482261) (lf 16443482261)) (node (lf 7852564533) (lf 1144040757646000230) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190675) (lf 139646432804871) (lf 6936768486617095995412) (lf 99516071190675)) (node (lf 33539064438813) (lf 1144026463994478620) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980386013) (lf 131953073258542) (lf 16980386013) (lf 16980386013)) (node (lf 139654890127584) (lf 1022425977131155478) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 53328528777241) (lf 102263507501114) (lf 990896381692985366) (lf 53328528777241)) (node (lf 15369576645) (lf 1026916379263352862) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 1035953265466703926) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260721) (lf 1022425979412856888) (lf 3260721) (lf 3260721)))) (node (node (node (lf 565253) (lf 3506539) (lf 7010483400919983849484) (lf 565253)) (node (lf 33538124849165) (lf 1135030260460388448) (lf 7969840206738331500580) (lf 33538124849165)) (node (lf 12322920480632667160590) (lf 98961281417260) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194287) (lf 131956831207502) (lf 16175194287) (lf 16175194287))) (node (node (lf 25840603766799) (lf 139647037456412) (lf 999887087736193038) (lf 25840603766799)) (node (lf 103915996995733) (lf 95661135872028) (lf 990906279847919676) (lf 103915996995733)) (node (lf 122610110881991) (lf 8043591159733843034158) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 1022420478901846028) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910037) (lf 131953073365038) (lf 999903580813508628) (lf 1677910037)) (node (lf 69823216705591) (lf 1008926169741606940) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556769312) (lf 1080976072835170356) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244301) (lf 1022425977802244128) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 963882479503720524) (lf 6936714450018637217824) (lf 1351717)) (node (lf 1035945575395639430) (lf 117653515976734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273498665) (lf 7896125300132025040954) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522875) (lf 120958896332860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204807) (lf 3473789) (lf 7969741114352389636108) (lf 204807)) (node (lf 97318524477583) (lf 131956831461478) (lf 990893084231794726) (lf 97318524477583)) (node (lf 132506252353681) (lf 138546787041324) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175145137) (lf 1080987070501748826) (lf 16175145137) (lf 16175145137))) (node (node (lf 5435957261) (lf 9060679710) (lf 990895281644470286) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 98964099989532) (lf 1044956072580546622) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 7896044228741662457902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 1022420479036063758) (lf 2072827) (lf 2072827))) (node (node (lf 14563877013) (lf 1008905281503756340) (lf 7674566193072293806102) (lf 14563877013)) (node (lf 12819308721) (lf 1144039658134208540) (lf 12819308721) (lf 12819308721)) (node (lf 15101272273) (lf 1080990366486544436) (lf 15101272273) (lf 15101272273)) (node (lf 3227927) (lf 1022435873675477028) (lf 3227927) (lf 3227927))) (node (node (lf 56628540203047) (lf 117656804573262) (lf 7010591498306157215776) (lf 56628540203047)) (node (lf 14027399365) (lf 1008918473160097822) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110232232) (lf 8412724206189379584058) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3293511) (lf 1022435875822960708) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286727) (lf 3277145) (lf 5903597691702104670220) (lf 286727)) (node (lf 7046832169) (lf 1026938371845161046) (lf 999907979665391648) (lf 7046832169)) (node (lf 44535388872717) (lf 1035951066443415582) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 8265105227498765598796) (lf 1859755) (lf 1859755))) (node (node (lf 1384601) (lf 3624108037) (lf 990896381021896716) (lf 1384601)) (node (lf 11879702697) (lf 139646433427463) (lf 990896383437815856) (lf 11879702697)) (node (lf 14564352197) (lf 131955757334572) (lf 14564352197) (lf 14564352197)) (node (lf 2056419) (lf 1144037459111116896) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 125353386082348) (lf 999881590580625428) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 1026922976333217820) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967087323) (lf 9298140893534214635566) (lf 14967087323) (lf 14967087323)) (node (lf 17114718431) (lf 1022435872601735188) (lf 17114718431) (lf 17114718431))) (node (node (lf 34636831121431) (lf 125353251864630) (lf 999895884366217238) (lf 34636831121431)) (node (lf 8338874188302428700867) (lf 126450682658846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 119852807864374) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 1022425978875985968) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3424613) (lf 999880490532110348) (lf 1597575)) (node (lf 3959808043) (lf 1135026961791287386) (lf 7969786163542802956324) (lf 3959808043)) (node (lf 130306960629901) (lf 139646433427486) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 1008923970718318670) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217674763) (lf 16106356743) (lf 6936651389728249266190) (lf 42334217674763)) (node (lf 12550824083) (lf 102258474057756) (lf 999913478834225208) (lf 12550824083)) (node (lf 1098999269854691476) (lf 1144039658134208556) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007269) (lf 1144052859924365436) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 95666571755566) (lf 6936804515414115024916) (lf 1237015)) (node (lf 68723570810925) (lf 125351037091868) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862875) (lf 1144009971320422446) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260675) (lf 138003474464790) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164884619280) (lf 1026922978548154426) (lf 990900779739562006) (lf 10625756950164884619280)) (node (lf 56630687899719) (lf 1135002771930857502) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 1144039658134208566) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424567) (lf 124809469427768) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3506547) (lf 6789140486433576091660) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 131956697243748) (lf 999903581887250468) (lf 90673421238059478307602444)) (node (lf 53331750395977) (lf 131953475354668) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788341934) (lf 139654083887182) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81605370723237347941498886) (lf 98965106622494) (lf 6936723447322287325198) (lf 81605370723237347941498886)) (node (lf 103915996881045) (lf 95665565057052) (lf 122060556173372) (lf 103915996881045)) (node (lf 119311441649815) (lf 9371756733043346669614) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 1022435872064864268) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 1135002772669693998) (lf 990910675210141716) (lf 2214797333)) (node (lf 34638307647519) (lf 119854821228572) (lf 34638307647519) (lf 34638307647519)) (node (lf 123710025212065) (lf 1135006070466002996) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211535) (lf 138003474546720) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 1026932874152804428) (lf 6494001599448057430048) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 8053506078) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 918836586618650682) (lf 66527500738601) (lf 66527500738601)) (node (lf 3350935) (lf 124809469460540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335889) (lf 3383707) (lf 7674638245168773726220) (lf 335889)) (node (lf 131403519221903) (lf 1135033558861054054) (lf 999902482509824038) (lf 131403519221903)) (node (lf 1080987069898653840) (lf 1008908577555300396) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974965) (lf 1080990369036681306) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 95666437472300) (lf 999903580410855438) (lf 9731956877)) (node (lf 1515577) (lf 112155286749212) (lf 990906280519008326) (lf 1515577)) (node (lf 66526963769369) (lf 1080966176827719726) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 1022431474152505358) (lf 2072701) (lf 2072701))) (node (node (lf 14698373267) (lf 98964099989509) (lf 8560009908611962896406) (lf 14698373267)) (node (lf 1564849) (lf 1144040757645852700) (lf 1564849) (lf 1564849)) (node (lf 8302034753247350751392) (lf 1135039059573309492) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473693) (lf 1022413883576811558) (lf 3473693) (lf 3473693))) (node (node (lf 88859811120685952419553286) (lf 125353251864654) (lf 7674692299359418548256) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 1144026463994478622) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 9298167921729048674362) (lf 892971) (lf 892971)) (node (lf 3457357) (lf 1022431477910601798) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 6936615359831718608908) (lf 548875)) (node (lf 12416524455) (lf 117656670634070) (lf 999913477223612448) (lf 12416524455)) (node (lf 114912724082885) (lf 1144037459110920222) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023323630321834) (lf 9371909871923351961676) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1138699) (lf 5234720773) (lf 990906276626694156) (lf 1138699)) (node (lf 16174686353) (lf 2953035804) (lf 990910677089189936) (lf 16174686353)) (node (lf 14832836805) (lf 131956025802796) (lf 14832836805) (lf 14832836805)) (node (lf 1728691) (lf 131956697137252) (lf 1728691) (lf 1728691))) (node (node (lf 1466515) (lf 16107216940) (lf 6789122476433113088020) (lf 1466515)) (node (lf 12819325107) (lf 1135009369000722460) (lf 12819325107) (lf 12819325107)) (node (lf 14967070923) (lf 1008901982096457774) (lf 14967070923) (lf 14967070923)) (node (lf 9408965512754617893054) (lf 1022405086409916438) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288063580436160534) (lf 138546787041285) (lf 7969822184643240591382) (lf 1288063580436160534)) (node (lf 11953832472922519257092) (lf 139646432804894) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8707908163813707907236) (lf 131955757334582) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 1022435874480783408) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3424615) (lf 6936651388628737638412) (lf 1335443)) (node (lf 12550758563) (lf 1026943869403299936) (lf 6936804524210208047140) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 837765192095219756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 117655797940302) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 9060679708) (lf 990874390923231246) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 119852807585820) (lf 1044956072177893432) (lf 31339638464533)) (node (lf 1761367) (lf 16107110444) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 1022398488668962828) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517438318590189256710) (lf 95666437734446) (lf 999900282278576148) (lf 84023517438318590189256710)) (node (lf 12685107381) (lf 138546787237916) (lf 12685107381) (lf 12685107381)) (node (lf 123160269373654) (lf 1135006070465806388) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178761) (lf 1022407286104293408) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 102263507845178) (lf 990906277297782806) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1008905279020367902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 1144040757645852726) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227961) (lf 882808887701962812) (lf 3227961) (lf 3227961)))) (node (node (node (lf 319495) (lf 3424633) (lf 7305649320498383061004) (lf 319495)) (node (lf 34637904994319) (lf 125352379449351) (lf 6789194543922755797030) (lf 34637904994319)) (node (lf 12396644407632502259728) (lf 102258474139692) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507191877809) (lf 1008923972329013334) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 95667109314694) (lf 117656804573214) (lf 6936768483318561112078) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 837768490630152220) (lf 990900782423916606) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 1008901980485500974) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872496543863466164312) (lf 1044959917515800588) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972959257) (lf 1144009971924451374) (lf 6051252714582900473878) (lf 5972959257)) (node (lf 11732412989545260630046) (lf 1035951066443415580) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321425) (lf 1080983769416679476) (lf 15101321425) (lf 15101321425)) (node (lf 3178773) (lf 1022408385884373028) (lf 3178773) (lf 3178773))) (node (node (lf 125906229436579) (lf 131955086163975) (lf 999890387479085088) (lf 125906229436579)) (node (lf 7047028805) (lf 981886979388424222) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659657) (lf 1035930175722340410) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227973) (lf 1022425979815510078) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 6936804511016068513804) (lf 79791760605869320014184452)) (node (lf 7010555477762724118670) (lf 1144040757645852679) (lf 999903582021468198) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 102262634922028) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1080989269927690336) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 3624239109) (lf 7969930266636251168782) (lf 10805715085)) (node (lf 11511308765289750364184) (lf 123151745204252) (lf 999917877820325958) (lf 11511308765289750364184)) (node (lf 12691900407449987383320) (lf 7896125293534955274286) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1711436586065690684) (lf 1044959917650018318) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14631256210) (lf 1135006071070359604) (lf 999889287296352278) (lf 14631256210)) (node (lf 1548465) (lf 138546787581980) (lf 1548465) (lf 1548465)) (node (lf 811043) (lf 9372080995515052818484) (lf 811043) (lf 811043)) (node (lf 3408159) (lf 1022421580158320678) (lf 3408159) (lf 3408159))) (node (node (lf 1035920284480454790) (lf 16107216974) (lf 7231979448788838760480) (lf 1035920284480454790)) (node (lf 5302231115) (lf 16106766366) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 1080990366889197626) (lf 909355) (lf 909355)) (node (lf 3490127) (lf 1044959921408114758) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 999877191997177868) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1008926172224684122) (lf 8560262115688654241824) (lf 15637749925)) (node (lf 121510062301381) (lf 1144039658134208542) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 9371954907919625748556) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476770955) (lf 123151744991237) (lf 1044956069225103372) (lf 11476770955)) (node (lf 3959857203) (lf 123151745007644) (lf 990895284463042616) (lf 3959857203)) (node (lf 14564237461) (lf 131956428505132) (lf 14564237461) (lf 14564237461)) (node (lf 8121131109) (lf 9372081021903331885156) (lf 8121131109) (lf 8121131109))) (node (node (lf 83417800140907063963435012) (lf 138547391594540) (lf 999887088138846228) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 1026932871938015260) (lf 1548349) (lf 1548349)) (node (lf 14832853197) (lf 9298185929530488422446) (lf 14832853197) (lf 14832853197)) (node (lf 16980517089) (lf 1022418280549646358) (lf 16980517089) (lf 16980517089))) (node (node (lf 18144022470681) (lf 139646903238710) (lf 7010609507207108591638) (lf 18144022470681)) (node (lf 13758931139) (lf 918829986595848222) (lf 13758931139) (lf 13758931139)) (node (lf 57731273252903) (lf 131956428505142) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 846777891659677752) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3342697) (lf 8559964867118130970636) (lf 1089541)) (node (lf 33538393350181) (lf 131956428824672) (lf 990893084097576996) (lf 33538393350181)) (node (lf 44535523106831) (lf 1135002771930857516) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 123153356161102) (lf 8523735087) (lf 8523735087))) (node (node (lf 918813498284261508) (lf 138547525812252) (lf 6936696425724523053070) (lf 918813498284261508)) (node (lf 93091568025198314593337364) (lf 16106487836) (lf 990896384243122236) (lf 93091568025198314593337364)) (node (lf 12618104419557713690646) (lf 139646433427500) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8523800679) (lf 1022408384273760268) (lf 8523800679) (lf 8523800679))) (node (node (lf 963853893275631750) (lf 1008901983103090734) (lf 990895282047123476) (lf 963853893275631750)) (node (lf 138551150198964) (lf 1035945568885194780) (lf 138551150198964) (lf 138551150198964)) (node (lf 139652943790294) (lf 837768494790950964) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293449) (lf 846764697520144416) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1144016568860000314) (lf 122060555862038) (lf 11476983971)) (node (lf 963880284776317062) (lf 1144013269854748702) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870067985174806694) (lf 138546787582006) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 936852083230507068) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3375485) (lf 999889286625263628) (lf 1368199)) (node (lf 91277957943850287122169870) (lf 1144039658604183652) (lf 8560081975002093977638) (lf 91277957943850287122169870)) (node (lf 132506252353741) (lf 123151745204268) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177937) (lf 131955757613142) (lf 16175177937) (lf 16175177937))) (node (node (lf 3288473615) (lf 16107216926) (lf 999895883829346318) (lf 3288473615)) (node (lf 34638441930775) (lf 1008905279020367900) (lf 8560226103384309628990) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 1135002771930923054) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024123) (lf 1022408384407977998) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 918833289090400308) (lf 6936696430122569564182) (lf 12416393367)) (node (lf 140200551866543) (lf 1144037459110920220) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305049) (lf 9298167918430513791028) (lf 15101305049) (lf 15101305049)) (node (lf 3293461) (lf 1022420480512458788) (lf 3293461) (lf 3293461))) (node (node (lf 1026919682161262724) (lf 1135019265344110668) (lf 7674638256163890004000) (lf 1026919682161262724)) (node (lf 13490512069) (lf 102262634922014) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 9371909862027747311674) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162439) (lf 124809469476926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646727) (lf 126452897726469) (lf 990893082486964236) (lf 1646727)) (node (lf 8781505959783715618958) (lf 138554572316796) (lf 1044956070969933862) (lf 8781505959783715618958)) (node (lf 1794259) (lf 1026932871938015276) (lf 1794259) (lf 1794259)) (node (lf 111830139851395718072385586) (lf 1080990369439334496) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027071633) (lf 112155286667271) (lf 999917874062229518) (lf 14027071633)) (node (lf 12416622761) (lf 8053506076) (lf 990910679236673616) (lf 12416622761)) (node (lf 15101272265) (lf 1008901980485697582) (lf 15101272265) (lf 15101272265)) (node (lf 9335178535360133824700) (lf 1022408384810631188) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18143888187405) (lf 1144013269854748679) (lf 7305658333195195957270) (lf 18143888187405)) (node (lf 1515681) (lf 98959536521246) (lf 1515681) (lf 1515681)) (node (lf 1859747) (lf 102262634922038) (lf 1859747) (lf 1859747)) (node (lf 3211553) (lf 1022435873809694758) (lf 3211553) (lf 3211553))) (node (node (lf 2751782949) (lf 138547391594574) (lf 990896382364074016) (lf 2751782949)) (node (lf 13758980291) (lf 131955757334558) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 131953878564922) (lf 1958125) (lf 1958125)) (node (lf 3342673) (lf 1044959922079203408) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 127558584336488) (lf 548869)) (node (lf 3825541157) (lf 1008923973201428566) (lf 990899680899006496) (lf 3825541157)) (node (lf 981896882577490058) (lf 1135026961187029022) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958091) (lf 9372080998813587701818) (lf 1958091) (lf 1958091))) (node (node (lf 1253521) (lf 98964972404764) (lf 990895281510252556) (lf 1253521)) (node (lf 11215841098488869093392) (lf 138547525812344) (lf 7969840213335401267248) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 138546787237932) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 1135039062526099552) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 123154362794028) (lf 6789077440436839301140) (lf 10134659219)) (node (lf 11585104751533025091634) (lf 963872580610506780) (lf 122060556402776) (lf 11585104751533025091634)) (node (lf 190223699632210) (lf 8265105211006091182126) (lf 190223699632210) (lf 190223699632210)) (node (lf 1720444884832075838) (lf 1022424877485293588) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1279055281669775372) (lf 9060335670) (lf 8560036930209727168534) (lf 1279055281669775372)) (node (lf 13624713411) (lf 119852807585822) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 131955086164022) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 1022420481317765168) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138823) (lf 3514795) (lf 7231790286609372577804) (lf 1138823)) (node (lf 1400875) (lf 131956025802759) (lf 6789194542823244169252) (lf 1400875)) (node (lf 130306155323533) (lf 138554572242974) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980517101) (lf 1144046260438679628) (lf 16980517101) (lf 16980517101))) (node (node (lf 1400971) (lf 125353386082332) (lf 5903633721598635327502) (lf 1400971)) (node (lf 12148170915) (lf 95660598984732) (lf 990900782021263416) (lf 12148170915)) (node (lf 16443285653) (lf 131956696973356) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 9372081023002843512934) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147925139) (lf 139647037456428) (lf 7674638249566820237332) (lf 12147925139)) (node (lf 68723570860077) (lf 117653516173340) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353229) (lf 1135039059170656302) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 1022431474689376278) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777233) (lf 963872583764852794) (lf 999903580947726358) (lf 53328528777233)) (node (lf 15369609413) (lf 1035923578652311582) (lf 15369609413) (lf 15369609413)) (node (lf 135805726957799) (lf 131956696973366) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309873) (lf 1022431476971077688) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3285391) (lf 7674566187574735667212) (lf 1155205)) (node (lf 90671650296583557193433100) (lf 1144037459580928096) (lf 990895283120865316) (lf 90671650296583557193433100)) (node (lf 1712209) (lf 963869282075574316) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 126451891093582) (lf 17114718439) (lf 17114718439))) (node (node (lf 43433863667727) (lf 9060057118) (lf 6493992582353198022670) (lf 43433863667727)) (node (lf 99517816152213) (lf 95662746484764) (lf 999913479102660668) (lf 99517816152213)) (node (lf 135804653084887) (lf 1080962878292787246) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 1022424876948422668) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797335) (lf 95666438078510) (lf 8560145015501272629268) (lf 2214797335)) (node (lf 34638576082975) (lf 1026940568519524380) (lf 34638576082975) (lf 34638576082975)) (node (lf 193520556703776) (lf 918833288083767348) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260685) (lf 1022431475360464928) (lf 3260685) (lf 3260685))) (node (node (lf 29140078338083) (lf 981896877879017548) (lf 7010501426313609642016) (lf 29140078338083)) (node (lf 1646665) (lf 119852807667742) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 8265060181606887161914) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309885) (lf 124809335242812) (lf 3309885) (lf 3309885)))) (node (node (node (lf 335879) (lf 3506557) (lf 990883186882166796) (lf 335879)) (node (lf 131403519221927) (lf 126451891093509) (lf 8560118003799113007142) (lf 131403519221927)) (node (lf 1080987069898653896) (lf 139646432886828) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132506789224625) (lf 1008926171352268890) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288604689) (lf 138547525812254) (lf 999902480899211278) (lf 3288604689)) (node (lf 93696104730989123407855638) (lf 1135006070465789980) (lf 1044957172092174398) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 8043618181331607306286) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1022421578547707918) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 1008905281637974068) (lf 7969714098252183502870) (lf 12416458905)) (node (lf 12819308705) (lf 131956831207452) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 1035926878395613236) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 124809335046180) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 119855693643854) (lf 7969822190140798730272) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 131955086163998) (lf 14564270277) (lf 14564270277)) (node (lf 1080992018976014504) (lf 8486511182484352008250) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342663) (lf 124809335308356) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 3293529) (lf 6051171644292049518604) (lf 548871)) (node (lf 7046897705) (lf 1035945571099918422) (lf 8560181050895361425440) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 131956428505118) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056395) (lf 1080981572004003916) (lf 2056395) (lf 2056395))) (node (node (lf 1646745) (lf 9060139036) (lf 999903580276637708) (lf 1646745)) (node (lf 11879702673) (lf 139647037456504) (lf 999903582692556848) (lf 11879702673)) (node (lf 14564352149) (lf 1135024762163740716) (lf 14564352149) (lf 14564352149)) (node (lf 2056403) (lf 9372081019704308629600) (lf 2056403) (lf 2056403))) (node (node (lf 1237139) (lf 126450682658821) (lf 8559964871516177481748) (lf 1237139)) (node (lf 12819341499) (lf 1035930175722176540) (lf 12819341499) (lf 12819341499)) (node (lf 14832853203) (lf 8412724199592309817390) (lf 14832853203) (lf 14832853203)) (node (lf 17114718399) (lf 124809334915092) (lf 17114718399) (lf 17114718399))) (node (node (lf 34636831121423) (lf 16107216950) (lf 6936804516513626652694) (lf 34636831121423)) (node (lf 1613893) (lf 16106487838) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 125351037091894) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211559) (lf 936845486160740400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3457381) (lf 5903633720499123699724) (lf 1204363)) (node (lf 11745452195) (lf 1144034161046044762) (lf 990888686051000356) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 1144052852273938462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 1026938369496236110) (lf 16980484301) (lf 16980484301))) (node (node (lf 24740957921293) (lf 16107233308) (lf 7010438366023221690382) (lf 24740957921293)) (node (lf 1482805) (lf 112155286667292) (lf 990910677626060856) (lf 1482805)) (node (lf 1098997070428668052) (lf 131956831207468) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443547829) (lf 1144052852273938552) (lf 16443547829) (lf 16443547829))) (node (node (lf 47832446984211) (lf 837765197128482862) (lf 7010591491709087449108) (lf 47832446984211)) (node (lf 68723570810909) (lf 126450682937372) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 9372080992216517935150) (lf 140202833862871) (lf 140202833862871)) (node (lf 3416479) (lf 124809469149206) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164750401552) (lf 1035930177802911802) (lf 999907978994302998) (lf 10625756950164750401552)) (node (lf 56630687948871) (lf 1144009971319816222) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 131956831207478) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473719) (lf 1044959920468590648) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3252619) (lf 6936714439023520940044) (lf 1105927)) (node (lf 1433647) (lf 131956697260132) (lf 8560145024297365651492) (lf 1433647)) (node (lf 53331750395921) (lf 98964099989548) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194345) (lf 1144052852273938510) (lf 16175194345) (lf 16175194345))) (node (node (lf 783705509597364358) (lf 9060139038) (lf 7305658328797149446158) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 1135002771930857500) (lf 1044956072446328892) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 837765192095285294) (lf 135804250415255) (lf 135804250415255)) (node (lf 139654554501334) (lf 124809334849548) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 3825410069) (lf 1144009971319816197) (lf 999917874464882708) (lf 3825410069)) (node (lf 69823216672815) (lf 1135026961187029020) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179345) (lf 1080981570393391156) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244303) (lf 124809469231136) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 1026932871938015239) (lf 6789149504627947126816) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 138546787041310) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 9298077849736501100602) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 1044938474623098940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3408255) (lf 7969786150348663422988) (lf 598033)) (node (lf 96218744414351) (lf 1135033558995271782) (lf 8560136018197622521894) (lf 96218744414351)) (node (lf 1080987069898621072) (lf 1026922976333217836) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 958563) (lf 131956026048602) (lf 958563) (lf 958563))) (node (node (lf 10805715087) (lf 95666571690028) (lf 8560145012202737745934) (lf 10805715087)) (node (lf 66524279136309) (lf 5234933788) (lf 999913479773749318) (lf 66524279136309)) (node (lf 12691792317210438467608) (lf 837765196256067630) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711436586065756268) (lf 1022435872199081998) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698373259) (lf 98964972961844) (lf 6789140491931134230550) (lf 14698373259)) (node (lf 1564833) (lf 16107110428) (lf 1564833) (lf 1564833)) (node (lf 827491) (lf 1144046258828066868) (lf 827491) (lf 827491)) (node (lf 3490077) (lf 1022418281623388198) (lf 3490077) (lf 3490077))) (node (node (lf 127005338443943) (lf 125353386082382) (lf 7969840204539308245024) (lf 127005338443943)) (node (lf 15638143177) (lf 117653516173342) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 9371954898024021098554) (lf 909411) (lf 909411)) (node (lf 3490125) (lf 1022435875957178438) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 7010402336126691033100) (lf 286739)) (node (lf 15637749927) (lf 117656804851798) (lf 8560226086891635212320) (lf 15637749927)) (node (lf 121510062301387) (lf 131956696973342) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941613) (lf 1080983771027292236) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 9060335644) (lf 999913475881435148) (lf 1006739467)) (node (lf 1080961229026295952) (lf 3624124444) (lf 122060556075056) (lf 1080961229026295952)) (node (lf 16443482329) (lf 1135026961187029036) (lf 16443482329) (lf 16443482329)) (node (lf 9224480056518695862450) (lf 1135039062794535012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1728659) (lf 16106487815) (lf 6936696429023057936404) (lf 1728659)) (node (lf 12819325099) (lf 1144016568389681180) (lf 12819325099) (lf 12819325099)) (node (lf 9224371956933029675210) (lf 9298167915131978907694) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089213) (lf 1022407285433204758) (lf 2089213) (lf 2089213))) (node (node (lf 1288063580436160526) (lf 138547391594550) (lf 990893083158052886) (lf 1288063580436160526)) (node (lf 11953940559313576148996) (lf 810743593928343582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003056068993060733092) (lf 117655797940278) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326247) (lf 124809335144496) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3457383) (lf 7969669056758351577100) (lf 1597587)) (node (lf 12550758539) (lf 1035951068523839584) (lf 7010591500505180471332) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1008901980485435436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 1135024762163740750) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017446539126980612) (lf 138546786828293) (lf 999881590177972238) (lf 81000834017446539126980612)) (node (lf 33538661720085) (lf 123151745122332) (lf 7231979464182001549372) (lf 33538661720085)) (node (lf 48934106488855) (lf 138554572242988) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 1022399588180606988) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 981880385204600878) (lf 7010609506107596963860) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 139646433083420) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621479638) (lf 1144013269854765108) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211529) (lf 1022408385615937568) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 102263642062906) (lf 999913476552523798) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 131953475354654) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 16107110454) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 1022424880169648188) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3449251) (lf 7674584201973245181964) (lf 581639)) (node (lf 61026184060943) (lf 1135032459349426276) (lf 6936768496512700645414) (lf 61026184060943)) (node (lf 12396644407632368042000) (lf 112155286749228) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175177961) (lf 9298167937122211463254) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187857) (lf 123154362794014) (lf 7010555459613533536270) (lf 1187857)) (node (lf 9002857884217955877012) (lf 918833285130780700) (lf 999907981678657598) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 1026916379263418414) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164280) (lf 1022398488803180558) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5973155865) (lf 98964972421172) (lf 6125039690877872898070) (lf 5973155865)) (node (lf 12819325103) (lf 131956428505116) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 981883682867068980) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195157) (lf 1022413883442593828) (lf 3195157) (lf 3195157))) (node (node (lf 810740302977712260) (lf 131955086647372) (lf 6789194540624220913696) (lf 810740302977712260)) (node (lf 5973352521) (lf 1008908577555300382) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404873) (lf 131953878220858) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260741) (lf 1022431477373730878) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187975) (lf 3539327) (lf 7231952416195958210572) (lf 1187975)) (node (lf 8781505959783715651750) (lf 1144040758250029158) (lf 990906278371524646) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 1135009369000722476) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 1026943868396666976) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 8925921324) (lf 990906276760911886) (lf 11879456909)) (node (lf 94300641405253634983526424) (lf 125351036895260) (lf 8560262136579375169606) (lf 94300641405253634983526424)) (node (lf 15101272279) (lf 1080976072432517166) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 1022399588717477908) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14631256202) (lf 1135006071204577332) (lf 6789149499130388987926) (lf 14631256202)) (node (lf 1548449) (lf 139646433427484) (lf 1548449) (lf 1548449)) (node (lf 1876195) (lf 918836583665713206) (lf 1876195) (lf 1876195)) (node (lf 3490079) (lf 1022424878693253158) (lf 3490079) (lf 3490079))) (node (node (lf 1035923583082487942) (lf 16106766343) (lf 7305766425083811184672) (lf 1035923583082487942)) (node (lf 6107537483) (lf 8053702686) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 1035930176930496570) (lf 811083) (lf 811083)) (node (lf 3178833) (lf 1022435876628267088) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 5903624713299868942348) (lf 1138821)) (node (lf 12416589993) (lf 1026940570734198874) (lf 122060555943968) (lf 12416589993)) (node (lf 130306155323589) (lf 131956831207454) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 1080989268585513036) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 123151744991239) (lf 6124985643284297842702) (lf 13624254603)) (node (lf 3557187619) (lf 16106373148) (lf 999902483717783608) (lf 3557187619)) (node (lf 16443449493) (lf 123153356161068) (lf 16443449493) (lf 16443449493)) (node (lf 8121131061) (lf 131956831354982) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182728842672787832836) (lf 138546786959367) (lf 7010501419716539875348) (lf 10182728842672787832836)) (node (lf 33539064504365) (lf 131955086163996) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353243) (lf 9371972905825460846638) (lf 16980353243) (lf 16980353243)) (node (lf 2072817) (lf 846759199962005526) (lf 2072817) (lf 2072817))) (node (node (lf 53328528793629) (lf 139646432886791) (lf 990895282181341206) (lf 53328528793629)) (node (lf 125907840311491) (lf 95662746484766) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 123153356161078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178801) (lf 1022420481854636088) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106501) (lf 3359083) (lf 6051252709085342334988) (lf 106501)) (node (lf 26941055082509) (lf 123154228772960) (lf 8560118002699601379364) (lf 26941055082509)) (node (lf 12322920481182758551622) (lf 1144009971319816236) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 1135030259721961550) (lf 7449731119) (lf 7449731119))) (node (node (lf 112159649513604) (lf 139646432673797) (lf 7010483402019495477262) (lf 112159649513604)) (node (lf 93091568025198314593222676) (lf 8053424156) (lf 999903583497863228) (lf 93091568025198314593222676)) (node (lf 12618104419007622332438) (lf 1144052852273938476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 1022413881831981068) (lf 8523800663) (lf 8523800663))) (node (node (lf 117657945956486) (lf 1026916381478387758) (lf 999902481301864468) (lf 117657945956486)) (node (lf 1564735) (lf 131955757334556) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 9297996781644673400884) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 1022420480244023328) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 112159112151116) (lf 1044956069896192022) (lf 12013854883)) (node (lf 1035937878814244998) (lf 102258474139678) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 139646433427510) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 1022431477239513148) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3391869) (lf 6936723446222775697420) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 1144039658134208519) (lf 6936804525309719674918) (lf 91277957943849737030778894)) (node (lf 123709085556881) (lf 125351036895276) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177905) (lf 1135039061855010902) (lf 16175177905) (lf 16175177905))) (node (node (lf 5435957263) (lf 16106373127) (lf 999900281875922958) (lf 5435957263)) (node (lf 31339772698647) (lf 1026919677798285340) (lf 990910678028714046) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1144009971319881774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040507) (lf 1022413881966198798) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 98964972617780) (lf 7010483406417541988374) (lf 14563877015)) (node (lf 139650796044462) (lf 131956696973340) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101305041) (lf 1080989266974900276) (lf 15101305041) (lf 15101305041)) (node (lf 3326229) (lf 1022421580024102948) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682362613892) (lf 1144026464464650316) (lf 990888685782564896) (lf 1026919682362613892)) (node (lf 14027399367) (lf 1135009369000722462) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461608) (lf 8265123232001670463546) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3211591) (lf 1044959920871243838) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187973) (lf 16107233285) (lf 999900281741705228) (lf 1187973)) (node (lf 8781505959233624260750) (lf 138554572333180) (lf 7231952435987167510576) (lf 8781505959233624260750)) (node (lf 1728707) (lf 131955086164012) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 1035951067651424352) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 8926117932) (lf 122060555796494) (lf 14027202705)) (node (lf 12416622745) (lf 138546787041308) (lf 999917878491414608) (lf 12416622745)) (node (lf 15101272217) (lf 1035923578652573742) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 1022418280415428628) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477269) (lf 1144013270459334708) (lf 7674593214670058078230) (lf 33537319477269)) (node (lf 1450145) (lf 3624239134) (lf 1450145) (lf 1450145)) (node (lf 1876069) (lf 1135009369000722486) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 124809335062566) (lf 3244321) (lf 3244321))) (node (node (lf 3288670247) (lf 138547525812302) (lf 999903581618815008) (lf 3288670247)) (node (lf 14698520779) (lf 1135024762163740702) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 1135039059975962682) (lf 1941731) (lf 1941731)) (node (lf 3408215) (lf 124809335472216) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 127558584352872) (lf 90119)) (node (lf 7046766629) (lf 1008923973335646294) (lf 999906880153747488) (lf 7046766629)) (node (lf 1679437) (lf 1144034160575987742) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 131955086180428) (lf 1958059) (lf 1958059))) (node (node (lf 1384593) (lf 98959536390151) (lf 999902480764993548) (lf 1384593)) (node (lf 1369121227842846736) (lf 139646433427461) (lf 990895283926171696) (lf 1369121227842846736)) (node (lf 14698569923) (lf 1008923970718318636) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 1144046261780856928) (lf 2023635) (lf 2023635))) (node (node (lf 1220755) (lf 125353251864620) (lf 7969669061156398088212) (lf 1220755)) (node (lf 11585104751533025091626) (lf 981886979388424220) (lf 1044956074325377112) (lf 11585104751533025091626)) (node (lf 190223699632202) (lf 1080981569990737966) (lf 190223699632202) (lf 190223699632202)) (node (lf 14093884496544902529086) (lf 1022425976996937748) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1279055281468375052) (lf 119855693643830) (lf 7010555464011580047382) (lf 1279055281468375052)) (node (lf 13624729795) (lf 123151745122334) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 1135019264605519926) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 1022421580829409328) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3375461) (lf 7674512144379207122956) (lf 1204359)) (node (lf 3154485291) (lf 131956026171482) (lf 7010555471708161441828) (lf 3154485291)) (node (lf 130306960629957) (lf 139654083887134) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177933) (lf 1135019264605880396) (lf 16175177933) (lf 16175177933))) (node (node (lf 1663115) (lf 126450682527749) (lf 6124994650483552600078) (lf 1663115)) (node (lf 12148170899) (lf 98959536521244) (lf 999907981276004408) (lf 12148170899)) (node (lf 1098999269854691524) (lf 125352379449388) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072821) (lf 138554572243064) (lf 2072821) (lf 2072821))) (node (node (lf 12147957909) (lf 810743599364210734) (lf 990888684977258516) (lf 12147957909)) (node (lf 68723570860061) (lf 119852807864348) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520908) (lf 1144046258425413678) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195139) (lf 1022435872735952918) (lf 3195139) (lf 3195139))) (node (node (lf 10625473221738958618640) (lf 981886982274367546) (lf 990899680227917846) (lf 10625473221738958618640)) (node (lf 8412634141899923931268) (lf 131953072652318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777095) (lf 125352379449398) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 1022435875017654328) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3482023) (lf 990879888347234316) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 1144037459715145824) (lf 999902482375606308) (lf 90673421238059478307651620)) (node (lf 53331750412365) (lf 1008905279020367916) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 16107110478) (lf 16040911023) (lf 16040911023))) (node (node (lf 81604190059559036492267526) (lf 95660598870021) (lf 6936714440123032567822) (lf 81604190059559036492267526)) (node (lf 103916265447573) (lf 1008901980485435420) (lf 990910677894496316) (lf 103916265447573)) (node (lf 122610110881943) (lf 810743598491795502) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 1022425976460066828) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 1135002771930857477) (lf 990900779605344276) (lf 3825410071)) (node (lf 69823216705583) (lf 1035947767908483100) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401054597152) (lf 131953475567668) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293453) (lf 1022435873407041568) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 1008918475777507404) (lf 990882088712699936) (lf 55528894341157)) (node (lf 4899528773) (lf 123151745204254) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 8486421110491804434490) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162431) (lf 138003474776124) (lf 3162431) (lf 3162431)))) (node (node (node (lf 598023) (lf 3539325) (lf 6936768482219049484300) (lf 598023)) (node (lf 105015240155279) (lf 126451891093511) (lf 7010609516003201613862) (lf 105015240155279)) (node (lf 1008921229187940496) (lf 918836583665713196) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16174948529) (lf 9298167939321234718810) (lf 16174948529) (lf 16174948529))) (node (node (lf 5436088337) (lf 139646903238686) (lf 7674701296663068655630) (lf 5436088337)) (node (lf 93696104730989123407757334) (lf 1144013269854748700) (lf 7969885260326791331908) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 8264979110216524578862) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 1022424877082640398) (lf 2056411) (lf 2056411))) (node (node (lf 14563942553) (lf 1026919680013271092) (lf 990879889018322966) (lf 14563942553)) (node (lf 1564857) (lf 126451891093532) (lf 1564857) (lf 1564857)) (node (lf 15101272225) (lf 9371981916323250487348) (lf 15101272225) (lf 15101272225)) (node (lf 3293463) (lf 124809469263908) (lf 3293463) (lf 3293463))) (node (node (lf 88859811084653856798556166) (lf 123154228576334) (lf 990893083829141536) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 112158239719454) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 1080987068354265146) (lf 909421) (lf 909421)) (node (lf 3391821) (lf 124809469526084) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 6124958620587021942796) (lf 155659)) (node (lf 11342766245) (lf 131955757719638) (lf 7969930276531855818784) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 123153356161054) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056363) (lf 963882478497087564) (lf 2056363) (lf 2056363))) (node (node (lf 1646761) (lf 102263507337244) (lf 8560145011103226118156) (lf 1646761)) (node (lf 16174686383) (lf 1144052852743716988) (lf 990906279042613296) (lf 16174686383)) (node (lf 14832787605) (lf 1008926169741606956) (lf 14832787605) (lf 14832787605)) (node (lf 1859795) (lf 1080990369707769956) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 126452763508780) (lf 6051252713483388846100) (lf 12013723795)) (node (lf 12685107379) (lf 131953878056988) (lf 12685107379) (lf 12685107379)) (node (lf 14832853195) (lf 8486511175887282241582) (lf 14832853195) (lf 14832853195)) (node (lf 17114587327) (lf 124809469132820) (lf 17114587327) (lf 17114587327))) (node (node (lf 34636696838159) (lf 16107233334) (lf 7231952421693516349462) (lf 34636696838159)) (node (lf 55530505150531) (lf 8053424158) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229124) (lf 16106766390) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 1022431476434206768) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3359079) (lf 6051207673089068548108) (lf 1335435)) (node (lf 12550791339) (lf 1026943867054456837) (lf 999895885305741348) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 810743593928343596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399366860) (lf 1035945568885194830) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 42334217805837) (lf 8926461980) (lf 7305586271203111387150) (lf 42334217805837)) (node (lf 33538930286629) (lf 5234851868) (lf 999917876880801848) (lf 33538930286629)) (node (lf 1098999269451923604) (lf 1135033558256893996) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007221) (lf 138001326563388) (lf 2007221) (lf 2007221))) (node (node (lf 47832447049751) (lf 918829990421299246) (lf 7969822183543728963604) (lf 47832447049751)) (node (lf 68723570745373) (lf 16106766364) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699612375) (lf 131953475371060) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 138003608682518) (lf 3514795) (lf 3514795))) (node (node (lf 123156108083344) (lf 1035930177937129530) (lf 8560181045397803286550) (lf 123156108083344)) (node (lf 98530627489893313900199942) (lf 98959670804510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 126451891093558) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178809) (lf 855787289937690684) (lf 3178809) (lf 3178809)))) (node (node (node (lf 122887) (lf 3375481) (lf 7010501415318493364236) (lf 122887)) (node (lf 34637904994343) (lf 125352379449349) (lf 122060555976740) (lf 34637904994343)) (node (lf 101553310987325458780586000) (lf 1135006070465789996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194321) (lf 1080983771698380886) (lf 16175194321) (lf 16175194321))) (node (node (lf 79174434898054) (lf 112159246352414) (lf 990883187016384526) (lf 79174434898054)) (node (lf 9002857885867424759972) (lf 1144009971319816220) (lf 7674728344649111994430) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 918829986595913774) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528305946681) (lf 138003474382860) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5972893717) (lf 1144009971790233646) (lf 122060555845652) (lf 5972893717)) (node (lf 69823216672799) (lf 1144034160575987740) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321433) (lf 963869284357554228) (lf 15101321433) (lf 15101321433)) (node (lf 3293455) (lf 138003608764448) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414894044227608580) (lf 1035940073541779532) (lf 7010510433512864399392) (lf 88255274414894044227608580)) (node (lf 5436416069) (lf 139646432886814) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757233557544) (lf 9371864826031473524794) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3178821) (lf 1044959920737026108) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598041) (lf 3441023) (lf 990888684440387596) (lf 598041)) (node (lf 105015105872015) (lf 1144040757645852677) (lf 7674701309857208188966) (lf 105015105872015)) (node (lf 8855446076609772716176) (lf 1035930175722176556) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 1135039062123446362) (lf 958547) (lf 958547))) (node (node (lf 11879456911) (lf 98964972404780) (lf 990900779202691086) (lf 11879456911)) (node (lf 66524279136297) (lf 117653515976732) (lf 8560226107782356140102) (lf 66524279136297)) (node (lf 12691900403601495359512) (lf 9297996778346138517550) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050675347516) (lf 124809334865934) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12483444874) (lf 98964099989511) (lf 6936714444521079078934) (lf 12483444874)) (node (lf 12685090993) (lf 138554572242972) (lf 12685090993) (lf 12685090993)) (node (lf 843875) (lf 1135006070466347060) (lf 843875) (lf 843875)) (node (lf 3522845) (lf 846767996055027750) (lf 3522845) (lf 3522845))) (node (node (lf 783718705347707014) (lf 126452763508814) (lf 990895282852429856) (lf 783718705347707014)) (node (lf 8560262142083443769540) (lf 119852807864350) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1007727) (lf 1080989267377553466) (lf 1007727) (lf 1007727)) (node (lf 3359055) (lf 124809335324742) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 7674485122781442850828) (lf 548883)) (node (lf 11879653541) (lf 1135024762768031830) (lf 990910676015448096) (lf 11879653541)) (node (lf 114912724082829) (lf 125352379449374) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 1080987069562224716) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 117656804573212) (lf 990910674673270796) (lf 9597722763)) (node (lf 1466419) (lf 102258473943068) (lf 1044956071641022512) (lf 1466419)) (node (lf 14832836757) (lf 1026943867054456876) (lf 14832836757) (lf 14832836757)) (node (lf 2007157) (lf 1144046262049292388) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 16107233324) (lf 7969714097152671875092) (lf 1220629)) (node (lf 12550824107) (lf 963882476215304220) (lf 12550824107) (lf 12550824107)) (node (lf 15101305051) (lf 9371954891426951331886) (lf 15101305051) (lf 15101305051)) (node (lf 2089201) (lf 1022408384944848918) (lf 2089201) (lf 2089201))) (node (node (lf 1288063580368977934) (lf 138547525812278) (lf 999900282412793878) (lf 1288063580368977934)) (node (lf 11953940561512800755716) (lf 95661135872030) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074083391570215076) (lf 131956025802806) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 138003474677808) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3178857) (lf 990874390789013516) (lf 1597603)) (node (lf 837765199679471754) (lf 1035951068658057312) (lf 7231952429390097743908) (lf 837765199679471754)) (node (lf 8707854109071898083468) (lf 1026916379263352876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 131956025802830) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017453136398098436) (lf 138547391594524) (lf 6125039686479826386958) (lf 81000834017453136398098436)) (node (lf 64324987297813) (lf 125351036813340) (lf 7674701321951836094524) (lf 64324987297813)) (node (lf 12618104419557713788998) (lf 139654083887148) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 1022405085738827788) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 1008901980485435397) (lf 7674692292762348781588) (lf 84023517546408279848181766)) (node (lf 139100906021045) (lf 981902372551442460) (lf 139100906021045) (lf 139100906021045)) (node (lf 139653010940122) (lf 8264979113515059462196) (lf 139653010940122) (lf 139653010940122)) (node (lf 3227913) (lf 1022413883174158368) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1135009369605242938) (lf 990910675344359446) (lf 11476967587)) (node (lf 127008023060679) (lf 98964099989534) (lf 127008023060679) (lf 127008023060679)) (node (lf 8781695141208057757862) (lf 138554572242998) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309881) (lf 891816086956720188) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1171591) (lf 3187075) (lf 7969732107153134878732) (lf 1171591)) (node (lf 34637770711055) (lf 1135032459483644004) (lf 990888686185218086) (lf 34637770711055)) (node (lf 123709085556937) (lf 5234933804) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 1080989269256601686) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1140973581) (lf 125353386082334) (lf 7674638246268285353998) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 98961281417244) (lf 990906279982137406) (lf 9002857885867424645268)) (node (lf 135804653068439) (lf 131953072717870) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466033208) (lf 1022405085873045518) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893333) (lf 837768495663366196) (lf 6493974572352735019030) (lf 10268893333)) (node (lf 17114325179) (lf 123153356161052) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 1080987067951611956) (lf 15101321377) (lf 15101321377)) (node (lf 3227925) (lf 1022418281489170468) (lf 3227925) (lf 3227925))) (node (node (lf 1026913085091496068) (lf 112159112495180) (lf 6936768493214165762080) (lf 1026913085091496068)) (node (lf 7047094345) (lf 1035930175722176542) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388489) (lf 1135009369000886330) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 1022435875420307518) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253511) (lf 95666437472263) (lf 7674674273965792755724) (lf 1253511)) (node (lf 8781442908838841073806) (lf 16107217016) (lf 990910676418101286) (lf 8781442908838841073806)) (node (lf 6107586579) (lf 1144016568389681196) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 9298185957018279116896) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 102263507337260) (lf 999913476015652878) (lf 14026940557)) (node (lf 11511308765289750265880) (lf 126450682740764) (lf 122060556255302) (lf 11511308765289750265880)) (node (lf 14564384969) (lf 9371864819434403758126) (lf 14564384969) (lf 14564384969)) (node (lf 16980484317) (lf 1022405086275698708) (lf 16980484317) (lf 16980484317))) (node (node (lf 119859250872458) (lf 1144013269854748677) (lf 6936723451720333836310) (lf 119859250872458)) (node (lf 12416589985) (lf 1144052852273938460) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 1008908577555300406) (lf 1892579) (lf 1892579)) (node (lf 3522847) (lf 1022425978204897318) (lf 3522847) (lf 3522847))) (node (node (lf 1035923583015338118) (lf 8926462030) (lf 7674701306558673305632) (lf 1035923583015338118)) (node (lf 6107553867) (lf 138546787237918) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 9298194943326812946490) (lf 614443) (lf 614443)) (node (lf 3211601) (lf 124809335406672) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 6051198665889813790732) (lf 1204357)) (node (lf 15637815465) (lf 1035947769988956250) (lf 1044956070567280672) (lf 15637815465)) (node (lf 114912724033677) (lf 1135033558256893982) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 1080990368097157196) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171595) (lf 123154362794012) (lf 7010429358823966933006) (lf 1171595)) (node (lf 3557187603) (lf 8053309468) (lf 7674701319752812838968) (lf 3557187603)) (node (lf 16443482309) (lf 1135030259721961516) (lf 16443482309) (lf 16443482309)) (node (lf 8389566565) (lf 1135039062928752742) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836929063844724740) (lf 138547525812268) (lf 7010510426915794632724) (lf 10182836929063844724740)) (node (lf 33539064504349) (lf 112158239719452) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766861) (lf 1080990366083891246) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072801) (lf 1022420479572934678) (lf 2072801) (lf 2072801))) (node (node (lf 53328528793625) (lf 139647037456438) (lf 999902481436082198) (lf 53328528793625)) (node (lf 15369543875) (lf 981880382318559262) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 1135030259721961526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 1022421581366280248) (lf 3211569) (lf 3211569)))) (node (node (node (lf 172037) (lf 3391851) (lf 6493974566855176880140) (lf 172037)) (node (lf 33538393350157) (lf 123154362990688) (lf 7010609514903689986084) (lf 33538393350157)) (node (lf 12322920481182758551566) (lf 837768490630152236) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194343) (lf 131956696973390) (lf 16175194343) (lf 16175194343))) (node (node (lf 112159850864772) (lf 139646903238684) (lf 7674566188674247294990) (lf 112159850864772)) (node (lf 101716973740197) (lf 138546786959388) (lf 8560145037491505184828) (lf 101716973740197)) (node (lf 122610110882003) (lf 810743594062610478) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 1022418279878557708) (lf 8523800631) (lf 8523800631))) (node (node (lf 117657878806662) (lf 1035923580733145134) (lf 7674701299961603538964) (lf 117657878806662)) (node (lf 34638576148527) (lf 117655797940252) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 9371783757939645825076) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 1022421579755667488) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 112159246368844) (lf 1044957169407819798) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 112155286749214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 1144052852273938486) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 972880880249536572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 57349) (lf 3416479) (lf 7010510422517748121612) (lf 57349)) (node (lf 97318524510351) (lf 1144039658738401380) (lf 7010591501604692099110) (lf 97318524510351)) (node (lf 132505178579089) (lf 16106569772) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 1144046261109768278) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731789) (lf 16107233310) (lf 7010609502809062080526) (lf 2214731789)) (node (lf 34638307680279) (lf 1035926877187244060) (lf 999917877283455038) (lf 34638307680279)) (node (lf 9076770979996205891734) (lf 7527109347266800336942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007707) (lf 1022418280012775438) (lf 1007707) (lf 1007707))) (node (node (lf 10805780629) (lf 98965106835508) (lf 7231844335302459260950) (lf 10805780629)) (node (lf 12819341473) (lf 125352379449372) (lf 12819341473) (lf 12819341473)) (node (lf 123709890896033) (lf 1026919679140855860) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162391) (lf 1022424878559035428) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 1144026464598868044) (lf 999895885037305888) (lf 1368103)) (node (lf 14564270279) (lf 1144016568389681182) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 8486484160886587736122) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227975) (lf 1022425980218163268) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253509) (lf 9059942428) (lf 7010609501709550452748) (lf 1253509)) (node (lf 1450033) (lf 139654083944574) (lf 990893084902883376) (lf 1450033)) (node (lf 1728659) (lf 1135019264605519916) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 9298194964217533874272) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252850316) (lf 9060335660) (lf 1044956069359321102) (lf 7674638256168252850316)) (node (lf 101716906541208) (lf 139646432886812) (lf 122060556337232) (lf 101716906541208)) (node (lf 1008925627905540248) (lf 131953072914478) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141422) (lf 846758100450377748) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537319477261) (lf 102263507337270) (lf 7969741119849947774998) (lf 33537319477261)) (node (lf 855787295642878112) (lf 102258474057758) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 57731139018789) (lf 1144016568389681206) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 1044959919260631078) (lf 3277089) (lf 3277089))) (node (node (lf 3825541159) (lf 139646903238734) (lf 8560145022098342395936) (lf 3825541159)) (node (lf 13758980235) (lf 1008926169741606942) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1144046259230720058) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 124809469689944) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155655) (lf 3227993) (lf 5460875833932270125068) (lf 155655)) (node (lf 3825606697) (lf 1026938371710943318) (lf 990900780410650656) (lf 3825606697)) (node (lf 42336231399437) (lf 1026943867054456862) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859787) (lf 8043744298613848326220) (lf 1859787) (lf 1859787))) (node (node (lf 1646737) (lf 98965106622492) (lf 7674701295563557027852) (lf 1646737)) (node (lf 1369121227708629008) (lf 139646903238776) (lf 999902483180912688) (lf 1369121227708629008)) (node (lf 14832836819) (lf 1026938369496236076) (lf 14832836819) (lf 14832836819)) (node (lf 2023603) (lf 1135030259722158176) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 125351036813319) (lf 990874391325884436) (lf 12013707411)) (node (lf 11585104750433446281258) (lf 1008908577555300380) (lf 127558248792168) (lf 11585104750433446281258)) (node (lf 1558312547387064394) (lf 1080983769014026286) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114783967) (lf 1022431474555158548) (lf 17114783967) (lf 17114783967))) (node (node (lf 18144022421519) (lf 123154362794038) (lf 990888685111476246) (lf 18144022421519)) (node (lf 14161600707) (lf 125351036813342) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 1144026463994478646) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 1022424879364341808) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3391845) (lf 990873291277369356) (lf 1335431)) (node (lf 3959791659) (lf 119855693889626) (lf 7674638258362913259556) (lf 3959791659)) (node (lf 121509793800333) (lf 138546787581982) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 9372081008709192351820) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 126452897726492) (lf 6493929531958414721038) (lf 1155085)) (node (lf 12550824099) (lf 3624239132) (lf 990906279579484216) (lf 12550824099)) (node (lf 990910679371776148) (lf 1135032458745249836) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549813) (lf 139654083887224) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 95666437537838) (lf 999895884231999508) (lf 810731505810817156)) (node (lf 33538661785629) (lf 123151745400860) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195735) (lf 1135002771931463726) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227907) (lf 124809334931478) (lf 3227907) (lf 3227907))) (node (node (lf 87046200935750735069642768) (lf 1008908580172857402) (lf 999906879482658838) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 95665565057054) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 1135032458745249846) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473717) (lf 124809335210040) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1351813) (lf 3424627) (lf 999887087601975308) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 1035953267681312868) (lf 7674701308757696561188) (lf 90673421238057828838834188)) (node (lf 53331750412305) (lf 1026919677798285356) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718383) (lf 138554572243022) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370651179753903570950) (lf 98959536406535) (lf 7674584203072756809742) (lf 81605370651179753903570950)) (node (lf 101716973625493) (lf 131953072652316) (lf 999917877149237308) (lf 101716973625493)) (node (lf 135804250415303) (lf 9297969756748374245422) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 1022431474018287628) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 1135002772535476270) (lf 990906277163565076) (lf 5972893719)) (node (lf 69823216705567) (lf 131956025802780) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321437) (lf 98964100202548) (lf 15101321437) (lf 15101321437)) (node (lf 3162383) (lf 124809335013408) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 1026932871938015237) (lf 999889287967440928) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 16106569758) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 1080976073237823546) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309887) (lf 122058407960636) (lf 3309887) (lf 3309887)))) (node (node (node (lf 204817) (lf 3359103) (lf 7010555458514021908492) (lf 204817)) (node (lf 131404458762415) (lf 1135033558256893957) (lf 990895283255083046) (lf 131404458762415)) (node (lf 1080978823225868432) (lf 102259816349740) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8892402629997261095088) (lf 1080989269525037146) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219409) (lf 139647037456414) (lf 990896381156114446) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 102258474139676) (lf 122060556238916) (lf 93696104730988573316399126)) (node (lf 66526963769417) (lf 8412553062806469427246) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056379) (lf 1022425976594284558) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 131953476018228) (lf 999887088273063958) (lf 14564139161)) (node (lf 12819243169) (lf 1135033558256893980) (lf 12819243169) (lf 12819243169)) (node (lf 15101206689) (lf 131953475911732) (lf 15101206689) (lf 15101206689)) (node (lf 3326231) (lf 1044959919126413348) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120682653817520134) (lf 123154362794062) (lf 999900283083882528) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 1135019264605519902) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 1008908579166224442) (lf 893003) (lf 893003)) (node (lf 3440973) (lf 1044959921273897028) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 6493893502061884063756) (lf 286731)) (node (lf 11879653543) (lf 131955757736022) (lf 990906277968871456) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 1135030259721961502) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1663147) (lf 9298122895628379537484) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 112159246352412) (lf 990900779068473356) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 1144052852877934716) (lf 999913478297354288) (lf 16174686377)) (node (lf 14161584277) (lf 1026940568519524396) (lf 14161584277) (lf 14161584277)) (node (lf 1859763) (lf 9371981942711529554020) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 126450682658823) (lf 6493974571253223391252) (lf 14161207443)) (node (lf 12685107371) (lf 102262634922012) (lf 12685107371) (lf 12685107371)) (node (lf 14967070931) (lf 1080987067548958766) (lf 14967070931) (lf 14967070931)) (node (lf 140204310257855) (lf 1044959918052671508) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1288047087694561294) (lf 8926462006) (lf 7674674279463350894614) (lf 1288047087694561294)) (node (lf 55530505183301) (lf 138546786959390) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 138546787237942) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 936845487771353136) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3408231) (lf 6789077436038792790028) (lf 1597579)) (node (lf 11745452171) (lf 1026943867054456839) (lf 8560081973902582349860) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 95661135872044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 131955757334606) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 8053293063) (lf 7674521152677973508110) (lf 80999653353768227677749252)) (node (lf 33538930286613) (lf 117653515894812) (lf 122060556140600) (lf 33538930286613)) (node (lf 1098999269854576788) (lf 1144040757645852716) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 1022395190134030348) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 95662746484741) (lf 990893083023835156) (lf 84022336846697872777953286)) (node (lf 11658617006051033448476) (lf 8053702684) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1144037465621479638) (lf 98964100005940) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3383707) (lf 1044959918186889238) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 131953878671418) (lf 7969930271034297679894) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 98961281417246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1135033558256894006) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211577) (lf 1022421581634715708) (lf 3211577) (lf 3211577)))) (node (node (node (lf 188423) (lf 3408249) (lf 7231862344203410636812) (lf 188423)) (node (lf 26941189316623) (lf 125353252028516) (lf 1044956070835716132) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 1144013269854748716) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175194289) (lf 1080987070233313366) (lf 16175194289) (lf 16175194289))) (node (node (lf 95667176464518) (lf 9060335646) (lf 999890386271125518) (lf 95667176464518)) (node (lf 9002857885867424759956) (lf 98959670804508) (lf 999906882167013438) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 981880382318624814) (lf 122609976631447) (lf 122609976631447)) (node (lf 66527500640313) (lf 124809469067276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825475609) (lf 1144009971319816199) (lf 1044956069761974292) (lf 3825475609)) (node (lf 69823216607263) (lf 1026943867054456860) (lf 69823216607263) (lf 69823216607263)) (node (lf 123710025179297) (lf 9298122882434240004148) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326223) (lf 1044959918857977888) (lf 3326223) (lf 3326223))) (node (node (lf 99517145063587) (lf 131955086630988) (lf 990883188224344096) (lf 99517145063587)) (node (lf 5973286981) (lf 102259816349726) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 1008908577555464250) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195205) (lf 1022424880303865918) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598057) (lf 3473791) (lf 999895883695128588) (lf 598057)) (node (lf 131403384938639) (lf 1144040758115811430) (lf 990896382766727206) (lf 131403384938639)) (node (lf 1728595) (lf 131953878057004) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 1144046261378203738) (lf 958515) (lf 958515))) (node (node (lf 14026940559) (lf 98959536521223) (lf 999907978457432078) (lf 14026940559)) (node (lf 11511025036863824265240) (lf 119852807667740) (lf 990910678565584966) (lf 11511025036863824265240)) (node (lf 103972048137830297584074776) (lf 9371783754641110941742) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065756220) (lf 124809469083662) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14630928522) (lf 98965107179572) (lf 990882088041611286) (lf 14630928522)) (node (lf 1548473) (lf 139654083887132) (lf 1548473) (lf 1548473)) (node (lf 811075) (lf 1144013269855305780) (lf 811075) (lf 811075)) (node (lf 3359007) (lf 1022420480646676518) (lf 3359007) (lf 3359007))) (node (node (lf 8486285992611741450374) (lf 16106766341) (lf 999902482107170848) (lf 8486285992611741450374)) (node (lf 1663051) (lf 125351037091870) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 9371972912422530613306) (lf 909387) (lf 909387)) (node (lf 3457359) (lf 124809469542470) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 990869992742436876) (lf 548899)) (node (lf 12416524453) (lf 1135024762902249558) (lf 999917875270189088) (lf 12416524453)) (node (lf 121509793849485) (lf 1135032458745249822) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 1008918474770874444) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155211) (lf 119855693643804) (lf 122060555780108) (lf 1155211)) (node (lf 3691421747) (lf 5234737180) (lf 7010609525898806263864) (lf 3691421747)) (node (lf 16443449541) (lf 1035951066443415596) (lf 16443449541) (lf 16443449541)) (node (lf 8389599349) (lf 1144039658134372452) (lf 8389599349) (lf 8389599349))) (node (node (lf 29139004497941) (lf 8926461996) (lf 990879888884105236) (lf 29139004497941)) (node (lf 9224227824150620029098) (lf 1008918473160097820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977997) (lf 1080989266572247086) (lf 123709890977997) (lf 123709890977997)) (node (lf 2089185) (lf 1022413882503069718) (lf 2089185) (lf 2089185))) (node (node (lf 1318945) (lf 139646432886789) (lf 8560117995003019984918) (lf 1318945)) (node (lf 13490495683) (lf 837765192095219742) (lf 13490495683) (lf 13490495683)) (node (lf 1892455) (lf 1026943867054456886) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 1044959919931719728) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 999881590043754508) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 131956428808288) (lf 7674674287159932289060) (lf 33538124898341)) (node (lf 44535523139599) (lf 131953072652332) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735119) (lf 131956428505166) (lf 8523735119) (lf 8523735119))) (node (node (lf 79174300680324) (lf 138546786828295) (lf 6493974567954688507918) (lf 79174300680324)) (node (lf 93091568025198314593337380) (lf 126450682658844) (lf 7969849227131725791292) (lf 93091568025198314593337380)) (node (lf 12618104419557713788950) (lf 138546787581996) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 1022407284762116108) (lf 8121147447) (lf 8121147447))) (node (node (lf 83573018345606) (lf 1008901982968873006) (lf 7969840197942238478356) (lf 83573018345606)) (node (lf 16980091061) (lf 1008923970718318620) (lf 16980091061) (lf 16980091061)) (node (lf 139653010940118) (lf 1080966177230372916) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260681) (lf 1022418281220735008) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1135009369739460666) (lf 999917874599100438) (lf 12013838499)) (node (lf 127008023044291) (lf 1135006070465789982) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 139654083887158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 1022425979681292348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3219847) (lf 990882087370522636) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 1144039658134208517) (lf 999895885439959078) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 119852807667756) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 1080990368768245846) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731791) (lf 126452897726494) (lf 990888684574605326) (lf 2214731791)) (node (lf 34638441930791) (lf 981883680853491740) (lf 999913479236878398) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 95665565122606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643491687329514818043960) (lf 1022407284896333838) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805780631) (lf 918833288956182580) (lf 6789122477532624715798) (lf 10805780631)) (node (lf 17114325167) (lf 1135030259721961500) (lf 17114325167) (lf 17114325167)) (node (lf 123709890961617) (lf 1008905280631341108) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277077) (lf 846766896543399972) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 1135019265209892940) (lf 7010555469509138186272) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 131953878056990) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388457) (lf 1080981570796044346) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342661) (lf 124809335259198) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384583) (lf 125353386082309) (lf 7969822179145682452492) (lf 1384583)) (node (lf 8781505959783715651726) (lf 16107233400) (lf 122060555993126) (lf 8781505959783715651726)) (node (lf 1761491) (lf 963882476215304236) (lf 1761491) (lf 1761491)) (node (lf 679987) (lf 9371972933313251541088) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 112159112134700) (lf 990910674807488526) (lf 11879587985)) (node (lf 11511308765289616048152) (lf 16106569756) (lf 1044957172629045318) (lf 11511308765289616048152)) (node (lf 14564384921) (lf 981880382318821422) (lf 14564384921) (lf 14564384921)) (node (lf 16980353213) (lf 1022407285298987028) (lf 16980353213) (lf 16980353213))) (node (node (lf 119859250872458) (lf 1144013270325116980) (lf 7010510428015306260502) (lf 119859250872458)) (node (lf 1515697) (lf 95660598984734) (lf 1515697) (lf 1515697)) (node (lf 1859779) (lf 131953878057014) (lf 1859779) (lf 1859779)) (node (lf 3178785) (lf 1022431475763118118) (lf 3178785) (lf 3178785))) (node (node (lf 1384489) (lf 9060679758) (lf 7969849211738563002400) (lf 1384489)) (node (lf 6107521035) (lf 139646433083422) (lf 6107521035) (lf 6107521035)) (node (lf 109412288176133264657432618) (lf 9371981919621785370682) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 124809469624400) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 6493920523659648335884) (lf 1335429)) (node (lf 15637881001) (lf 131956025802757) (lf 1044957170078908448) (lf 15637881001)) (node (lf 130306960662733) (lf 1144040757645852702) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 131955086524492) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 125351036682245) (lf 990873291411587086) (lf 11476787339)) (node (lf 3959873587) (lf 138546786844700) (lf 990896383974686776) (lf 3959873587)) (node (lf 14832672917) (lf 1144037459110920236) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 1144046262183510118) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836931263069331460) (lf 139646903238700) (lf 990883187419037716) (lf 10182836931263069331460)) (node (lf 68723570860085) (lf 1135019264605519900) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305037) (lf 9371981913024715604014) (lf 15101305037) (lf 15101305037)) (node (lf 1974497) (lf 1022424877619511318) (lf 1974497) (lf 1974497))) (node (node (lf 53328528793617) (lf 918836587491065914) (lf 7674701301061115166742) (lf 53328528793617)) (node (lf 13758963909) (lf 1008901980485435422) (lf 13758963909) (lf 13758963909)) (node (lf 108203214755541699262988326) (lf 1144037459110920246) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244337) (lf 1022424879901212728) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3457387) (lf 6789122472035066576908) (lf 303109)) (node (lf 59927477755949) (lf 1135030260326170720) (lf 7674692301558441803812) (lf 59927477755949)) (node (lf 12322920481182758518798) (lf 918833285130780716) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17114734831) (lf 125352379449422) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 139646432673799) (lf 990879888481452046) (lf 1171471)) (node (lf 101716973740181) (lf 139646432804892) (lf 990899682778054716) (lf 101716973740181)) (node (lf 119311441748167) (lf 810743595673223214) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 846753702403866636) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 131953072652293) (lf 990896381558767636) (lf 1253401)) (node (lf 34638576148511) (lf 1144031961552699420) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520556769360) (lf 7896125296833490157620) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195149) (lf 1022424878290599968) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 963882479369502796) (lf 6789140497428692369440) (lf 8338730055520019054755)) (node (lf 1035945575462789254) (lf 5234933790) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 57731273498697) (lf 918836583800078394) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506491) (lf 1022435875286089788) (lf 3506491) (lf 3506491)))) (node (node (node (lf 139271) (lf 3441021) (lf 7674593209172499939340) (lf 139271)) (node (lf 105015240155303) (lf 131956831207429) (lf 7674674288259443916838) (lf 105015240155303)) (node (lf 132506252353737) (lf 8053506092) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145169) (lf 8412724223781565628506) (lf 16175145169) (lf 16175145169))) (node (node (lf 3288473613) (lf 8053309447) (lf 7305757407988951777294) (lf 3288473613)) (node (lf 34638307581975) (lf 131953475354652) (lf 122060556189758) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 837765193437495342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007675) (lf 846754801915494414) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 981883683739484212) (lf 7305631311597431685142) (lf 12416393365)) (node (lf 1564861) (lf 1135032458745249820) (lf 1564861) (lf 1564861)) (node (lf 15101304993) (lf 9371972909123995729972) (lf 15101304993) (lf 15101304993)) (node (lf 3211543) (lf 1022425978070679588) (lf 3211543) (lf 3211543))) (node (node (lf 30239724216359) (lf 117656670355534) (lf 6936804522011184791584) (lf 30239724216359)) (node (lf 15638012103) (lf 963882476215304222) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 1080983769819332666) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 1022431477776384068) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384581) (lf 8925839388) (lf 7674692288364302270476) (lf 1384581)) (node (lf 26941189365801) (lf 139654083887111) (lf 8560118009296671146032) (lf 26941189365801)) (node (lf 14698602707) (lf 125351037091884) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 9371981940512506298464) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 119855693643820) (lf 1044957168870948878) (lf 1204243)) (node (lf 1531963) (lf 918836583665713180) (lf 1044956073788506192) (lf 1531963)) (node (lf 1794139) (lf 1135002771931119662) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 1022420479438716948) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537050976269) (lf 112159112134710) (lf 990883187553255446) (lf 33537050976269)) (node (lf 4765294659) (lf 112155286667294) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 963882476215304246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326241) (lf 1022418282294476848) (lf 3326241) (lf 3326241))) (node (node (lf 7046766631) (lf 139647037456462) (lf 7674728328156437577760) (lf 7046766631)) (node (lf 14698504387) (lf 131956025802782) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 1135009369001230394) (lf 1941675) (lf 1941675)) (node (lf 3473751) (lf 1044959922616074328) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p37040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ec1b992bb27fb0cb462553fb840e150c2a080e707a6054c9c7c071271e0bda9ccc33b1ada1b645da8d5706aa35bc1a98cc50c721c0c438872d0ee64e649fd46eb8a0a140c2f3866d0dd54fee0c980c31a8d4fe61a68d2ea7ef042c0b753f5821604f28bbc31922ed4fce0f09270a7e31bec39053ef8c6e351a9f6c6a509514fae28283f51a8d4fa63118d66a7cf14141f985231a854f9638a8d66a7b318749ec86fca7c711ec23e8036a2ef312c30e86f089bf04b41a481e122ed136626f868509b14f8631c86db0d7a0d2c37f53df8db61bac9d693dd8db61ae431886fea7b708742ef45a18ada16829ecd3ad0de14f5e109820d0b1d4f562ba857903dd20ee2fb885910d220ea9e9c5730d024c6c9ac82130b1d205e3968816a7a3186c9e7c6db27961bac9e6c8590e5e203c4339334a7970fd431b86db0cd219b437e84690a014f2642e881087fb02940b483ff006d0fe61fe83f9006d11a62348810a78f00cc0b74831906221b29e2c6710df94f0e2bb8579006d4f0635d86fc8fd321143f453a5a74a1bf29dfc20b040a48ca9dec86b0e562044433872f10b21bac3368500a7771b6c37f53b986a633129dbc5730d46189c2c753b5837607d29d9c22d04ed4ec61a58d2ea75f0d0469753ada72a219a9d5c71b1acd20c64298830a75319046b353a7875616829d2c6bd1a5d4e8e14f8300a7432ed4061812d03294e7e114829f06114e7636c86ea8dfb1b6c37e539b90b21baa9ccc19b15c14e5e407939590d221623ccc8450f314e4e3cc884510dd4e460f6864503e14e3e3d9873790861cda9c6c38107750b56023820d0366075a165c2cb0d020b529c5c059041e097c0f6410981ba0692083c109020e1a4a9c4c2a1062d4e1e343869109ad12f625e84c30d25484e909921907aa4832909c3d707a6484a9c2c04502be023a9c1c5750b5a18429c0c1b303a94dfe35682cea6f7016c9bd537d9e820f1c7a1537b870a0ee29bcc1b904694dde0b383eb26eb0164108808ea6e704140935371a38e14248e2536f840e0bba9b6c16d02de0c4c9b5c5110c214da6082815f024d4d9e1fd861089a3021c042807303e200d41de44cd89a21334349536580b60f7c047536380864d729b0c11308f205ba9afc5750dc61b14349535d820a0b1c093535b87d2197c2f040b7808602da3c1c8570f054d661068059036607c29abc25f00b2083c0f947d990aa1f6222ac455011d4d5618481950f731ee442e87708de71cbc42c86f2a6a71b643db87bf0e5e1cb442c881726a3140c282866d0bce1bca9a7c343269b030c0c9534b860e19dc28353498db61af41a68704a6870fa404748418db60d1c9a193328fd71fac2fb872d108120964128c1aa68f21a43db53458db60a7c35e830926874c4c37f534190d22072234c72b10d5118e231808708d14cfe22283f108194cf6959907d08124ad299dc4450a854ce636d87b90f7e1cac396886b102e1bf42f785049d1b187c74645838ad61a8430c8582a66f0a84169458d8ae6163299ac6db0c6e0fd437e86710a014cce36d83470642089c1825331a6322072412c8251d3506460968190a65b0e6c01b532b8ae60e8c2ca53298d3e187419486eca6471b6c38087030cd21794376530b8db64c2c39788590dde19a4337870106064c4e435931190ba1ee2985c6db0f6e219c18186730e013a3605682469b570a641804825a6463a74412869b1ac20cdc9918e9d104a1a6474686270d2a1b8474f86b10a761b6c37c93290a361c047348347262237c2412ce9f26564c2c6f8932d26463a743708e9f0d621b6c5308701104a358415086a71b5617fc31583171c3a32ac9898e6902d62d8c05d819b015a4ca41b590449b574cb49918e9d0dc23a7c36d93290df1209674f86b10db61c04433872f109a4c2c6f8932d26463a7441286d505d636aa412c8670e5e209437084e309ca395c352847726521be425286130c4e0e2c7468cab0ad6160e0e28582a65b4c8c1998e9ca6174cb474f86b10db60d1c380886b0e561ee49858302a65f111429f532990d61cac408851b0a4638749948e68a65b32ac1908b62a6473a7c35886db2646216439788670e024cae1a68daaa6471a5c74f86db0dd6187465553178db6203c408872f0e56216443586eb0bca1bf2989ce9f0db60cec358870110d61cac3dc8811262e347498993231be14c4e11493130a054c8e29d9310a62f3a7c35886db06761c04435872b10221ee41a98df10a0a140c2fa93138cee0c22988ce9f0d621b9c36d872106664c44989833b0e0221ac3958811262e4c8a994c3f30a094c5e3159316a64f066c2a053258db61c04435872b10220fcc30f93210cea140298bce9f0d621b6c19d870110d61cac4089316a64714141f98e1ca6271b9c9898316a6231b9c34093111c3a18ac29186f8a6431b6c31c82250dfe4c7e2fb886b10ba20f298ec6970c361bb298dc2a703e14c664348866a62732ac36e93131d3a4c6c42c872f101e4c64282531b8c3a1bc41968b62a6330fd472053138dce17fc36e9313262f14141f98e1d0a464c5635286f8a62708b468e88110e5621ac98987131d3d4c4e31c86fd0d623a6a988ce9f07e61b74988886b0e56204428253119b561af437e86371c814c3e3968870a61b02b40c1530b853e36aa984c51b0a25176e1f883ab087517662ec808d0bb5) (ReplayFast.packedGroup 6 0xefa388c6e30e2107ce02c81f283ab011c0ea531b80b24c6a289c6e50a254c2637293088177010c05d41bf8af206fa1c4c5770711049e022812681a3015406845b98aea16e209cc057027104f602b813c8277015c09d40cf80aa033a065c0550195033602a80cc8173010c05c40bd808602f209bc057026d163e2b9858e8b2715cc2c945b78aea16da2dac5750b6916ce2ba85b28b6315d42d841d3808e074a0edc04703b5075e02381d683b3011c0ec43a580920e9218bc6e7062d4ca636c93288b2315cc2c845958ae6165237cc6e10df151a602a9468a7ab01649ea47238e460062a38c19b15ed51be065809f28db0284308530f8a1205c21c3c3bd0aee0e1c34944838c1208cc11886930903120424180368fe318c42ce47058db618dc21e8705261e1fc2a34c0ef28d151ae1c283baa8d30284066546780aa016413a53938c72030c9a4939304b551961f884450879518e901857d2389518623b84aaa8bf422489f817923f151768a68179212d516e8e391190562479aa2cd0e925ae10e49695457804600940b746f38db21bcaa2ac345067a2662a29c56d0c6a1b04a2954518d3a08a46a3c34528a1216e6a3885aa8a707842ce54518c721bfe36c86fea72b1a7430a86ed8db21bb23cac8450f294ace021804908b210d292ec1e124b91bbe36c86ee9b5708a46d5482b808a010c023882aa28711c428146ff8dda4e5437f508da11a4af23f7c8450fdd42362be92b28f6f450c846817923f91bce37987b6897f12fc349544f8dbe08a419e83009057446c8e1817920991e9e15b882b108a1e9aa26c7990f79512e0e28f58a86b07e47be40b580e250d405a54498c7a16caa23c045009212ac271853ea88b2114415473590961cd4038544388a24f9e9f38070a7df01c49f781c6a8831a7430a856b05a20b3c0e083190b021bb4a1fc82910a6217aa1ec159011d097e12f81eea84f06a4a1384ee8ebb21543ae543b887250e625989e08ea7215c3a95437989e0c7c63a54358e7e1cca403c807109650ce3bd81aaa8630404098542f82b604daa16c7b10f3d1186230808ea85721b43d4c8530f51211e42988470cf150a642588068e8f21543a35427900e212c3bd54258fea1cfe42b873ea847059407b808ea7ff0c8c18f88eca7f303e404753ef8f061cca9f5c4f10e6f01c439b8808a7cf4f9c39a53e9900e4f9e42587f68f0b212c3c253e594b2297404753c581de023a0b9c167011d05c60b9802b02e14ef6148828f011d4ee6113832306094ec63208276895f08040e344a7894e19fc25753af8336150a9d5c2a9054e0fe29d3c7c10f9620629d2c6df068225b29a0c543101f4d0440749698d8625a23fec8530ff94c2623c9308a74703ec047534b8dbe4d2a9cdc7cb0f8120ce42288329a731b7c1a093a290cf1b7c14f833f060117de9f48d6d18964f946b785f71a724e6c42c88690646089c9d293af0dff219c3db86db0dfe19cc18053a5a7ca4fbc6b753a1a68e21629cdc6df0c261bc41918c4aa2ef1b7c2824d63a78618426a3c85d103d1fb6373864726d51cbe42c88690fd91cae2b693a68bef351c31b85f710221cac43593a48bef4eac6b68ae127fa4eac6b68bb50bee184c36d86f110b21cbc4338d2fa7f234ba6a6c6b90c621bf2697c6db27fd331607680cc92d304b4173483d8756166a2fbc83d06324eac6b685f7198a08b436d89690dce25bc4b593a91aa614440b581692786184431786451ac61ae49ec8c4a907b4eac6b686db12d220f42848d530a0a179c2f7939a907b1b6c4b49177107a4fac6a98bb50a4e34bc1a68d4ca2ef45dc6a185f7198a08b4373883d062e1a3c69793a1069a2ed29d4c6eb27894e869d58d6d0bee331411686fb0db625a4373896d0e424ef4320936b1aa545de2fb8cc5045a1b9c4b7896b107a0c5c34782a705520fe49d48610907b17dc9dc472d8d020a9c2528399006d1c0e30f80ad267d17de36d8639276250943818d6d0bee1b6c42d91768e070ccc2fbd3b10c721b6c2fb87730e5a21c438145f7a76217dc6a9883d176935366a68bb512de34bc9fa812d234120f6570883d1a9a351c9d08d2e907b25a42938d571a8e066c9a645f78c721b6c37394271ada508c3958811107a4f9c2fb9314a8474ec431c86db2845509e9d886390db61bac38154258e56508e43587029abb0f9404745f78c2618ac3138d43189635741f982250ad617da280c4710a0150863be941f8e6e01c23d8c84b0f61507610c85e08f6b206c3da44b788e212daa0dd3510df920fe41f85f6a83319041395417890a00daa0ac72b10b54d4636e886710d61cbc395885910224d42a09c61d279e351a9dec6dd07e6186c9de5411845a1842a07c6eb10c6205c9e2540d874610aa9cdc6dd0dd64e6c9e2540b8d021a4425454098dce08b41ac8647062e1a1c388496992d21c7c6b3539b901e1bf439786692735501e434880ea78b1b7428285030bde4f124b4d3ab12d1501636d8702a807021c04581aca8030dac96f53ff92da34ba9fdc6370e054e6606190e892db1af438046eb8db2219c435872f0e56216440886ea92d3355c6b69399176a2b840cd93ff0db22ed46ab896d12d250041b9837106de45dc8f391dd10c64fec410c72d10415006a008cc5069234baa00c6e7045a0c5c3438d2f069a35bc3238710a7ff2ed46ab8ae10336)) (q (ReplayFast.packedGroup 6 0xda43885515a36e061c87c550382ae04daa72c3570e21528631b93fb088a5464a32480190021c74a8188011b66149c6c885291b6e3634a3a886b282a15346da869729ca546a400d4a110021a943904801a942540c5e3852d0e2636446cc8db309ca1a546da86a91001544e1138299060d541e1138304a94354546da8d992a062f1ca838db315ee36dc358819b1b1a146c31b86fd10e22084a89854306321114a5086f8aa0f541ca8ac6e9178e540ca8a8720aa3b0d1c429472d88f214640b5872caa37522c9ce8d830c2a528c6d155198316150aa8bc2a10d2554562968d8d1b2236646d9869709ca51ec6c194871003368c30a8800aa2711e43b588210a86150422284e31b061464254811503022bdaa88d3e7089d543e3588697262d540e6ca95030e2e36dc6d9950d8d623634a85c63707ea1bf4a82d50510d5540ea818534aa13185434e939caa07540ca83c7131b6954169e48504aa0736cc34b8d9529ff53fc6c65501813e0342a7fc3f515ee141440b88630dde53f61968c5ca9f708c411993e2a9f3026405b546f87f651baa7bc8630ed6060a696d4f518ba0c9c69654f586624e22a79c35329654c5e98b85070bce17bca7154f1a75a1bf2a77d317275153b62728540a9d7207c40e9415263253a69ce85e50df9539e40b8502a9cb1a5431b86a91b66368c358861529c71bf443594e1a82a4e72a6fc3fb0c520e8ca51854b0855537627186d0a9b711e425254d9a75a1bb2a6bc6450b6153560db81d2a9a70e041dc54878a3211e4a51948707460fac27e8161095951eea45844528f6218a9aec6ed27420c0a400d39d10c620849ae4679900219e2a68c6430d8a16e42d882130bc5533e23b84a4a99b0e9425254cb842607b2a64c32b0dd9531e1c887c900e153163ef884ca9870ba416654c1a82a213aa5fc10b297b056409b54bb843e1772a5cc6990b7a1b4aa5bc21f0bc135de6bb8c5c845709dc13c822b03e152d60af8126a96708b418b54a7a94e1412a58c09d01a1521e3149486a95f15cc1d184ab295b041c09354ab81c652a639987a30509529e9cb86eca94b187437654a388f214641d184a4901f066c40754a18c56360aa4fc1330eba1ca2a4ec6a90b19526e28f83a308ee13cc35484a4a81b18a4a065499813a3312a4bc09d01995256085816ca9270a2c144808ea9231464a47c4790a25523614c8308a61b066c986480f8a06203c2a04d7786662bdc4208d76a917186c9ce54898c521aa4a43c3a30b1952169cb86ee8bb711142ed54838452520aa3cc61b28f24e5c9ce5483864a1bb49d08304a90303bc067547f81f206b2a3ec4c109f951ee410853ea8f311c4a38c3f30a0d51be28b8512a88308742ee543187ea141a9ecc10b026d4f4e1f98504a7731ccc3d18286a73f149c9c9c47f0a254d76a388540a6ab1394368534b84520c2286fc3ab0186437a9a2c0ed019d4c2e1128828a2870e041de472d85521cb205ac03b016936ae36c94408fdb08b43f6496d8db24f62434c6df26a9217602a946e90af0fcc9a5485586924e4a41ec6bf1079214e192930a90a30d049a245db8c66176a3f8c56d0fe1212e36f8daa9093013ca18425f80b2097a422c6db2285210e36f93b88a031b7428044af807e12ba41fc05927a520e619e939e906f1b6c4b6482d82be4d72413c09726c1167e2b6859e860b1b7c182457f8ad615fa08cc03d0231166e2b6859a839300fc0e441cb807e072a0e3c03f038d0e460208390872701041c940b3807602ca057c03b015d02c601d80b08267013c0994131809e04c209ac04f026904be027812e823b00f408e40c5809a0312064c04d0191031e02680c683cb01440f241e780a2079a0f1c05103c5047e01e811e872b01041ca41cd807e07320f4c05103d1046e01e811a875f014c1d743b180a60ec21d6c05307590ece02983b28e031b6c380459d8ada16723f2c85d0fc9208e42e88268fbf21a4416476f90d21dba00cc84300311f4e42187d28f1f210c3c7474390861d0a3d0c8430f411f7642187de8e4f212c39347d190961f423c6c84b0f191d8642587608eab212c3aa47cb90961f723cbc7cb0f2d1dd63e587748edb1f2c3b64801904620023b9c8230ee51dae411876a9053211441f481b90a621423d2c8530f491f5e42988288f931f243eb480d8f9220e23fcc7c910191f8e3e487f88f9f1f243f147c7903620da3e2c81b0f8d1f0e40d87c28f47206c3d1479190361e423c3c81b0f0d1c9642b87248f13215c3e7472390aa1c8a39dc8550f891ce642a87888cf3212433c40718e7601c2399c73900e11cc639980708e531cc403840198e520062393c72700311c9639280188f831f043e5887327752046435885d1022141a9fdc6db27f50c0636f830086131b7c18443038dbe0c0a183c6df060d1bc636c86f0a63b1b6498e45058dba1412281c6dd0a05141e36e85068b0315ac2c0546b80b651aaa17c057285d331602a8cc4a89315d4a2452b38c4a4aca9dac05927694e4602c9390a8ef03cc05b53158dc24c529ebc57327ad4e3602d938ca7eb015c9fa54758c6e4f029c4c6e727114e061069380a6d301149b45373808a4dca9b1c15f26c54d6e10f935aa8e7025c05b41ed80b207b20f7c05903dd07c602c81f083eb01640fa43bd80b60ef21e0c05b07810eee02d83ba8773016c1dc43bf80b6) (q (ReplayFast.packedGroup 6 0xf4c8fa806f077657142cb85ab01ea03ec8e6904123ae06c4127823b03ca1e040e455c989a60ee2ae3c0a302dd57161dd85cf08cd1e0639c8780ab870b6c0d881e6ab83024c06380b10e7e1d22adfc65f08d556f604980c8ab730f348fa83cf23ee155c1e291f307861304adc846b2b77020c27e55b9879a47d41e8865f23f956de04a80e9019956d69dd95b3a6260c02ad8c21503ad35760248d5c896b1ad427284b4ab5f1ab49f184aaab5b50fc2bf46738ce60c02ad5c0d901ae4762ad4c0e501b642daad3c3d31ff156967f58f790b323ffa2e6c7330f8e1732948d1db252214f494655a38d2e4f7a8a1c3d92285568640d886cab3f06c40e3559d9e1e0acc7b341c38a12070a42ac1e110a9566e196861d0de156669d69546ab2f03c405e559582ae04eaac9c0eb019d564608c958f8ea61d7a0e1c547038614d2ac6c09702dd562e04e816eab1303a405e55878c724eea0e1c71303850ae63d282b8ab0b111470541c38a12070aac1c205283d560634b86eeaaff1d0c3ab557d8d621c02a12d425016555ee30d86f085c70a5c171557990e2218ca0287010bca19a49ce55779ba611146e355758d625542ab9c6ad0d2555c6282881710e255beab48800aadb0fac2f1556b838a1a842c05569869a20daab3c34f0e0155961a786392809558e0e282b6aac30eac2204a1f8c36287aaafc6150c3a328aaaec64706b21c42aadcd41088a3512aacc2a109064e22aabc30d0d255556a5893988f631e7c3d882f6aaa71a5caa8d39d2a9b4eb43805533864a54caaa4c6c90d255516355858c8be717cc28355418c3638529f9c34927e5539632394e4a99318749ce46c18d821adc74d4d1d8c7234729d3c3532a914d3634f94c8a6171af435b8ea68387151c0e18534944b1a7ca774a2382aa04da50fc61d18f527ce4189452903b1b242d9476d867e37f20e1c1c31842308c5ff8697088e2164a03954f17e111d631d930a888f4e7430e8b8a8387070c400442587ea0fcc70241c38e1a1c243718525038639b47418b6d1d4a066c23a8e5b08ee391c1fa850510262064a0387a50eda20742a084e3088e348c212817088e702fc13b442594f629e411695491ad20a5c34d82eb084a52cc18c836f06e20dcc0c182b723a608ec6594425884a04546bb8180888f0d2423941c38a4a070c7308b4702e239ac34b86b70336289450f8a2314421c3438486e304b2217c42c88630f4a206c41093af0a82138c27284e909ce393423b8e35088e27cc683822d2a92354414b82eb06561b4c15b82b9040a045439a879f050a1094a59836f06e20dcc8e944258d021a3c9d584ab084a18424f9c76f06924d3212cd5412739070e38695450d2e09640e189f310b24d1ca0393a72a6f14141fa8dd2a74f0cfc14f83090bea45da4f9d39d0c3a31bc2f385e9067e0a7c18493a722ed070e34b954d10b2501c4f984052aa2070c196832b2a6e3122aa8cb2d2a9f0fd4282554d8dde4e7430e8ab91aee54deaa48c3684b305c438695450d2e09645a989ef10b2501c4f9c50507ea38da4f7c6ef065a326212cc3490d2e1014386825906320dbc1b983310dde218442f88630fde206c41089ef2a6e2cb46a2819b05d647824f7c6b70daa1504175819b15bd09661a486970d6e5534430885f10b2218c3cc87ef0f52206c3b794071042096427484e72a6e2cb44f789f303364ebc28181930cee030422787f70e6a0bb40ef82e084b30d2435b86d50a820ba4175819703360df456f8b2d04fa53d41118258aa9b1a5c9ce85e90bce187428288152a9a1fbc640953788e614f4a9b554d902a204ca0387991036207436a854105d2065c0cd837d165a09f412c55459d022dac0cd95451a42549c40c88172736218caa38d672a9237e4aa5c33f053e0c941815549845a53d2aa3c32b0d3e1bbaaa2c34908e63912aa1c81b0da90966061863b04b1550630e8c90a84350840d2553f853e25a2a9ec0c30c765192a9dc697291554e609686c3096d54de1fa80c30c7610f2a9ac29f060554ce9a98302901f056c09d47f386920cfc674447588e21394407447387ea030c28281930eea20621fbc3f71ad20c746fd43f786560c9469b41c383361a5c377885f10b2218c3d2876f280e1dac41085030a0a06040c193af0a8219dc23a847307ea0fdc01e83d301c213a422787f70fe61fd43aa87470e7e047406480b305d6063c15b804f03861c8aa98c21103e554be04280890359549e28283f51c89538e2dd858e9aef35dc1958327196535de6b4832d1891358e0f092649a5b05ac0b483131ac52f1e04383a49003538c4008bc70e2636cc6db86b11a5a4c2428d85fd262a363431b8d769a5b3654a9394e30e3a36644008bc715ee066c90d837306d605c496493150bfe34b2a93d4e30e3a36643898db7178e148c6c183f30a0a205440b94070fde21c440e9526aa5b1aa41ec83a4aa5712a425395298d520e92a7fc477095153f69cb8504a9c736d4a7e8db30d2e1c5c6db86b1100253fc23c946f1b06363430d863729c5546e35894eea9fb20046cc94fd29fe11e4a8d5527a9423632a7ecdb529fe2f1ca7e8d98aa4b020c23654fd8a32360c57b94fd1b664c744318821275e11146c6552385420b3aa7fcd9529fe36d2a90c30b02e153fe6d9869729fd547e1b88272aa37144c1fd8d8d08c6360c22292fcaa33) (ReplayFast.packedGroup 6 0x17a4124572387be16aca3557218a9206b22c3c58705a95c7e0ad84c502715c76399971b8f6a0bbab8cc79103cd560e01f8147009e0f5cac1571784060b64177558f83f206c40e547ddab1e046a1d6c7dd283e000c1d6567381c659cab8ac46b08ca18942195713813e097406554d387b2534a9a1c0fb26855c462598f2e9047208c41742f1829e0bc2b87c09d278559f6b6c967cae1b5bcc7aa8f9b05663beab85c0d71dd15c260a096e7820204ba6adc5731ab55b8eb718fe7079a3fe2a1ad6e7286a3d9aacfc2b32b3d5c1e33085d8ae0b05440a48f08ae07507cb80c75702355bfe07496d0a71f05f47688ec31d923abc1eb820b271d5bf67cd817d1d794e3e02086cf009a035c9c756fba83e1b3c3d982f6ab6315cc2bc95b0adf3039c06c8ee8adef148c1d256f58d9e359ab79d6f31dfe0ab477b56f3855e0ac47ac56f19ede0abc77c55e98ab657a2b77cfbb0a7a3efab76c5750ae65bae38d85d8add3108405c56e7840a07fc7a856e5808200fc7ae56e387aa0f447ef53ef83624fbab6dd6db0e615b8606e80e51d8d5b7eb588b54adbb1cd439887412b8b1d4cae256db8ea6047ab67d6cf1d8205e477f56cf82f65b3ab6cc02300e602e2b6bc2c72d655b567fc853d1ffd5b4e028804d1db15b4604a80caad9f05f475856cdad9a3e5c0fd8f7cad9b08240ff8f68910f0f7444356cb9e965b267fb853d1ff95b1e784853d1e0d5b1678284b31de55b0e1278ef0ad8315d472b56bf8286052479296751e115af609384a8ad3f5a7c5b556bb9ab635862de8d60ad73202427856b7a6e601d4b3f567582aa59d2b5ac74701895ace2b985792d115ac62b9857516a216f45a756af9cf25ab62de8e70ad5715f479f56a9828604c2b53c053009e3c82b52c0e327715a8e0158126ad431a0c34685750aee0eec26e569f8ae615d45b185bd16b55a767fa853d1ff55a6e2b985790432075ab4cc4710a05221e2ba857709820ef2441c883110e023ab4bc4192d2b0f841d2569385b63c42b3fc0452cfd5a467b38f0f05623eaa1cac0710f920e52b47cecb02f23c2ab46cf471d9605e4b328f0aabd303d4af456738e6a59cab45c0f508c95a2610b81d6ad0f05240ff95fead0b1a842be82b6ad073cdc79882b11de95a067f78ffd09663caab3fc1052cfb025c9e1567b87d2198c07d846aacf31a8c37c47378e6e13aa9b7c7330f6a4dbab3bc5f90bfe09daadcc15b2b7159d608181268fa71b3c2be8a5080cb002c030806509d60e4c3e98808ace71dec0d45671842207c2b37c10302aa04e2b36c1b303a5494e12a9252a0b7083c10e85b6896b11c425a5031a0b60b7c818566b854e08c418b56698b72532c2d856678b2a08642c6472d8a32008415086910d021cb41cc84ad2ccb05849b95245a10a491411d9286acaf189422e80f108615886332837cac3f43048b3818d23f5587632e86510c21584e43594152915505e3078231282e144aaa1d54310d92b2e09691b8909b584c4264ac987f6144a551cac92cae2b34b0f8acb2c422a8c358886b2c39598e364955895475054a648aa2acc31854b2fc5bd298559762ba86c92ae55876b0e86fcacb712ac21384a8aae711dcab95659a9b21bf241ec56d1079595e38a8ac6a173063485c565582ae04e2b29d39d272e50c2b28c6b509ca593e9ce964da9821b42b25c03103d959262968710ac8f04b48b3564582b204ea3efc7df10b1590e23f84d6a8671cd4a19443b87e210eab20c523262958fe28d9314ac7b0e2c2bf563b90da58e640d86d0ac6f21649a38306a6571aa499556358a4e51bab19c33b29e958c63a080aeac5f037c14080af298b1cfc3ce459b8da253142cd562da77617c4180562b8d9216c2b14d5a12775589ea18881710c61bc2b12d3970a05588e1138300ac432b2434b8acb2c3f1c6c563561d8c6e2b0ab0dc6b10df906461a68190a98721bc43694451036160436981c12985586634382ccac2f11dc27e5615864a1bc2b09d3190df9584634f831f0dd9583e1d184acaab31b9caac560d904a39e2087c10f021a1a4ab05c64504e558060b693a7019510d6b008728885b17e4301842e885310d42fe842c882f10a420b8610ac13046417796078f6a1d62b02c59903c9580e0ac821105f91e4e2cc81e507661f3c3c956018e72078c12580caabff037401d804f02021cc4afec7532bf157ee2ff860f086157e60bc811aabef0fac2ef85950bc218842ef55f58d561652ae6c3df2b991d9e3e78766abe7014c02791aaabe3190c38855ef8bc257b604484fcabd703ec23655e9884211b2af3c0f508d55796097801303c552461fd9490abc719ec34284a8abc317e43018430abbf1f243ad55dd82ca13f2aedc08d010a11aaaecc10b285d575e1e58734abab0be41be44238d4e1be220ac4150846184224bc14d020212cc09944898912125c34955d388321192ae8c56109f9573e080811aaaff0b0c09351f7841a07b23c0d1f92afe47c43c0849123ed57362d583baab9701b4035806f038e1e1c3ac87452b8b046400680aea17701b4035800f002642eaadcc4c9027155fe8fc95b923f547ce04285dea17702bcabf811a8f030f3c8f883c923e60e041e991f507ae47f41e191f908320e943c090bb01de57123c0c3cf23e20f4c8fa91f908320f5c8fe83cf23e20f248f9838107860e942c491c30af6)))) (q (q (ReplayFast.packedGroup 6 0x1b1c26b585788b2189428b985587f610c2c29c56d0c660fd44145851813202ea8f9d1f30ccd613e056908306164222bb5c3d72ed561363148430b0975e6434958498c5210bac23c3d50e69611631d8828b087016402d85b88f1f078c3c78762925f24bc39a5841811a07bac1fcb1b2c6a2ceac1ec1b303dd60eea4b8276ac871b1cb215839b072157c2ad9210b0734bf42b3921aab23564409758378c521642c1ac11302d960ce2b68633105160c623f8692873700d41cd97f2b05f141c2fa83048f8b022c04485e28ecb1f143b2582d842209c2c15c12909c160a632186c50b6505de0198176a6cf18949b358278d925122c12c0f301711aae16582cf042a1aac0ea5823a272420c0bc91ecb043187c414581f82fe47b21c1c383080560768ce818721c5606e8f39819af8e4652c0bd04702fe4462996c6ab265960567528e930b7a3a728d6c3ab235940860bd817d2041604e35b8afcb02358d40b7580f81e602f2c06c5f90c0610aac05c3e50bc5602687091ed030e466a996c6290b1a4cb42c753c7805e4f1ac03c5bb0382163a1dbc05b076e00dac02c0f528e5600ea4b8270afbf5f7c2895801814a025c21857ffab6e525c07795e0998b09cc662827aaffb4e1cbfdd42f09c15fe62f0858eafef599c2f0858cafeb5fcc04683e503a6163a996c1d126595fce2ca966703a55fc641985a090234f042388810afdf1e643d556198cf65862bf6c22d27115faeb22813b02aa0b3abf4c3fb0c4a34b2bf3c6150d3a1602bf2c401006d5f8e24283ff0a255f861f994fd2a115f7e346861088ab116c22a48678dda4e8443357dda6220c22bedc5bd28a55f661ef83b8afaf1bb49d69568afab4ca49d69564af0b18e40619785277558d623f9634afa700b4018816ea94f0fcca53504b815a0c9c82554d9812e02ea3cbc79710c91186a6c93ba88bf117c230577585325dd2b11c2990636588abe8c2eb0d6e1b4ab9bc1492e6d52be35494ae9a5b1b9c696531f8db64c7abc9c55b2f2554b623b952cae37080cb8d55fd829257f2b9ec3c52e79505e1199416875b014c1d65609829658223c9c3cb0f25120e3738482870f016c1c347c18d7a1f02bdac1532f695ebe1eb97aeae2f050cb8b52fb8d624beaaffc1432bfd288e0818a22abef087cafb55ef87d657baa6fc51f29bd521e3549486af930a7cbe457ab87ae5eaabd2c14b2f494fe602b93f88493037c1245725828e5c92b97c0db2e5d567e0fc959ead7f0544b5f567d808659f2afcc1492bf1570606a95c0ac0b07fcb0254b98d6652e2353c3350d4d56be09195aeaf9f087cba9573587ca5cd2ba7c2132e9d20f6319883cab930f6cae455bd81aa56f2be6c21503a956ae06d95aaab53039cad454a38d52528a3f8c6b90fe121260a0884884bf083c12f48398dbe20e2416c04510595ad606c82852d6a1e6ab89c0ed2e2557c636295f0ac8318acb2057cb87b651aa9c6c3d927194e0602393808f830d043e08d38af93089c1a08300a63f15b498f93dcaf8f061c86d5799854a5e62894c17922515f169cd88650ddd5f0e28297c188d24eeaadac5e50bd256d2bdfc25b0bea11020b9c21b02e55ef610a81d2af7708742f157b981ea02f2bdbc6a90b25123e24784a30d255ed636782f48b6f1b242db57b3809e051c39a554583a655140ea546d845e09bca3657b181de525abd7c20b2f5b054c39a57ab82a61b3c27847d180821f4439a97a980160e42bd3c0f328e542ee85d95caaf4b0ac408f57a381ea108405e57a1a9a217623d0c7a10ef94d0e10e9342af3f02940518610af3b1aa4bb4575b81ea5d6abcdd3d703e15e661518036af2f00d40ea51f7836647dabcac0ef08c95e4e23185230e415e463128610aa5b578c25484a72a5a1372bc7c169006d4fe60ab93f8aa2f1b9ca8b440b87e2102abc6c3db077556ee25384a50d5a4dca13cc0872b7509c613c860504e159e631396788d4f4e2435385ff0df15e2e3238357045a0dec13b5789a1f212cc877578786462c1abc2d77d03255e0e0ab93d8af0303aca4b577f88fe14b42894191aad20644bbec77310e15dee14693b0aef319ec34382ceaeef00bc019816caeeb0c74181577386f6199abb8c0f128e54bee34b9658a5e343e497d843925e15dbe05b84288fbb04043ee55cf8282573abb6d65d024d5daea0f880909dd5da6310858eaecf024cbb3532b8c524caabb3c0d501615d960d881e2aec70f7404756adad5a5832bb0c56503595d7e0299432aebb1f3c038575b883a02e2b74c0f52dd15d6607780ccaeaf020c17e55af8056009400e80312b5d1d9e09987670761044e08881130d255d56152937eaea7059c17e575187625ca41c9574f8b5607c2ba6c0f12e97109c05c574981e202daba3c41d08c95b9e10f808e8fbb05043ee96e6ae8b1de40d5536584324d92472c8e711ca023aaebc0532bad5d0e00e8025011d5d0600d8023011d571639f95c4ac0f581c08f573f8106021cb0b573d80a60dfca63573b843e177a04dc2c526d1026604c809b0c215ce6262880eae6f00f40d587790ef61d4c39a800702355cd62c483a4ae670834b365731811204eab81c03d2e055cbe049840901655cb623b84e0ae57010c078808ea84b0f3406d84090126509422757298f121f6ab93c6970dd909a612e82690c215c962598130849308ec05942438486) (q (ReplayFast.packedGroup 6 0xfa4b73593990b64e72c9bc4790a2a144ac9ac6a90b1d64ce38f8df0b2631c6c6f847e58fca1c0c636592f805a00c40ba44418fde11029f7c1f927dd57963b0878d2bc964b604980c4b2570f8c024805501da05cac94c15d26e5649e9ac858eb24b52442b99487097a528ac39c405015a61cac91c02b0106049a3d3c3270f4d6486272947ab1734ca419481c53172217ac8fc5f508195f9ebf3991da87e5422c8dc1012e0561ee30c987ab0eb1a3cc3a54118dce5042c0fc179303d0e6e314839aa6cf1b949b357b584165ed2396c0290e59521ea6f9486b0cf1884c3354df8d52537ac6bc6bb31ad55263729548b0f31ae4c3c556b8c3255aaa5bc3eb296d10d60288434acc31a74b30538f829e4e3aa61c6992985646604285e28f4f1864ab581c50f4d645e2e79488b22b0524b8153f18b7a3a52379c6f327e1538e3d2881b056e538c36b545da8ba486ac89c33f1755617e362985eb2230cfcc8847b9833620e43dc934eb2230cf45d558bb8c3a62eaa37c52928dd643e18d8cbab21b06e40fa590b8e2a2b7ac84c71516b5641e38987151cb564162ba863d0cce640e04c9476b20314743158422b1f74f2428058e7867a2e92c2dc62730b5634638a8b6cb1431c543898b6c97d32e445fb870317d116462e78590acbf020c2324423866e108a3f5c3f10fd558ae222840aaa6b02b4844544f8b7658aa9f8c29f067e0c0a9e0c30916dd1f7ea8487df2fb538ee37186c70d2613849c3815b021e04da656c29f289d324e114830098fb4c242fe931498f70e041d24309a74a31f4c7d8c7b06821adc14f886b26220c246494c7db1f631ec1a086b718fa640463e98fb18f60d04435931131cd31f69d298fb18f64f0411385e9044631f471d8699053e1adc1a0886b26221b94a9a98a106061904c6893670d5a15d4347965f19594f0635b93c09c771b94c7d8c7b0d6e4fc43208c7d320a4f0263ed8fb1c7631ec1a0829f320e17a41138abd18fa640c641590790d64c441a098beb20b088c11393670ae6329aa62d4c50501640e43787e9267e1114438882110d64c442a1817d06056406c6593ba8877111421d58678c7a619a9f8ce3b0a7631ec9f8563d8cce10ac2dd963cb1f71a5c1a086b7278217a4aa854dd8d5252241d185bb29ba1292c7bc457011d639635684a509520e7cc7258dd82f6441a71dd8fb1c76637419298f7157163fe04b8036b1fb12a425684f9074963ee71d871f31ba0c94c7b8ab2b1b7522c58b4e3b9c761adc1a08c7b31b621ac98898a196da62846594e3b98f638ec38f8c9ca9bf537ca4858f9874a12b271dcc7b0e3e2d5c1908e3ab1ef0c8cc6e58f58c0610cabe8c69b2fa163ce2228e34b1e30a7c184d339061163be10494a8b1db18dc71a4c7b8e3a54d435b871b2c824f0411393a510e2208463d58eb8716138c25258e9a3f205f48444c7b99322ae463d8b8b0336150c640c44519015f161f184acaf875f14c6b4309861217c42fa97c2b1cf0a7c1848839044e30e2c72c125011d638e1c584ac9c77089c71d87c0b1c31b249c658dfa71a12aac6ec6b70d2e1182439d7c9273621cc9d258dba77618dc723553586320d049d2886b262254d2c6bc6372775632e31c98d688c30a7c1a095b50dda632c23058d9aeee0eeababc0852ead635e31b8cfeb1ab18f42da58d3a9a616d22e9c5d30d9218f41da85b09927324cc508b4ab1a3313418e8abcb19f1e7c140412982521b2426d58cd8e2a2002171c2eb05c51186ada8460b19721642f893471a7163262888d2caa9315d4aa4562b8c8a58aac63c38b0815631631e86c90b9e16c2c61c86b31835054a8458bf853e0c22086c10d027962f63798300b1770c8c43358b98f4a0adac5bcd9d0e363662c5ac7151d0562ce0568327210562c617c81d4b15f020c14946ab86ee1aaac56c22d0c820a34a33862529e64eacc5158ab82c606b2c54c0c321b9629e16c92aeb14b0124021843285730ae442f58a38dce53cc3479410aa9311fcaa458a186425f22c4fc2290c7221429e0c341053e4f04380589d844e1f02c4dc03102d9626638a8d98afe3043c09e47ffafe21ffac4bc641312138ee31b8e3aa9c3538442758958652118242ac22510a9624eadb97b1086162469ac8272ac8714b4b21588f8e2a2d6236fc6df044e60861f89820a7834c4c1844469908a11a49e0588daf3e05d22f9c6dd0dfa21b42f9886ab0df18acc375623868e588ac45d79f02d9622638d87131d09621e42388130a0d621698f86032efd61161fa9844b10718e497d58818c421632bf2d7e32fca144ac3fc6370df961f62de87f0b0f716f4ab558798c6216826a3c323044e18746a3536f840e4dbabfcc3fb2efd212e18f884aafeb074cbfa97f8b0ef083c14958758cfa15cc9c082ccb0e7536483c58718d8e1a4ac1ac6e50d8e5dfc30384013069219e1138866ac93011c02282d2a63f1b1cb2451858c624c7a869d1d7230a061c869586f8a3a1be22f9c847279217ca67cc63919f161b65ab9509169d5f16234943099f318dc67c484baf8a212aa08c641282102ce04980d5016561ae3718647282161a61878610b0cf173c3335865a1ce46840c391f8a9c7070435194e2ab2304040a09590b0c70edcb345861994616f4655435986b252cac2fc6430b611fae3f5840ab0bb1a8c3138594b0b701240238594b0b3) (ReplayFast.packedGroup 6 0xcdc65895131acd503e19095069cc7503c7538e3910d64f24a0a8e632b32589c7525599a81e3a9c3758e38a81f3a9ca078d21069636caa07cea7281e36cc98593a71ace2894752959910d64f24b13c50507e6590470f5599ab323a9aa07c3331cc6503c7525615a80e4ea2a7bc6dd2c4e19d4c22544d9d4e38e49d68e509cc70c6419983311d4a359c658861d0d3e1bb212bc63504ad0c162f8830516d5378e1918227068a18e437f4305a9ee51347318df9064a0c141a08db2860b398c6fc8de31032205c9cd8863060a0c0c2f48d569bc7378ca938e6aab67358ca8ec81727a5398ea7b8db32a3a1c7475286bd1bc639ac5b58e631c895666c3f8e44aa3b53dca8e944caa7f086c149551d9a4236cc1a586bd1bc639aca8e866d2f863912a8ecd212a3a36caa9ac61d065a1bb2a8ed3e110d65054a648cb09bc714546f154f78e2e3a9a6f1cde3289b1c747524de38e2e3a9c6108de31bf254745b54de396d632c41968de30d3a1a7c7488d6729be32c45b58e1f015a536419890829bc72dac658832d0c3a1c5c7538de31c8a18dc293997b1cb1506e06190a89d130ca4b2c4de38e2e30845b5871d1d4e3a946f18d671d0e566471c4e87869a36ca6f1ce87069e0d1c6f18d209d0f1ab4bf18a7714ea38e4435941510a637e40b58169282e0cc4150803729ea0d9416681d119623a4419693949d03524470f4e519ca21bc273dc33f2a7d39ce9e4954e9cc718dc9d38d670656506a728c61d196138e641b8db29be308541494c9ba7ba20c43f845f19d0217c464d4de787b60ef26cdc6bb27751cae35f872a8be365dc2f84d398d5a1b9430384013095326e38d8e86907715ac30a883b27292d5642c86f08e4f15d42b985de8be317c430e8c9a8be31c9c6f399311d121c9c6f38df11d121c9c6f38b550be2366c69c939b10ca1bc25aace8916aa216498c997327751bfe37f8e390cde56ca71cd3bb0cd21bfa5aacb550e4e58546f34e1786465f226e8c6bd2c59358e191861d044e1efc43186ed0cde0c1a6abc66f0dd90e162dc85b3070a5f62688c79510c21bc212bc33d195a0784a268256981b1ab48fb81ed04220b3251ec21903a91c9e393830b1ac6398c1a98a3d1a22303471c94b10186438c28490e0947b326c5aa832d32e128eea7b93288e4f366c6b18e6316aa65f464d8a3b06665904b358e511b362d54cbe8c9b147a385ca6c80ad20fa0c9c6ab93a70e4e344473d81f5330928ee743832d1476385ca6c80ad309e14248454a3b96aa326c743832d32ee3a247398721147665f4c568d11181a374471c4e739ac6398c1fd8c9b147628f40b4816b278630341878e810c4a4d9ca08863d1c72344442a8e7a9ca3366c6b18e63181a65f472893f5025a468c28491a09ac765fc7448c9b0e263a1ca9a8e171ac60cc4cba8d569ac71c4c7438c9b16aa0cb41aa997d147a28ecb3599871ce60a849d394f51b363444a7d935f1cf607d46b14e73b30e59ac739862907465fcacc3c6ad0d5239caa9ad97f1d121c4c1aa84ff2a6966160f0905caa6b1014cbe8c9b16aa53642929534b09f2d54cbe8c9b1c2e5364c274e739ce659accbe8c9b1aae076419481c52479660e0e28f5ab2ff65f4cbf886b27924ea42828e8707e6385ccc0c3332c8165fe41b8d9a8e5718cc395597d981a65dc744834d1b3565ee35d9658b2eb4ca442c940732e965c6cb88e86b2f3186c9a6525d86924972cbad9750a0965de38a8e80b2eb0fd471c59738d7a366ac18c6e5306165c638d8e80ac6f58dc37656638d5a011c02282d08e4f1ab415096492cc501863aa872700c20462bdfc63b01865efacb7c325317965b62de883cb2d70c1ccb4c6770a054d2e9d093948ee30fd49a7877127924c4428386772695166e35a83ab0c66166acb3c1c12fcd6596192935ca6ab1ad49aa59638c7a59a2cb0c3df077511d62b58474b2bf06740cf971cb2bb06d411a591d8c2a64742bf595b8c4a11641fd8517085553b6307842a90b7216c9d74dc78e2a371a42dc85b2a11361e0cd94ec99eb33d41a48d86999b0d34666595990c2217c419881b30fa0b5ca5c459b8b7a166acabc63731861bf2caac5610aca4842c76c859263263b437e59539bf60c246da59518612361223ac61908e9653e1a7834b1525653631b863919bd652e1908c60b2930c2457d594786122f2a5e7d2df031643ea5cdcb9b274e2f3ac99cbdb274e2ea2230c32308c164c61928b54b1534a14870824f24cd60aea6c9082aff7089c1a38304af83205cabc508d87aa0384a214673a80a1c042f886729bef21bcab24df5a11a48f23ffc67f0cf65fec26b45a18b420b9c1d3982a89771ffc25d4df18682366a6f1d3a71bf1377628490e690d304b44344dd1a96262a26e2c64126cd35e61aa94f50c0a1c42636c62528212f56320828d0ccd2c2ebe08844935b0d346bc481f813a52523f2cdf1327a377440f85190fca37124d5c32d2fad207e6e887e51b8a64f46ee83fb29225ddcc998de3161664c46fa8bd5033611e44d589ad0e2a14dc40f8df723da0cb46364df7aa5e500cb2b808f077605740b281571be7578c26e481f86321c546fb8637326237d46f986b112da31b23f2cdd13266378c2228b0b17aa4ebc3f2881eb28b02740b659438d2e53baca0d4a9040e0824369593f90b6150ac9ec4ff02e164ee38a8534adcf))) (q (ReplayFast.packedGroup 6 0x3dbc071814f14da295c5428e9715123aac2df999a94af16f42e18a5714b6666c74c4a6d8ae615d45368a711d1e3a8475185c733370c8c9dc596f84520a7c12585730aea0784ccd8e8f1d461a6430a996f26c93eeecc683653346669c7dd833d333e3dc27ddcfbb0c020ddc304998d06ca09cc2b985753357347c68d99a98b7a34a2cd3cfbb0d1e0dbc3048365062e15cc2ba8def0fca16f4700599fb3461a3c1b7860906ca0c5c3008377331a09cc2ba999f33423ebc7dd93f106ca15d430083770c126634139868f06de0c5cccf99a303c2662438d8ea3334b0c8c65759a39f7615cc2ba8da91b6216f46dd59a1867a6622ccfcfbb0c020ddc304998d06ca09cc2b985751a3e346c2de999ab3131f940f08cee9f770dbc30483650c020ddccc6827306f23eec2ba8f7d1f9a3e5c7a78fdb14e6093466d894d05be3cbc08593c3012e6624566599da8862afaccdcea11b7607846945999acea3cbaccbd9931fd16646cc88f40a7e315cc2ba830527e23a7aad3d5a707ae0f547f955a7ab4e3ffaccac3cb07923ffab4bc5730aee5a5acc9cff90b323ddacc8cf330b323d3acc7c3d107ae3f82cc6c5750af259c2cc5c5750aee0eea539c99d14e607844a8598982fa3b42b55d6ab1e9d661e0a89432aab33a54aac8d6a9f7715d42bc821f03e21804304868f0ae617642ef93c529820f0c1ef83eb0e360dbc1bb837906ca0c5c1398fbb0e3615cc2ba99869f7715cc2bc8a3d1f76510cb1d5987997632e46548caf18761f7c6314fbb9f766616a218cbb157e0c9463a5443b30a380c1968b129f775b9479d8fbf1f763d647b78fb702a2039402881f900e2510c3f1843908a63b84adb9974b30b0c8c1908b74ae835d0405b597f87d665f610e8726aec715cc2ba9763195165ee79a82391e7550dea1b8329064634f2a60c5730aea087ca605977acb60e92cbacec11f6610247dd54c187ca177aa5cd4c1297165ce75a8f3504763cc2cb8c21303dd65861f58726afdf5fbc7cb5931810e021439358ad9f263d8c11d8ecab14b3dfc7aa823b1d79613e10182071ea5612e1c584aaaffb3d6c7ce82b11e015fbe33e868f059a3eac7b38fcd055a08e462757c9840e038c14357c7883a0e92be1c5750aee13241de57bf9ea215f47b957858652512abb1ccb90b7a32bab77c4e309555b0e28f83a4ad575aac798563badde3ceab16c21327a9589e2ba857732c156662b985792f9955660e28cb4aa4f3d8c2be8fe2aa270034afc550f82165c3aa83d6c31ef9513615782b124854fb61f3846aa78b0fa439353a58a320fec312842b08661174a3953719ade357c2de8d64a6cb2dcc5b085bd16d14d3e35696492ab14ce606e814902f20692999c3e7278939ce739886aa61747148ed823b208944fe45a832712e14226194832d110541d623b93ec85730ae4376505f88e2543a753c17102da11e401697e49d4b4bf487d843925e92b2623f8ac89d231b1c23f8db29d0f01e403a84fc9d031ac4b1d8e6b8c6e586a731c187240e10e49074e51887242c2722d21f0b32482270fc04726c937e682f9075042207b26d9c05700b61382690c6872ff9335e0568e22998b0d3cbc24cb185b6079a610c05b2ec52dae30785ff314929de07980fb2bf529d6075975706f916862d0834d06962e9a2d0ccd7069e2f22182cb6b060a30840cd8e511cd6396470f9491184216846fc81c31cc60d547228a751a4252c406190e7069236ca53ace511cd6398c2d08df906aa29d453b816b02d24f0c72c8e1f07f6191c9d3822d30d633146b3862919624e0474881c526e25e04bc54e6398423a9c7438c211d02394473585a11bf22dac72c8e1f1cc634849d3822d1ace3a6c752832b28993a6e199986f0d020c5a731cc211cc63a9a740cea70b4237e419d83531a42398e6d9930b2f0a391272cc3051cb230840e18e6316d539666588e811cb202b45b54e81880a536272ccc2116d63964182819b06d6411a72cccb1080a16846fc83051cb23a0461094d916d602b40cd8e9b1d4a0cb48428a3b0662359a74dc5a11bf230845b583330e2642147538327069e359cbf68d209d0330845b583050386398e0cd8cb116d602b418284050a76391423184452122565c9074e5996d61014a6c8cb1015a0c14202853b1c8a118c22290869c73422c0bf914090d34ae4844817f227d16865b585a11d4e30841a38e3910d64c449998cb08bb725a4bf7825a8b43398c69082291ca239ac2d0852d1cb230841a188691c89168672285a11cb2176c72285a11cb2398c69082292be20cec6108869818636cc41cc29f10d116867318d211c8a18ec7288e6b0d8e36cc14f833d10721ef43dd88330f521684af88e81074e34846d988390f7e1dcc3de87ef0f320cf47228c212962030cbdf934f06ca065416d97c69d031b1c23f96432bb213822d0ce511cd611fc74d86c103c21682731cdb31ca239ac731852d1cb214243868c21067e04b49fa91a09cc739141828c211ca239ac29d8db3067e524470f8463088a0d5c96b45db96d63a6c2ed8e451ca239ac182853b2922387c231844525fa146c99c8ea48bb70c147288e6b10c21fbc2ed8e809ca3398c3898ea52a4e205c4318b6b1ca20cb46585339864a3942731cea7274a4ea47528e631bf23a9cb1385032a0e19c499c53a59cc637e4753881710e24e946d955078632) (q (ReplayFast.packedGroup 6 0x3eec417859d132e3da411d97629b6320bc19d8fbb0c02182434785750cfa36c4a33827304ee4d64b5b4db1905e0cec7dd8371133535967d5969105b26662544cc750ae637bc7dd857903b22a2469e499b8c021824347867d30ea0b34acc82728b3f16744178fbb0ae615d42cf871b066e17649f89875132f3eac16b8f7c90cf3d547b382d712ea3d422cfc5790ae607642ce882f1f7615d438d85d927e23eac16b8f7d19265fbc37b90028b3b3eec347867d0b3a318cacc837114b60b342cf8d7d063634ca2cfc5731b523eec347867d059a3a8a2cec59d0aea36c44cb899b0ae636a47dd85791aca36f434e8dbb0b7a1acc7d58f971b6e07740fa93590496219c18c8373272a3d3c430885f029e038c419881b3282167c1e486d09b6f16747cb882f0676180430482731efa093466d4d658e3636da2cec5730aea1674b758dbc8b3b16ec2ce8d649c0715cc2ba871f0bb116762b98da90d3a1804417833b0c1225d41398cdb0aea36c431a85bb06320dcc9ca886110be20cc40d8e030e3e197c6cf8dbb0d661b442ce824d1f1a14f479a4e038aea15cc2ec4d659d3e219a417c573105e36a46b28dbd0d3a15d46d88dbb0b7a1acc70185d90e3e197c6cf8e9f10ce0c641af8373272a3cf47e9885f0a7a58e2433c5731b523eec347867d10cd3a8ea258d329d3f15cccb38da89c0715d44178db10ae636a42de8d651b7a3f6c1af99671d3d35964178fbb0d1e15cc2fd85750af219f438d871d18c64fc42ec8d9f1fb60d7c1b4836b1d3e1be47518fcd1f2e3d3c0ea82cf047a023424a8ed12bd25b52433c2cd18c65e14699482f90ce0dc44174c938aea15e410781f0950b324c79b4979acc625da417c6090c02380c4338fb71f36380c433882f1f765a4cb788f9d1f0a3bfc7ad93bf007e0dcc79e814f01c625e49d38a8492f315cc2ba8d651abe25e4a1b56f190ce380cb498353150b18243008e0328ce2a144338fbb0d1e19f419c96b7aab20b42b49c6010c1215d49ac835f04e538061758e009f3718243008e0328ce219c7cd8fb72ab301142bc8577013a041401b4f9b9c06219c7cd9356a887020ca4b53578c0218247dbc35f04ed3e6e30486011c06519c54288671f763e6c7db80472e1d3edebfe830b32893e6e15586010c1215d42bc802b019a02140f8827306160ce278ec6151d293bfe300860904e625d47ed4e998e3e4fc2701ce9910ce20bc2b98e031992307c1af8f5a9c0720bc61d8a851a5615cc68d86150d3a219c18c8e029d3320bc61d8a851a5615cc68d86150d3a219c18c857903b2380e1988cef053e089cc5e4a8590ce0cdc5424c1f9a36071461d4a858af215cc0ec8a851eb61c6caac4a8586be219a4bac5750af2084c0f84867905e3eec60f8e031f5e219c751868f0ae615d42bc85770cfa0b34c3a8a3d03aa3a647b748679f763e6c347886712ea0baca798d2892eb3eec4ba868f29e633224bac68f1f3615d433e82cd059e4d6454248679f761a3c33e93571e3a219c51182ce90cf0da47c1886701b2037c77095b71d81219e7dd8f9b1f6e4d5c78e83691f06081c5dc8d710ae6357c30a869d1a7a25d43cf8867050125d67dd8f9b06d23e0c1038a231dfe052c4bc89750ae61d54a2187351f9a0f0c393811d011203fc09b544392ea357c2df8734a6af3edc7dd8f9b0d1e15cc2ba85790cfa013c16d81451ede07c40fa826d26ae4d640fb82131dc23e0c1668fcd01b225d46af94378b7e52a27dbcfbb0aea15e41558fb71ede07c49ac808926e65c327dbcfbb1f360aac2b9857905b63c747db8137011205540eb96f29f6f0aac7dd8f9b0ae615d42bc857702065bccb4d81d71d333f34046859907763eda701ce99105e1a3c7518e0329e630ec55183271991380ea1b8e03321e35c274fcfbb1d3d3a8e7dd85730aea15e438d81d90bb24fc474fcfdb06d25fba74cc82f195f15d433e8fbb0d1e0b349ac86010c1215cc2bc9599147a32bc74f8325064230ec65d82730e3a2e441b58c9f2ec63a6274fce9f18760cb4750cd2b0e36349274fc67d1f761a3c16685730af228f4acc857526b2180430494f304e631d45ee94430e361c741b58deb27e23a660cd8f4e995f1a3c6578b1329e62b3274bcf151e5e16647904caf995e3a3e5ba8e7f8e362dba657c323157d324eb498f32983f15d460f8ea3105e347c7dd868f0cfa324c7cd8caf059e61d4542ca23150932be2ba8caf0ae63a3c2bc81d928963592649c5750d1e53cccd287e4983f20bc2ba8d1f0d1e15cc65794f30e361f942ec93f11f9a0c845b44a89838a3d5252bcf9b1e6e05ecb7e967f1df520be2ba8579049607d441781e11ee20da41b5835f1e663dbc7b48a571d7208f40be8abe94af3dbc7dd8f6b0d1e15cc2bc867d14ae29c416781d9189e08e47a84a71acfe29b6039947294af0aacb5b96f0905f295c41785750fca3a8c536836b06be307c5388b68950b3c7416d8f6e94e315d4657832d1e76066c74f871f1cfd29b62ba85731d1e18242bc94f51aca32bc0ec998294b71824347836906e20c5a52bc5750af2092c0fa85730e364fc42ec8f7d03c23a7a417c575105e296c38d8e9e905f295c114829f28a65f744174a5b853e15d42b98e8f1d46296c9a58c9294b715d4cd24a578aea15e412581f51f7615cc9f8871b32de3dac7b8820b06d20dac1af8f691e66) (ReplayFast.packedGroup 6 0xda400b81150d1e19f41688f5d1f3e052c7c385c7007a08ec05795c511de003cae58730929f005c7cf814b007a15cc2bc8cb905de58243d980070202507c78f894f147a3f9a65cc5730aea15e49ac8f7305b63c7c0858137011207524a5c0171f3e052c3aa811e86c3005c7cf877b06c23d7465c82ab129532e600b8f9f2b323e1c103814b007a15cc2ba85790aee5a6c0eb8fe7011a575c68f494b802e3e7c3bc87530296047a1b0c7790ea65e92063c5730af228f200bc575018e005c7c383791e7e05244a58cb90ef60d849ad8fe69973038c0d283651f9e32be0c58c1faf623b921b0c0171f0e08241bc8f3f01c605241b0803d1a7a1cd21c3c2092bad005e00b83871297031c0bc85c79d860db6bd18fe2802f005cbd38ec2802f005c39f894b0b8e3b9404980af2b323d74120836c8b8f171c00b875300aa02741ba8f3f0292046407f810127863c7c545c07d026d252e06e83868b8f0aacb598f5d05660db2132c265019d0d86028998d1ee5031e0638f87331a3dcc01e80510fb607ec1bc8f3f02920d841278ee5049652c21b0c3612951031e1c385c71dca5e9c7618093002e66347b987db00a20d847ef873f007a0524acc81791eba5d9c0fc87350ef61d2c063818b183d031e0638445034d171e2e3998d1ee6005c3c18a8b1eba3b0c4a5836d86da3eca545c21b132f15cc2bc81d492970904acf47db9fbe125e07380db01c2252a1b0c3c3195d005ecc6803d1ee601445458f1f0282265c69e8731002e125c7ef4017802e3dcc5458f1f0282265c01e80511a7a1cc408083610496034c3af83e707b63f847ee97250182033c77240179ee62a2c78f8141132e00f40288d3d0e62125c00b8fde892f039c0728f87070f0dd479f4017951634f478f8f730f161f6c1b083e707b60fa47f08fdd1fce12ccb028599002e0ec21b0cf7315163c7c0a08997007a01443af8d3d0e621a0c34786890aea19f465c8fe12d420e1c7ee8361092d32e67b98a8b1e3e05044cb803d00a21d7c69e873102ce32e42588fe50a9613f265cc101028204cc1b0c2df1f9e0d8465c8f869a7b15d42bb83c3195e346c7f383cb1a3f0eec7ee4d1b843e4f12657c5730aea32ba545ca8b1f9e346c1b08f869a372a2c7e78d1b1973038c65c4d1b9ee607ec5458fcf1ee6014401e85730aea346c39883c3129e5cec7f34d1b829232e61b18f3e995f5cecb714c1f86c23f3a545cf73151609341bb8f8695173dcc3ce83771f0e07ec5458fdf01ce0a12545cf7306ee3e1c0fd8051007a15d49ad8fe7129e2a2c39880e315112a2e0a48a8986f23cfa4cbc1fb03fe3e1c17a8fe683c701440ff873080033c0c6498f730d1e15d433e82e9000256640f08f5d05a20ac456e40018002053c4bd400183c63c7c000897a83c7288c0f1497b86f63cfa0f1d59903c60b5c1b48fce92f316f47f3494f8786663c1e583a9af863f720f1cf03029607f47ae81b10562078c39c87ad05dd0bd62b985752e0d000600082db03fa014417a894f1eba5b940d881e30e721e443cd83a901ae0374071894b9dca3b0c7c385c7812a51da1d4c5730aea1ccc1e183a91fce170c2e38da0875365f41428f8680030b6c0fe80510d061a3c34485750cfa1eb43d9875d0e72252c0f48001002604cc09784b1030e3b94bd88fdf01ca507c1e183a8929f0b6c0fe85730af20bbc15581d887530ea41c38fdc929707f416d81e290cf09ec6498276905f3eac7b382ad1f9916fe06b80e31db5167e2de83048b3b15cc417859d10ce253c2cf833b1f7625e45dc8bdd322216fc4a54979905e167c433859d067e34f47008a88929f37bc19f8c1890cf167c2ce882f06763eec30086090d1e15cc2bc831703b2253c1a4886712f2297468d8d5f16c2359474c837106e639dc13b819b2ab25a0a433c5790b3e15cc0ec859d105e0cec7dd85bb14e6219c60f8cc892f320bc2ce894f06921824347833b0b3e3eec30085730aea32bc16c8a8b12f225ec6649371132e3cbc649950f04ed2a2e2ce882f05ae0b644a783490c121a3c19d85790b3e15cc18b81d905d62a1c5458d29197207147898f512a1e324c9ab4caf8af2167c2b981d91f7615d47aa8fab26e20714bb14a738c0218244ba951e929f15e42cf857303b216747dd8bb91832252e5c881c51eaa0bac61445bf8c0218242ba93592b6209ca2cfc5750af236c40fa8fbb0b3e1674417833b0c1215cca7a8a731b6e0b5cacc8f691d3e347c4a58d1b129e34ac2df8db10aea15e40fa8609105e0ceca7a859d1b6e0b5c74f8caf1edd16fe103868f0cfa0b241b98ef91b563ccc0a585bf29553a7e2ce882f067a0d245ee4db79b6215cc2ba8609105e0ceca7a859d0af207d47dd8f6b3342346c68f8db73352265a6dbc57914e615cc51e4a738aea36c42bc81f51f763a7c7b58a730d1e598c33e82d1105e167416f8f1902064f0c04882cd0c120ceca7a9989067e668461d8db70b76219c0fc83711efe6294b5a95b71db93a7e7dd882f0b3a19f434782d10aea15e46d881f505b20b5c5118f149b6f3eec304882f067653d42ba85791b6207d42ce89971d3e36dc9f84e9f9f7620bc2ce85750af207d44cb85731ed66684cd54db78cfa3eec34782cd05a215d42bc8db103ea598c2ce882f0c0217ec16c82d71e2a3d4402b815506e208843338db71d725ee407a98f69b6f))))) (q (q (q (ReplayFast.packedGroup 6 0x37bc0d64e338ae615dc1f283a50c0218247638427112637bc5618e332e553ae61f2997c8cc70f94125962d0cc63ddc127997d1f19198e125962d07ca379c761866300763ae41278eba9d8715cc2ba8ec28cc7198c07c824b2c5a01347b482511ee20d8c7b582071e3e3de4781c5631b41198e07c85730aee0f941d2804d049e095478184590cc63e1479f83631efd3cfe0fe8f1f1b423e4278fc3c92f593c0e2b983e50aea51041b58f849c5b15cc2ba85771e860f84b4b8de7074a3ad4202803b0126035405887410e7a1d1c064824b1c5a58b4799824f1e6a3b0e33194409c5b1d543e5804d1e9e0f2c7168f4509323bd4ae78f111d863cdc0a5820b0e693b0ecc68f4f07960e9ccc883b309625912716c3cb009a1a3433e84e32f5e12a479b96d71e620814bd98a231e2136ae53884431b5600047a383a70ae615dc5948e2d0b760f94b7b8e01166138b62ba8b2b0c0217eccc88b2d1926199a6d5ca71000236ac76190011bde03c47164ec38922127c6b284431c622cb26d5c00114e20e9c2218ec309223bfc6d5930e9dff1a0c34684d72b2a3b96b408b229d8715cc30385fb0aee10c46f783a5010e2cb4751c71f03593a7e7fd84b31e4d3a6619186ec9c871a342b985770cfa0e941f184a89c7f1c3429a4e33842609d2718c6010bf65dca6f7c0490d1a15cc2bb808b011201d40418165074a63946f74e2d8aaa06b26f7c68d0cfa0e7c254815d2e86049a6f3c5730aee0f84be34a7194e2379c80080010aea5a5c9c68def1c573fdc21c8fee9bdf00042488575271a1a3434184d72b2a5a046f78e2e9c031a74c8e4def8aea38b42b98e2b1c621a642de991d0e3638ca6f3ca711e952f1e2b98577012e109c5e3974a983f015c0858c1e9abf5a5c7a34a7194e20004346867d1abe5a5c2548f471b6f152c07c8da182ca06b26afca710002357c6d08db187b2662a6d5c6090d1e0dac1b983169b435e0c2a7c6830d1a15cc2bb867d1b420e942a784dd095214242a485308a9f181c2fd84910a9e059421880f103593686346867d010e022c1f197210951357e0008d5f09223d1a6afcf431e8a29c46d080010d061a342b98575271a3d0421c8d5f183e042c26e8f11096638ac7168d651e9e16f47184d658d1a15cc2bb867d07ca65da6afc57500024e347a08f4514e23bd42b985771d6a05fc79d8f470a12357c1d284051e8610e41e98ef5029a036c01e804d0ae615d46b2951103ee177a6b2cf430872036c0268f4f07a63594367836f1e6d35962b985751c8638fc2e095109abf0e7c2a386f70a4929c6000849f1abe35945388f469b433d0c7a2805700b6347c788943b1e8129c624f86070ae617ec2bb8da1074a29c42184da18aaa500a6b2c49f2001357e24f90010aa23d1c69ec15d28fd171e38a859c80033f8c2e380009a3f1a0c346805700b6137265cc6652bd532beac196b895130944b5a48ef82c21f6e1f384fc80033f9400085091fc5000665783050fb615cc2ba80010e2a1762000c7db1fce00047f086cf1f3e2a2438a969f1fc61c4c1bc836f0a4a3cfc7d9842111dd2a267f380011fc21f6c7ef87150d9e3e7c563853d151100060008fe2995f1c543ed4ac78ae615d4b574a8b82064f0a4bdce7d0b7a39d24bcc0b7085d000600084951e0523be0be8ec28fb714d47f247518cbe176224bc71506090ea633e83730df10d7638d8b4a85e70b649b7413380aa556200bc5750aee379a000cfe506ba125c0008ec31e7e3f8cbd183a91f0e038c00b8f9f05e6052c3a88fe12e723c7c080813302391d4608a868d0cfa5bba2e3c5471fc9125e24b855f1fc5125e0008ec301e20454346867d035a0db60b284aa80030d7400081791e7e05fc1b643a986ba0004bd38ec302f225ea1aec0171f3e081c1018f872b323d72000c35d002e3e7c0a580011e3e040417981190fb604ca179c0171f3e15cc2bc88ee826704040278fdf002e3e7c0a5803d0aea15dc3a887570eba507c1e196e3078e3f741de84b102660b6c4ba8f7280030d747ef80171f3e052c08a803d0d1e15d433e80570752171c3d98757092e2a2c772804d0e621e0c5638f5d05a20ac408c80ff0026071c0e58c1f1d8608ec7c38add00020bcc17a8978983f15e42bb804331fd2b1e1ae8a8b1dca180430485730bf615e4acc8f87147a4e043338f7304ea093c5634a8b80ae2a2c7ae80472a1d2a2e2e3875715163e1c1ae8fdf092e0ea402b80171f3e052c01e82b10232001c009950f0e62010c3c18ec30476071a545c057002e3e7c0a595991eba0ac408c80ff1516543a2e3c35d0fb6171a4a7c20f04c24f524a5c6670609171e01e835d1fbe0ea400b8f9f0296507c0288f73002e3e7c2b985c705aa3d7415888848b8f045434785750cfa4d6416843a987860f4c1e383a91fc10d860ad84c509f90d7600b8f9f06c23cfc1ae82af06db0dcc7d9435d802e0454347867d06ba0b441b68f9f0b8e000456745c79eba3b0c7c3823b15490d762b9857903b25ec477280170d1e045433e82cf06c23cfc7cf86070b8e3c7c1ae8cb92b21171e07c8157021606b4b2a83310aba4e7c0b8435d831a0d747e7436186c2035c60f4361802e3e7c2e385730af20d84477c2ab056207647ae45c78ae615d40fb820b040e3f9c7c3866307d217721b0c0171f3e052c1b081a5195e3f3c4a58741129e) (ReplayFast.packedGroup 6 0x5440a18f249abf12cc39b4d5b80a601447ba4cd39d3e3fb2561c1511337053c7d2494b81ca5c2a21ac03d007e3bda167cfff2e223fc2078c001086a03c416783731bde03ac0d6836b0ace0de430385fb2b6e033c0668431133600ac0938e428a9f2bb41848b02859f10d4078854f0002252c1b982ce92975a5c71842cf8abe0de41bd849f0d1e19f41678ac32e1a1d644a58f0e958715cc2bc952f03ad252e7e68f971ece56dc11c8ed102fe2a923acc5751ab635846b340f18a9e10d4078800112963bb424896971dd63b4c77886010d1e17ec33e837306f60de477082cf0cce3b7415796f48a9f03c4000854f0eb2252e24f8eec8eb3000407884350a9e1d641f2997d1db6530476e85730aee16ec300868d0c1219f425496f706d63b8c13b962d1db2093416b8cd91c02334a3acc4911dd9153e00083e532fa15cc2bb83a5086a180430386090bf601540758759129612440b284311aba0254109854f0195252e00084350eb2252c346867d0952157ca97800107ca1c9a4a5c3e50ae615dc1d286070bf6127cadb84308eb310d4075800107ca159cadf454f86d609ca21ac0f100023b5421a83e532fa53046af800101e23b544a5843507ca1c9c79b8f35040e3d0c0738ef5029600f42bb857307ca0e9402a80490c0e17ec2bc821304323ccc798968300a2153c7a284910862025401b80ff023a1d5c3ac941f2e364df416d97c31e21153e0288f3501ce3bd401e84e307a635942a793ee886b357c09984349297127c7a344359e9e3d0c1ea8ef515863ad40708e33086a052c0a68f3732563d1221ac94b1e62253c79981b11e9e081401f8049129e3ccc0768055013a543c78884351d730b7c1328f3c9c673d0c5618eb501c23bd47a783d512963cc4102803f00aa012430085fb1e6a199ccb989132a1e3c440a093b895872b0cac4494b9e8e3d3c7198f371abe12447a286cf2b3218042fd894a9c6715cc2bc821703a936ae2139588958f087c9c24a7185925a6a2a7c5730af228f4cb9454b8ae615dc1f296c286cf2b1c2f8436187b25b0a078c00114e20d9c1b080010c0e15cc2fd85770a96153c0ae849f1b560e9421880f1035a15d49c685551c5536ae2ba938d07ca36aa2a7c575271a38ac346867d0a9e12a42a486090d1e15cc2bb9403074a146429a8373261e0d5418b4e2d83f608f4127962e9b5738c46d5454f8aea4e342a78e2a9b575a7c67dcff908723fc22a7c4910c0e17ec2b9857707c60e942a7843096732b84594cacf06122b422a7c575271a307c2a7454b8002152c34696970cfa12a407c8ef891d7186419194508eab024cb5a454b800215d49c6815d1c6600042b9857707c20e942028de70a961d04bb387498aa63b3a2a5c001093215d49c683e11bce01242a9856701f211ac7f78ecf0a963ff22a9c5531a79152e06a803b02ba03e402680bf0c0218241e4854b2f663c7c78c96d726ea3c4c78a81b10e923b0c10f82751e2e023c11d824f11d51d2678a878d1e5e581412782551dfd152e0ae80f90ae615e40fb808f00b2197c0ea943486c315d49c686830d1a15cc2bb8f4108723d0c7a583e12d2e379c1d28eb5080a00ec06a97670e821d54a14836109323d141e48a231e22137425997b3028e2ce40fb84ed0b8a1c9c7a743618d1a19f477a84a92b9e152c1b08f1086cf29c41b387489587109c7a34749800215d49c6857300021d241f285750bbe02fc3008609043a084c7c48f7504ea093c56147499b623fc42b9857516562ca42de8b2e8bbb4e347f4436794e200046d58e2d0bba0d9c1d38601017e18242ba836b1fa61d2464999971eee09ec12a8cfa8e933f4c05f86010c1217ec3338f8d04ee094467e43678d1a15cc2bb867d07c25a5c1d284050e925d9cae087410e7a1d543a395bd1d720d9c2548ee51dfe0dac7c28f011f3a5664bd28f5a9dcb03e42b1834f0b3a1c5423543678e9215cc2bb83e1074a1014bb3873d0e8e56f4ae080f92d2e1a0c300836706760d3c2ce87110aa63cfa1b3ceb91dca0d9c77fc37506c63e121b3cf7f06ce3e72772c4991d721d242b9857707c20e9420297670e82035401d83a700923bfc9fc8ee49dff01340fb8f1f1f220d9c7ea4eb98e9215cc2bb83e1074a1014bb3873d0e8e56f412587410eaa1cfc06a803b009a02fc2ba8579049e3ae4a8381ef042208340fb8fab1ece3c7cbd28fff09323c3a75cc0f92d2e0e9c346867d079608243988eb9022a12a477cc5631e7d3b961f096a101f25a5c79f85531dc93ae609f80f92d2e4f6475c84991e7e154c77f4eb98aea15e477c8ef303de08440a28efa9c67565407c86830d1a3ae23a4cde701f25a5c1d3804d0d061a3476883cb06f63aec06c82090e92055caca8e331d623ae624c84d70aa606b2719c15701f21a3433e81150952158c0d647499bce3acc3a48eb10e9b0504c8d47499bce3acc1f084991d925a842598b228cc71e443a645dd87ca177406a80d90cc6379c7618eba8bbb15cc2bb83e5074a10142ee87412ece1d24331c5730aee0f941d280bf1d8e109c6f788932e5608741098e331f1a093c7bb45dd817e198c75c85dd012638cc3a4d69701f2159c79f45dd817e3ae433185730aee0f941d28405009a03243a4873f016238cc6f3865f0eaa15cc1f285750bba52ec0fb82191d7a3adc01f97a51e3e3ac424c8ec89e7f)) (q (ReplayFast.packedGroup 6 0x12c400096971fd212ccb228f2286c30004b4b80f1059f034c4a596e1012a5d2a0d1c15109d6200c3ec81a301ca038c4a58fe91f1a0ecc4a79992834713ac4048e31075a3fa209cc0010aea4e3407881510002026cb4b96d503463b447fc80e52b4e3fc4029803b0e621d4c05a849f0e6e3c3c25882cf2bf2056407f813883473fc402980f10002026cb4b8ff901ca5b540a895a7093e3c3c01e873c816b000404d96972b4e03c42b985771586068c05a83611ffe3fe476896d501ca127c2138f0f074a00f41ec8ff100a61cf639b8c1f059d0d86000809b034602d40788ac32d2e569c2b98577093e0d847d28fa31d7a3bec29e80e5084e00f41d283d91f42014c39b84b3183e3c621b0c00101365a5c24f873d034602d40788ac32b4e0d8402688770ea214f47638dab1dd10d8604d80010492026c000969701e21b3c1b0853d178e3b1a1b0c09b00025a5c07883610be203944a5851f2b123b1a39ec6010ae617ec2ba803d086a3c24acc86cf0cce1cf243bc0010136068c05a85730aea01343a886cf0be22944532871f0b3d1d467648dab1dd50d8604d800100e21fe4bd58249978e3b220d1c5730af207dc0d1820b040a07547aa41a383ee15d42bc8fab03fa07c47be40b5816a03c406e800101365a5cad381a30492127cb9b8f0e849303c40008179093e3c3a0d1c09b01e2000412481a302f2127c77d41a38002026cb4b8249016a03c406e803b1586569c0d1975f1f41092605a80f11586000404d96972b4e09241b0849f1e110d8607880dd007600042b985770d9e17c41b0849f27d6014c7824249816a03c406e803b1586000404d96972b4e05e40d182490d9e22bca19424984923faa0d1c5730aee0f641d2851f2dbd02d60788ac30002026cb4b95a70aea5b24b6a80b52d8e068c7d2820b04923fac8a184d32bfe3c92124c20b01e205e406e803b0ae615e402987310ea6047cbd282ab03b23d820d1c0f10002026cb4b96d5016a5b1cb64853b01ba00ec56195a70a7a3e8c367820b0a12068c7f4805300e21fe427684b10a61068e07880010aea450c26995ff1e4502d6000849f013703c4346867d10ee12a405a8ecb02fa3f0c04d8249016a03c43a881a103461a3433e8001095215d401d8ffb20063e9c1eb86cf041604cc776804d00e2507c3fc87b309da0bdc155938d2cea334a3a8c0b50d1a19f425480f10ea200ec06e817d1ff63f0c0a8813301363bb47d3804d0492400c1eb887b8d9e082c9f5424981e202d4346867d000221ec1f084a902663bb4049817d1f86026c7d380dd0ae615dc1d284051d8625d45388f931ef6613c7b1824f04765314124475190ee3b2a39eca630b3e293205ac87b016a17062b985750ea102d643d88770aea15e405a808501f607c445140b581e21cf40a885730aee000443d83e1074a1014346867d095221dc2ba85790b8237bc54581f103ee3b2c7c98d1f2d42450c6b396a7026602d268fc67d151615d42bc81f101121a342548103026d2a2e2e0887711473b2cb6680f110ee37bc39e81510ae615dc000887b07c20e94202868d0cfa12a4024857500762a2cb5091431ace356c398873f01625d9c04888a3020a4f0a451c0551dd9170639e88770ae615d46498db100ae016c68f88a71146225474b82cf096617047198ec49b63324c000887b07c215cc2bb83a510ee01246d88ecb1c67324c078873d02a215cc2bb800110f60f841d284050d1a19f425485750076037454596a12286359c6ad87310e7e5d9c0998eec951703c406e803b02a200040248a8b012202c439f90031ef60f5c0f14db18d1a15cc2bc81f7286a63940eb40b5807615cc39a80b50e8208ecbb393811dad35961048201040e3d9cb6b8faa8e7b15cc2bb800110f60f841d284050d1a19f4254887701e23b246d8873d0e8e35947618f911d3e3bac06e89751ef2093cc9681871c653a7e346867d026612a2719ca231e493596346867d000221ec1f084a90ae615dc1d2840510ee3b2407880dd1b621cfc657803b1ffe35946b395a51ef238cc0f14db1aece36c2719cec90aea5afc56182c52dae3efc7b08241156d359643d88771d9232bc7ff8feb01e215cc2bb800107c20e94202868d0cfa12a46b28db182663baa6b2c0dd007615d42bc97670e8207c40fb82111586575a657cdb1000121ee7fd80f11fea039400085730aee17ec43b860708620e941ec83c31c865a740a8887b09d62024a14877b195e35947658fed007605f40298fc3283e026c1058fa69acb03940d54caf800215cc2bb85fb0c0e10c41d283e5200521ee00085730aee17ec43b860708620e941ec808b10f5291e75b96d71d7921ee7f684b1096604ec793487781e200046f3887710f303947fa48778d1a19f42548d650002379c0788133183e59fc02d8d1f2db2101443b8ef1059e33ec4f0487780b6307c6b095a72d3a21ec2e487e30ff2114c7f98fe91e4612cc27545c9809615cc2e485bd0b8a21dc03845c9809615cc2ba8a4710f21724038487b80b6307c6b095a72d3a21ec3f187f909e23fcc7758feb0872113243dc60100b2012c60f8d612b4e5a742fd8caf0cce5b3443d8070995f307c6b085730af25f346574a8b80ae2a2a657cffb1ec632bc7934e3187a611349f484ea9acb00041f28d650e4e01dcb3f4def81c6037475d4d67b32a3fac1eb8ff09ac3) (q (ReplayFast.packedGroup 6 0x1d2475a400381ba035c00196e12f623aba08ec1b100d601a43c887870f8e079cac782eb0b95000ebd3800281e315d42bb978c81370fa476140958f1e04ba001c0e301ca16fc6f78f8d012a5ba47c94001800203c409c8003059e37ba001c0010006124404d8f272e72400204dc001000612440f19003023e026c765824901e257fc1e5811c83c7000400184910932390c04d85fb0c0e1704218411f8002000c24881391f2617ec24c8e430c0e026c21880b508a2346c80140b583ee082410280b4823b03c400080030932124404d968f070e1d7c2fd8e430c0e10c412484050aea078c08e81012b9e061c3ab96a90e8612c4bb391431d890476000800307c604747f797c31e55047644397391e41026e60f80011bce03c41248149007a04e4001849101361d5c7fa8f931e4e013c80088871fda0f1ca0f8209040e400ca608fa68137047c0788249029200f409c8001000612442b98ff51f263c9c02781012b9e400408e809b0336221c1558fed078e0eb4a0f87632e120dbc7d382b105b63d8c16a8f7a875b15cc2bc81f70402075c7b143878002000c12480f10ea6124424c8e43080a114cae78387183e3c9a1c3c00100061244765411f81e209240a4803d0272000400184910932390c20283ad1bce37bcb47811f195e13c43bc877b08a63aec1c38ec489e303c40008003093212441d68de72d1e04e46f78249029206aa08fc0f10002000c24c8491075a379cb4781391bde09240a484f10a625d14078800100061264248968f027237bc12481491c8610143a98453023e3af415582b12d363ada298c0f10002000c24c8491075a379cb4781391bde09240a48e43080a3b44229974489e30eb468d84f088a71cfc3a99513016111460fb800100060f8c10387271f550eb61d684f108a217ec0008003092212647218607086203c41248149007a04e42028ff5183e0f547c98f270412114c02793e689e30004001849120050eb622880f10492052401e8001000612441f185730aea177c0fb8213271a356c1d6873509e20f1c7fa44f18002000c2488fec875b114400080030922126472184050fee0eb422983c71fd9114609c80f101ca038c7c641e380065ec477388871ddd04e60008003092232bc7f680f10002000c24897a71d9603741f185fb0932390c30384311d86400c1248149007a04e420283cb08a23bb4bb387410e7e575c0f1820b1ef666347d344518002000c24883e30bf6126472186072f4e10c476190031d960924078804900aa253ca878f7b2d0e3c9a21ac66508d50eb600083ad00050ece1e3941e875b12447fa43618796507a167cde70006124443c80f084930004001849909223c2a09cc0010006124424c80f12f4e5a3a04dc00100061244078817b1f85000e000800307ca15d42b993db0002000ca60824901e2000404d96970ae615dc00183e5074a109cb708405093e5bdc2a585bb0aea0b3c7f98f091d923e947bc8f91007a05e4103805106c204e41e3938d1fd50d865a78e0116ad0b3e000809b2d2e000c1f2824901e215cc2bb83a5084e5b8424f97050a325bdc2a585bb0c02182434785750cfa0b3cb678361075a0f4c39381f7043232bc168835f076610d46ad82731c024fac6078d9d1a2639f46ac82eb24b90ece2b98575145a397c5178e7527d61cdc82f85c70bb10eb676381791e0d0d8629e96c702f23b1a167c00101365a5c001854b0b7603c42b983611c022d3c16783ac86c315dc2b980010136000c1f296f70a965a5c0788b5706c20eb629e8f8c859f03c4000809b2d2e15cc2bb800307ca0e9421396e1080a152c2ba88a1169e227c167436181e2000404d96970ae615dc00183e5074a109cb7084052dee152c2ba88b711662d5c167c53d1f463b1c103813907921772124c975000502d62b9857903aa3d4a001c00303ee02d42b9857903aa0922132c0ed04c90926cc694348007000404d849f0006000404d8249000603c4000809b2d2e569cb828f091fe6039405a8caf034600f439887532bfe57e479280ff297904e6000809b2d2e03c424f97052d8e1cc40bc873f01620034b8140038002026cb4b80f1059e03c4001853d016a000404d96972b4e32bc0d181510ae615dc09c803d0e6201c439f87530f9e0d841d28087075a0ecc05e8ec687673fa40bc95f92bfe047c00a8f2305560ec4b01999686c3000404d9697195e03c429e96c90a760124341868d080a109c76381792ece142477480552a1e1374298413981e2000c000809b2d2e127cb634003816a000404d96972b4e32bc0d1813901e2054417485730aee000c20283a5093e022c1d9845106c21cdc25884f102765b12278c1a302a20ba41b093eb0e6e022c25884f102f23b14259813b1d6513c6b4f871f2d61114604d8bc7000111363a787e308a10ece000969701e2252cac496e08007000404d969701e20b3c04d80012d2e569c05a8139195e000c0d180f102a20ba41d9844d06c201c43f19697093e114c783444d80025a5c24f84271e0e3c1421c95891da50ece04d80012d2e569c05a8caf034603c40a8803d00e21f8c39b845307590d8601e803f0076291c75841a3b31a356a001c0f102a20004b4b80490ae6068c1b083ad089a1fdc3f1942909e21724001849f1e0a00f4038804d2d4e543c77340038f96575c00183af0b7a28b428f89c6875b) (ReplayFast.packedGroup 6 0x152c2de8473050619544f6890d0c6e4f3c97d8a1d06320c8c1fd98a30fc91956023932b0b7616f423982830c4a0a3432086670886152c2ba86550f1e0c244c293cf13011e3e2a5878f13c623fc4d28637274e4bec194895e8f1f152c3c793cf13c91e3e34c854b0d624c5c9e794eb0a7e19dc47d89a10d9e62e49d3895a88e7189414686410cce110c2a589f914d218dc735857510de19544c987ef14520c241fa89b5087a08b41a984728ecf18dcb2c47518a9627a414193ce8e9f172454080472656293c30a807b0086012404089f5279e289c28c83fb2e2a10a23a4c5c9008e4cac3a782830ea2279448086370ece1d24356896106524bea3b3c519279e28623a8c04726561724024874f05061a5c35880450ece1b4427184a70ea2146450d93cf13d11d9e34b94e08ea3011c99582830d2e0114024939d2fce217c42c881b26324d5473589df11f611dc0e284ab0d5a256a3a7c6b1008a012451f8a53123227e434c8e6b10de21b4a22881b2ad61b449aa897109c6285435694608e87011402180490e7b147c253856108511cc603e80450092020439e45c980fa0114021804901021a9429184a7095a10a423b95d08a97152c53e854b0b921ab435289770e622a322e4c54b150e195c52c8699123e19042ce85c913b619544fe8a2b07ea1d0c54694fd29911d2603e80450092020425384ad2566585a3a1c07d008a012404087190a461cf62539617095917262a585c90e362a322e4c54b0cae29642e48a2b0e6225dc48f8619150e1a649d389b906463a641138859280e4d1c42b47318a962a1c32b8a590d32247c4cc829705d662e232bc04700921aa431085948cab14645b593668b93152c2ae8a8d08f2247c02280490b92145425686ad12ee071445e85dd8086011c05690568abb11e402280490d4a15722e4c54b123e2a1c521953b10c21fa44fe8703117916fe0e2904a8acf08f4916456389ca1ad436a455d8a3612b22a5c64700f6006c1ab854b045a15741b880cd04ed15762a58045003a006c02494f3281205bc34086910a1212b22a5c01d003605b22a4c71514f114c68bb85f532d513c630d94a688a746fc15991de88a31a4425644358cf61a1425643ad803a006c0b743a9a8c648721c3c14f22590a0e30a861d120909be34b9650838f26044fa82eb12b5018e4c9897105d62a02030c0ad2091017e1dd84e080bb011402484f3094d002e351985a8013014402691812166002c004805f206e01843128629270245c4031805d2311018e076987680c3002caf980610c4209bc03191b300a2460400580610c424e048b8805f206e102447c89cb047615f48c486572379018e028918100160184310938122e2017c81b95f307b6197432a8c7b231246f48d3823b0afa241a030c05f206e244c4e880ad1151017e004804d2dfe42ca004c051230201849ac9171009a42cc1309189001208ecadb90368013244c028918100c24d648b8804d216609848c4824b00160024002805f00c6014c31286232b1240dc11d890f0506246c47c879f0f3a1e1439f81c7015e65e443088330e2a61e4490406180a2460402690b304c2462400595f30b5646f403086250c424e04ac49171206e08ec483857d04df469c050c3d918f501860289181009a42cc13695f10142468a005c04d216601448c095f31e5a3cac005808701da03bc030826b04da09bc8d186112e4651ac33395f10143200453f834d11b5018602690b3001603bc074903701da46240428051230257cc0f991f70b5a16ac8b8866700bb08ec489400b809a42cc02891812be63cb41c380a0800f01740058009000e001402f82b302fe0184b1840a1819600bc016809f01424e0cc2083ba870f0134859805123023cb4795946d01990dd6127828086db0f54a5442cf810a0224b5180b68493122c24d869283cf65245b841e396022c3c04d8b130c6e1ac437e886b0d521a94a0a8b092a122c4204dc7151619019e38f8b0c802f17ec1d440138026019cbdc84212b6e005c04d411f80020e2c346867d0949026e7c980d91dd9019e033801786f6005a033c0132b6e5be476d80db1f19005e0098003002e3d0c07397a71e69005e00980032f463d1a009c11f0026037c06a8edb01a6525a009c11f01aa000c06982490026324c1ba8f111daa3ae479940138492047c06a80030026253c1ba8ed4802709240f3809b03c606c400b800300ce01ac0348001059e0dd47a28f3333223d041bf84b307621d9c3f080132e310b3e124800306ea3c42124c1e70136078c0d880170006324c124837b1e6e15d47a28f4f33221b3c6d6424999260dec54241b18d061a340d884dc83cf079c08f41e3823e078c0f3c0e100063d0c06f837b1f19078e0f180d31b420f9c0f1811f01be000c06984351e69078e08f800303c6079c2b185571e8d079e07080030aca3d0a0f1c11f01c2000c341868d03c6137426d80f10aaa3d0a0f1c11f0006078c0f382cf04923c442ae8f26859f3d142ae8ffa849314ec06f80d50006019c03580010ace3b5479a8f410136253c1bf84b333220ec43ec880309d5079e08f80e100063d0c7fa85491fed078e2ba8577078106c61ed96a0827305740d6411f823e000c75a8ecf036204e42a48eca836300041c5868d0cfa0db209cc0031d6a034c0d6411f823e3b1c0738ebb00060dec75a411f8006)))) (q (q (ReplayFast.packedGroup 6 0xe449993d1126100e600e88e9124a4ca443087950fd20ca443a861b008a010c01c8047110202b474685dd203a090c2fa8515022e08242068937089652a2033c461048e24144768067272a216498c93e111e5091e23082470e9a4ca442c931927c22622123c07d00f601fc0409089044a18e415b86db00fa01ec03f8081272a20ec4309445048e02b420385831105091e9ca885926324f844308795056e089430d8247038a254a230c01d0cae1d24290846111d1148615b86570e92186c31c8521120a26a411283230dfd14863a485210d3a351c3a1832d11191d0e34e8d47272a216498c93e112f90ade15b875111ee23ec32b874f05061d0a3a8c2b712211d0e9e788fe8a431d0c47942b7803a011c15b85211282273c9958a490d3a351c3a489ae8dff0d1437f45218cae00743a4852108c324ec49589270d3a1182290c6570c3a1bec31c82250a421d3c3a894550f1f0c8c37f475193424f3c4d2474f80924e92290c9c911d6267a15bc61d003a148435e82b71282259c1a586390d3e625215bc01d008e01243a8874f0f9e4ca414b82eb0652217c42c87a510364c6415b97d127c207142dd97b712751d3e4ea878f0e9d14864c587cf0652187400e85210f1e2754c41892c8a434ca442c93190a42275473589ba8a434ca442c93190a421d3a3e7c61d003a01f403d807f010224944b5863921124bea3c7c51f25651d4634b869f12d51d3632b89648b2318842c84749808a011c3568331266d164602380490b211d0e3568045008e245c1848743266e23d23a1c33111e919ce9a39319068e19ca230c6bd08c1172602380490c5216522aed329287e160a2a5c04f0e991486735898088e71ab41b79648875b18844c541c7935e0c244c54067865621fa02ec321115900860218047009248d4839823b24f500762e4855d003a1f3c354852114a607143568473116a02b403e8043008e01fc17e8063209100762ae86a90d5a17242908473003a010c02381c70672008403389a90b7e2552010c01d004214542ae86ad0b9211cc02e95b312bd017600e80210a2a071c2e4855d0d5a148419c84730d52010c02395b3143616fc44b40218b9211cc30f855d0d2a1ab401081c70a96216498c86a9003a01741d6454ba6521bb41918954875b152c36d83ad0c6e0fc4a3a89a3140e089c9ff883a875b1e3c2a541c78a9600842ae86ad0d2a1a0423985c90c3e1ac400e8045009253cc18c86ed10be216440d9319075a145425384e30daa61fc0e3473d84ee4e441384655936a0c244c9455d803a19542ae80210e7a1d0c38f8a208e87152c82f871f14191cf600e85210e3e29e232ac045009211dc27984aa8b93244438f801c8abb011402484790a2a12b2290c71d00390086239801d0a96008428a8521144e1d44540402188e6008452786571cb1008600e847300422a0438c8e58804311cc30b857b003a017450884050a961a7448b802128f2289a010c05d14221aec022802108f263f44fa86ad0c6e3a244b54473803a0114021804908e61cf44ea4473803a11cc3a189c90cae273a239c01d008a010c024873d0d32152c23984f30aba21644e7871911ee275c30c939c8abb26fc2a5931928ea26ea239c0450092129c28a85211386275c30a93cf13750076239801d0e9217242a5897f0612267c9d389570aba275c14b82eb0d3262e447b455d803a11cc38d89ce803b007432a855d0e362882408c4ab08f21492401c2eb052e0ada398c04f293d19562e487490caa1cc4239807b0102119440187490e6200742a586ad102254ec42c93191cd626049d38309134120460228049145227e423c96ef0fed200e2a5807d008e01fc4018811123227e40e2844505fa018c91b48118a9654ec430885f10b251143d293191cd623ec19485831302071c14b96849007256c4b887cb9cd64eb4a9d46558e6200742a587490d6217243e58e6b13c623ec2ae89f90caa5f9c35681c512b51f8e0e297e68f971a6443698c310364d543e588ff140211dc3f147cbb18611e42ae87e312311cc600e8a190b921d244f2854b0aba28fc3589956803b172430b87490d32152c358856b08e61b6c00d802109fe0fcc00e873109c6100c4f286371cd64f4451b886f10da28fc32086231052206c37082230da218442de857514651cc62a589e5008a01241f9863727a2204451f8731140500761f987490a961f2c00e84e309ca200ca828e6a9007011402489f913be1cc63529460803b006c27f84730042100c2a587490f9600743fb89f913e21a9439881750c460d4ca08868f0dee52ca3fbd32f266239aa3f1c86f10da511440d8699008a0124ab586d109c612ac3e7c6ad0d4a25c23e5d7e10b911e3e4d0830913011d2623985f113aa1d2422289f48e93152c23985c90be21d2448b8a8113aa1d4451384792a12218c41088610f2a1fa430b94470d5a25ac0e28329115a3a34056991e8ea34f444fa474988e6275438d8e588b93152c37d85c90e92293a2e4c54b0df617243a4c00b0cae1c8232ac6b1008a012434b953b10be216440d94070da24d5427184ab08de11e423b94711401172623989c91492172438d8a528b9354ec42c93190a9639ac4f444738a961bec03d8043008e0124040932b0b921c8414686410c4a1d3c3a485bb0cce11cc5298751143614641fd971488e716ec31280472656) (q (ReplayFast.packedGroup 6 0x15c03b854512e61f3c23f883b09ba1b244ca82fd14d60d3417597d1052e0b842cc92a290771a6c27186d505d626523e7c07500b6015403c8537142e13f427292f08a8b1d943a485450a6e1bfa2a2d67900ea00940148057105615143e7883a8a8b39ac438882110de1fbc31b8075004a00a402b854509c620ee093952c90570feca06454580ae256422294650a8a061c0c5835f233d1f3e271802700ee1a6c74085bb03a64eda3b2c7490dca234c4f386370dfe14dc3b289c50f9e28c42b986a90be21ac4c3f886d10d6505441d84e3097a0a543e58a410c4e59e418c882b12c61a6ca7182eb130d20ae415889d134e2104481483b8be2271401480572a5a261c18489a700ea0094093882b2a762902415c3352cf11f960a8814f0da91f3e01480790af60e943df84e30be21a6451c8e8100b601642dd85bd31aa28d23dfc47f00b6015ca6d867b09b91e5605b98548ecb28e43128a6d30a91d2629a87488ea346ac21c91b28e9f015402b874d8316062485947498dfe015402b88cf21f646e40c3818d2802486a3a1c05b00aa4844860843924111bfe02d80551d491b5e1f283a30bbd195e00582312f1d19560718189049a633c12681fb2bc90b4635682d08bbb056409b813b09aa043a2e4d469019e03342358465013e1904bc8459180165b9a2a4d40309f914861bf83c5072512d601d80e10e6511ce097876506a1118604b850902dd112e37382a12cb90eb61d584b4856b021c04285e085074b44873843925a9095e1f38cb8848f00f401d901a82ef0944127926e8263435c866824d21cd020614b82eb038d01fe017817680fb036406f901680f7051c0a292aa80cf30445e2834117a5018e35682a505a5017604b9811017901260a38130808f0cd499b40458f7e4e6c40b88650a0e179c3784021845a09ca00fc00b00ae50f200ec2d92e11006e0208409079a531a005c01b00160a5423996628017002c00e807d133100760228021003e0c8c00e401f803a01141238020803b01140338021272a21649a3804910be206c02382e900fe007400f81ed0d3a32b435b844b0da5012600e8943195a263a022c045004254240334045803601744be89b10d6e0074495800b1372011c174807f003e07b401080670d3a15ac36c86ad008a0124430885f1066206c42397db08de1f94c1485bb2dde1b5a023c05d0016011c4dc8715135d011e00d8047008a0b2c18c802100ce018c03d801d001602044a6871512810206a2a833d00fb1c544c5407ba6960c02033c05d00ce012400d89a9008e57d431089ae80cf01f4010801b008e012403d80672bea24141918989195a4e6c4328a4f2e4e0082033c07d0042006c3568067120a172447988f7122e0204123c32510fd020665693a12639019e03d8021064601f40408cad27362194376869700ce293a040c3ad131101f600d801d008e012449d95f50c42091a03dc0210036011c02486132bea0a0a033c0470092006cafa86210042018634b830480bb1d2400d4043a16e09548e4402180ba002c2a48a8c8037006c0308047139e0084021932b1491010e030805d14f201f4bf381c51221008603084610036273c182801d003e01fc2dd80671492095c010401b80c227c400e80611282177423080610036111438b8a36803701ec030801d00fe0a4c040840508ce006c065807d00860ad4290823b0b22405215ac61f044a01ec030801d00fe0a4c31d8081080a119c03e805d008a011c7c79123244e3e2c15a82b3304221843768a788bbb01844884591803a0114021801f008e409482990690562093c6fc452180c201ec040840508ce006c00e80cb008e431c06188d888c301840058a7c881b183c2174407831606348aa407d92ce0186203840d063201f403f82fd0e2a195c005801d00fa01ec021804700fe02044a68a871332247c45e93e508c20bac0e2806113b51186005891f044a0174546861d00924e94515805d00162a344fe932929ee2182225c00b003a25342dd85bd305224f2206c00b081a1c54543440d8016101c38a891f00ba002c5468329003a253403e807b003e011c03f808103da266417e82eb2462496c0e281e127ca1644537440780161c544bb425783da60a2121c22904ad071e350956280bb1c4c02e4063803a08a411388e880bb002c38d8a7c8073078439540218b7a2982005c063060a017401c800b00c6071c20383331492018c010807f00fa0bf4021804712ce24440e282eb246208f4824402180f6018c00e807f0526090c9f0886d103601f417e86b112ce24441758020838f018c4c5405d80c61d240e3805c880f018c18489ae80bb1d241218639122e263c4d8805d313900e601c806314f10e3e356933680c700e41c7871b081a101c4b8844b0e3600e40318243116a0d7c1b9882b0696264a031c71b007210342038971071e018c225c1c50cae294a031c0390e361034203807d008e01fc17e80632461103601c871b071e01140238319150210344b886ad266e1952206c039055644fa203c243071e089431c80390e92264c3e089b480431a640238021244615f4369438f80721c6c48c42b78a1a05d2123c01d1281090e00e8039128e1c6c4a04067808e0124c1b403980720c1434b82b72916216498c8e6b13e100e632b8461056e0074033892511d224ec99481c510c251142c1956b071e) (ReplayFast.packedGroup 6 0x8241b6409583f657943a580c5001a003c04a495982e660b24abc4c52cdd255634388978dca225a4a9c2150599253e438870110e2501431b86bd2af2363443894050e3621c431b88371b1d2536845824124910c0e33b830292970834c1e4947813202e24a1c3e908d916a62d493589283186c1968d111d1924f61ce8123006d24ee093803103a524de475838891e318a4373861104660e6c01b488991120cb44784933a11e418c2cc90989263025c0b6492d807600fc8289055096640b241ec3e108cd20c641e883128e9242e079829280bb020c02e48b7869622da452c71f060906160c28a670e36297a0c2c03b007a242c30e88a5065a24b437688630ed60612496c69714c51cbea9d872f2a7924ae082816c924f07cc0fa808d006a0eea005c00b26652496005950e9243002c69c491f8016308248dc00b1d4d246600598e4922f002cc31491380166322488c00b2fc90ede00583b6921f002c996445580161152486c00b2fd1117e005845e920f002c9fc490580165e62481c00b2f1d05ce00581729203002ca0b48ff80164d0a47dc00b29f51206005848091f3002ca4948f7801634b2241c00b090523d6005942291e7002c9d548ed80164ef21fec00b07f90fe600583f891d7002c9f148e980164f0a473c00b26e9236e0059376806f002c01b408f8016023a46cc6e70dca05c246bc1471abd227e31c889e916f078445b48d5847a4ee2469c23d0472402a468c23d0472414a466cc6719060c9455648cb8d1a638c00048c98c2a1a64a84995927bd22f63719870916f1cac41898d6916b521428148b38336486a345c68d0d0a1a2c33f97f0915f002c1f393a2825f051409748ad865628ea41cc33f107122a60768a748d570dc435543b380a60eca2a4c1650a910dd606c837491470a849a748a18d2234823b8c3430ee1166e34c859a913f1aec58548978d5264923d3c69f31711a8635087a68caf028c32b488f82ae06b2441c61d1d310e1630183848037050400d40478d5a011a003c241000d21e60fc976490ef0354c96485b8d5a548a42bc6ad2a2d0b3635682cc85a71ab41694009809e0022425c52d1d212106312963c8fef1ab4b3047d18d5a530a3dfd79f26d91e5635697ea8f270d3c9cc47658d3e212a3a4c6dd30891d0637297de8dff0104b9e411983fe1e4a058c00b07d60874a11401b82020462008c4090fa21d0405880050022006a2c3c6ad0b0d0ece07283b28aff0cb41948ae48a8b505498882992c2217a418044239172223ca9d88b085071b24c214029805227fc4738a450e9221dc4ee83fb0506503452e42838052291447389ff05062a3c03a8073035a230442d819b1082220a141c02905061e544ee4283805227fc4738877148900a621187650e9200a403c8545050615fc46683a50dfe14dc3df84e30fee23822bfc28311ba108c14188d50f2a238c30a869d0e920fec2a2805b00b21894215838b11c239ac43794450afe16ec2de98d511ad0a0e2a28857112e220c141884180aa2102141c7650a8a215c3a4842310f21e541fd88830dca016c012802300aa061c0c4853d0dfe3bb487b93fb050614dc261886b282a227c312842b09120c440b6489f94f65424525489780ea01cc0d6488d80b6015402b90a30872457a43cc54510ae21e4441c05b00aa015c440ce51235121e643c87650a8a01d40398055035a223c0cd8841908242fa42bc8570a8921fe0c5818d22c121e63b2854510ef111442b48758cf619fc26e485780aa015c43a454588461d940148079119e27ac2a289fb0f2a0e944de88cf00ea01cc0d688932db2066c822920f108f102490147958e9201cc011862b0f291516c61885688471d242118545108e233c4ae869f10ae21aca0a948b105626f242bd5691305211e423854508461d2437f88570a6d21d68d8884121e5215e42b882b12b1215e02d882b13a663144e68d4d10d65054aa3888e908f1d942a2842300aa015c22291b121e62104464869f2916216498c8e6b11c1210602d88411cc515162a2883a9083016c02a8057108e10e442091a8908f016c02a8057236221060c6836b050520ee0128705804605b22a2c76500ea01cc02d8055108215144de88cd035a223c0cd8705240e10e485f45458542108c2b9874900ae186c2a288cf107614dc4f091b9025a260a41dc6ad3062260c357834d2aa21a5c4fb470580ea01cc02a8057236243cc0c381ad241d15163b2884100ea01cc02d805500ae11148d890f3035a5b641988e63241e4244960817d10f9108e2b987650e9201542a286ad084627ec471883b054221044ec844507e24e9c4a4834f018643d438285370d5e60c2420c74900e6008c31487949077151421187cf936e26541848a828847189c21145458a8a23842a287cf2cf22a0a3e7c54513ee1f3c03a8073004a008c1b9835f016e22e40938995069a517a3e7c333136625bc1a393fb10d64c44bba88b08a8b1d943a48075004a151446789fb12ba1a8cb3c8319108220ec27287cf13c120ee18c89830d36189c358883a90831a6c31386b109c6260c41dd56905d60a5ca71886c8a8b1ac4735886d1036151447188c90d461a6c41d84e3108120ee464869b0eca39ac436881b0d621d2441d88418daa0bac465483b80ea009427288d10f9f11fcb5e45458eca39ac436881b0f521ac43a4807500b6))) (q (ReplayFast.packedGroup 6 0x28bc19996412cf2146c38d871d1aa239847098c9129b2118c71a80ad064e111483f4383866659e428d97d32c821a8c38d871d0c4e1c4c4b0897707065834bcd842506a65fd404282893005109631884250ce20fcca82961a8ce3360c1a58cf2884b4f74436886b0f524f2433885050cee0fcc6a08d8319e60bac0f082e087070ccc1c189610e36590451989bf08490e0e1168382884b253c40b84250a0928ce4b0897714631ac4a854383866659e428d97d32c821a8c31385730dce1914bf986112f3e0e0a517c71b060a0cccb3c851b145a1c6c4b086b1145e61fc5964a2f86661c6cb208b1b07e65412516c71b168d0256127809491a7234c868900f0482430a008c3cd002128ae184830481370a8404d867596221c6c586409b85422844573809b16261af433a4829873200da33acaa90c3a554c587444183c20eac220463b8c3a089436c83f50c7619d4414881510c250c433694c88ceb19d4335965281370a8404d4a29a79e2c02513c69716022aa473593ad299128862ec83df271a5fda50ec3e108d9286e1c5962b166520ae28c882a94334f3c5754a119422286450d8347067e2bf250dcaa106822a4a50cca11142a0cfcc664a158e2a2a6a508c2a1152a2b9c1a68a0d81362c4a503c2bf26d1280e079953e93530c8c113861d1aae0c022c8c9a91cd5058e0b180f90b211e3e113878e93e74d1c98c829f068237424b4c61d1bc51f0611383230f811eae4f993e08bb70414ac64441818618ec4b485db0f5617d4220400b80aa002a500c1b503a527f63408691094927e60a6815102a644424fbc09d014609da4fac03d2db927c62c497972e69109e21380bc93db03d41f0974693d70fa4adf49e990020bac18249e5811262ba474c6c315f920de41b88e8837706ec0f849e3867a2bf24efc14b029e44024edc08b024e25724ecc031024d23a64748c7493af40a483d82b120b1275602c8213011d06de0db81d89373089cc5f48d191a226e24e9c17f02fa44624a6d1412576422c0bf894c939703bc067835302e1159e92285670472090483745678ace41624a6d141257649244a689ca93a3111459649cf86962a8a4d9d085227605e48f7406780ce0d1c4d949cd809e040416c949e93970acc55249c98482271e2be85e49387021c0468292937f33f41a58d8c936b20041a589b4937755dc6f249b5936a2e924dcd23f047641fa4dbc23b2101234e46990c5047640424dac801069a0cfc4b08dfc9367367c19f8dea936326c465e834f175926c61a5834d172523a6618834b18a120de41b88e8935f010401f803b209d269e4d38deb1b3e0cf468a49a7934e33941a58d74934f0d141a08cd0934b24846be834f177526666778b97069a332a4c9c98119de0d345cb49818682644a490c345067a0d0c5e6490dae66076c144827285c31af41704909a59e4b8c2be92488b9b15f41e885cc91d3318c19e8c3a906f0d141a08c2e8bcb266419d8993195220dc43585e5191e4f24aa78c7e8bcb24846538999134a31ac18589a7192a24240b4816b156a2e1c47485e5188e0cac4c08c7907f658d428b8c8719462434cad8c6d0c7a5ffc8a18c7f186a437c65049819242329c2f28c47156a266419d8993195226c4cbc45e5934a31ac5c389a7192a26cc63c9635190e0fec484816b02d223a44908ca71332260443787ef136a184c2f285e72abe23dc636863d18fe26bc61a49b5932632a44d38c95136631e4b1a8c870d76248465389990676554434b8ca493671ab44d28c6b1242329c4cc83110676264c654861b1366321caa48ca12b4632924d9c9a518d62e1c4cc833b132632a435d8353186a316cab3812d10e21dcc0ca80c318fd141e2f3866d0a0d26064c98981195126c642c9319106d26be06195611941269e4d28c6b134e323c4908ca7156a26bc43594152a8e311c0b584791332264c654890902d22e1c474819b10ae1abc1a98c35198a31fa4d7c9990676264c6548837906e316a4d4c87110424cea4d3c9931952266419d894f102e24849d48ca6934b264c6548ca50612316a4d1d23d252e0ac489949a18a1a05ba4ccc9991242329a4ccc999192a1c7c65149999342323c4cc8ca493432ad44c98ca918b61af46528697170e0d340cd955129d6184c30d854318f2110c28c83fb08625dc48fc499f854607524cccc5b132632a435e994293271c54651498f88fe22f24c5c0d1019e00b404281ec92431c6c65143ff87fe24824c4c6c729c92606ab48c5a92c71a4c252838b0001258638e87133302258c4b0871b0e260fcc7428c2516de26044c2c4451c91260e082816e8b031a643eb881b0b021b4c0e082e9059926060cd93410a0925fe17586b70da925f60bf903e92c32584389871b1cdd25864b087130666146c38d964129b22dbc65a98b31c4525de38d830492e34f5c0f6496fa8a62a8a4b5c7131cfd25963898cb492c3258420287130e3a1c6c28d94d91ad60cccb3c871305421a9c1b2836b10b60b34511938116de3a144b28967833630924b2d1e522ca41148e782db015a318a4b0c71312c2258e38d8e2292c31c4c38d99011ad5257e0459524843f086410f82d092bb5f1425444af8c623472007c0d90f3e1e6c3c28747095e003c06248b5874a1aa42544545863e15122f5c5ef0bd6621a338d4e7129d19a633486711169256e19888a286db) (q (ReplayFast.packedGroup 6 0xada1bac09d1255084e0fd837483f307e4ae1409f813e084a635c1111d31219e30088669587081c6354a538292294a4f8c0e51585158610c89f084af158412b492580aa24923fbc6b30fed0db6073836c85731a7c15c49178d92245a78ad1bf047640fa203d0d3080e429c0c490b69e270d3c1a38998979f2f3c90d4f0b9df205c2784d75728e53c1e55d8aa906122a9a780c0f908d53bfe2d5892698f331d463c4ef98dce555a778c2d905ae45fa774c24f20b909ae354960e842709ac9bc40cb8bc6176404282132c16032a6afcd5f22893b9e2fc85ff04e53b960a4811a9dc7039406b90f49dc3038c06b90d89db7053c0a19192801f003c1404ed9847208f481d4ed3a3ee07d415182cc9d8f0414b3282a102e93b0ebd38a8692372e5c4c08b94908f211c82242499f2a3e4c12447058e0a246a41ec41d107939fe6f4831d1ab12a0673f921c94c3298490f4a6594ca2a0275ecebd302e47ba75ec9b302fa05ec52f90069d770f9c2144eb990ae05c2759c5092a413ac6153803688830d242204e99812e0c340b64e8d9d3247d20dcc1b903d929960718a64950b17e4c7a4a79950a29e20bbd28d02ee03648794df983fa49aa0bbce8d251904c60bb81311bf24a22757c23d208934860c4818b2151121e6908493090e124452486929a43232c6904d1f90ae347a753d20f228e05e48484e9fa2ca063485f4e99a10e05e489e4e97a50a38ce71991da9d033a5c740901f02fa448274bd1d5207a05fc8874e91afc64f1a746d1b1254e49cc8798e89828a0252740c17902f64192206c5ff08190e169958385281939fe8a781792131397e72f91da9cfb36c4ba94385ae660e1273acae315a20c8c5524d1b9a36427a72fd06d02f2449272cc5fb0c0e10aa728c5fb0c0e10ca4cfc99f26fd20a61fc8829126d267e4cf82ca9c87483c960817d212138ce0be906c90cf18244334df984aa49526f7c5090a49379e482937e812b0b6c04a4de386be1c42533c04f14cd31ee15182d098f331e463d9223040a49fa67dccfb1de1374600996a70002507c37f8dab0f663f447af8fa11e420ac4b8b4db1811a57b26d5c0011e0a3bec0a786fe9b1f05e48374d89a06a05e48834d7d95b22d5c18f8b0682ef05dc0984d67849a094485a45658aca15226afc179211d06ee10781ba9ab711e4bf1949131f1355e354857309321654083c161020e55fc1244d47a43a42640be92ca950f351c54391169a8f608c0be817b204d2a1ec0f904482832a1c0a04d398dc6044cc454d2d87ba0efa690c4890851347e0b094ac9a3b57c4323989085e705141794d1b82f2405a688d18b252e0b7c92d4937926e00da229c453221a4444156911299cb052cb814cdb80a6014402690ca99a70faca0e4ccd807a010401d9022995f41044e491f0956b2ad46574ccb8312061c8724a6780a6299a0a0c14122020514888454b840e152a530ca6121fd32f60fb81f3147d32e60a1814f205e45ac8c691971392462a63ccc7b18f12ad60718ab4995f2ad407380df208532b601e803f00764072654c1892281329eb5599730bc932960008ebb1f063e5c4e48f5295172a2c8ee4c3587ba51f2617cc2f1869232e33e88ca9947328c94e919f05b649b2651cca3231e0b5c8bd4ca385b20b7c92f4ca1a34a46ec2be916e992b0b6416f9260991f0b6416f91ca88a31a042284c878bfe53b2623c04f188d21fe857887f233d319e02080e518cd316e0278c5a950b038c5424c7f85ae454a53cca7915092a1e0a48a8695172a2c8c44a7981ce29e263dc2090402081c63a923a98f331d463541b7836e07642bc869298eb07dcb368a3e98d7080c105922e98cf0f34a194395807e15f41e8839498b7014c0289178988f014402690a4986b48e410292b0985f080c105924e9733013c5cc4c2180b2083c0474c1f983e45ac159918a88a7114c15782b12381307e15782b122d92f1e02690b0975b0d941ab91f705952e6602690a2970f00f4b6d4a4f8416293a1c3c9f9070d05060a581490282455a5b5c3cd07252c2e4c08cda961352240ea4ab5956a03740729068956b40f407091d895032a0485b80d520792a5654a8ac315692a3654690bc9587038406d9008956b410c06a90bc952b037407280d720292a3643f91f49517061c86c4a87829e050c8814a85ab5656a486a4a8181ba035c8074a7f87d613f253ed3950d3a56b24efc14513bd0bde10382f694b3052452c42f78296581c17b47b18f620a0253cc0d9217929d61e392f294e3016c1ec808e94df0624a1041a582920692536d2ff0a7a4c12534c23b0bc9299e02690ac938f08ec4e34a6581b2037c80448d7809e235a531c3d70012507a530c1872379297e0c3910894bb061c81b4a59829a05048b14a53828605448824a518af217ec347954505a10d8602983608f5f010417b87af0f661e24bd4941e949f0f5cb7d40058e7e00140574a4d849a094484d4a4b89a604f20adc15b09f929262fd8607085d0b0e35682c30d25291e028804d2169290e521927d040248e2521c203040e48aa51fca3f148608240fd9262948728fc92881ff24fd28fe0fe820b040e496251dc1b3271528de15782b324651486aef852083cf079c5884a358416611a519c4e52a7128be15488a0937f1a8c5de834b17311a8e1a78ccc8ce31b2426e44259cd64f846c443838706) (ReplayFast.packedGroup 6 0x49a2622c28d26892b2e2ff86050ccd297ec12802d2f79272eb0e8462825f0b64097489f94be42823a0c0090e8214bc80047418012182430385fb0c0214dc3a040098012227c29b871b2c822d4ca6c8a872cde46e47278d99025a302a44fcd9d0a6e002496489cb2922227a4e5d21b1596272c964966f2372536484b817d166e2bc40968a9893974b2442d8fe513962bc2565c9b72591272e59b964515962a624dbc9b7188a272a52ed04714ba406270cd0e92346061c8fd4d9d8a6e00246e192c8991b1a7c7b14b41820a1c12562c17d2069227e5628c45274e36741968c8d190a327c62c889f18652b165ab8b59166e2d0457889cb274e227c5624de9a0be2d02622c9b706560cb46224dc39dc2370c196832518d1370e64e83211bd136767328e531d163674689889f8696227a6becf611d3e619269acd7d1cfe35f4192832b1a6936066e18e19061236027c4cf890be13f564f2837c9dc32d5cbc38ab29ab3196c1be406780ce37ac6ac8bd294c704b45314d59869a35d2585c3770599298ebbe819493972b641948ab2936f32745ab83271ab11f7634f82992c6d002681d845d1faa00223a9c1470ea51e8610595d685ef03d417b97b88ea7054c8ab454b829e050c8c8441d961649044db9282882b28449bf44018fba43da17bd4f9082900269fa8401001240ec22e9805083a0bdc2a596210e41152e9b490070e410bde17b92c8883b1004004903b08ba6014964909700760bdc96f84632372486c981865f0cca050c0c4817d01ba042498392930efa082453142f7a12e117408289cb207a23640b795c7243602947af817d15350026200903b2592002454390972372486c8a6814305ee4b7c0c481090ef21d4cae742f7a12e486c06e845d06ca0da44e592931e4a08f43d04009a076117496484012f72107407a82f71fca4b7c004845c85ef1174964836506d2272c7f2929305ee46e490d9303229a4abc77084e70a9540ee200852e8fbb43cc29e90be801327ac8a692e70012486c98191b9079e062481d87dd06ee629a81ed66f1e4940ee949921b260e45348dc80e304120404c8a42f7a5264abc8a682af05ed40ce34284a496234abc98386cf26050c6e5888ae306362af2817cb0d16da0c8c55c50258116409280dc34d068e2b9a7f2d21b02f64532200cfe50802406c81185372611153e2a78b3ca01b2a8cca7900ca0271aec35e8aec8edb404c3b6502db1d24ae2813cb750afe2afa812c08308d5408e1fd8462a03f0fdc56f8b6d063e2c3280ec3e92bcd406e2008720a02b021cc8c476d90021db4612501390020d048094a6d94da4872809c34d17ad404683b903305b64182585cb0b20d609049144b0b847a08e482a4999a3720b7c93b4933961626620c2c03b12660612527c153149d403e0a29162812b487494a92b124f243f48dd818701294036550834915f9402ea848fdf16b9402611683532ef506f6cae8235037a0b32803c2fb05f2115a796c61d1e593fee90a91b5030e43da61ec32d187910062008ff78a6e52427f3c3231e0d10062008fe58a6e11727ddc32306522b42200c537080138966e599511c493e6e5888f9b16e1100623c97e30a26197c2008fcf2b760f84b4a88b50d525da47dd93729fc709d41ad4fe1a5b64b5429e91f89fbf1a5caba4fdd8bfe09d2426c6b1109a1b4a5edcbdb184d3f5698a86232c82118a7e9c18721e126a6988941513513f4630d92fa80f73b6c03d91649f6f4b148f6853d258111767db921a88af117422b808e9f9f022cb2f4fbb83a224f24a3c64d128d173610285cc9f6f4bf429e93029f670414c4549478cb203d44a34fa58a7a42527d1c69d2cb13cfe79f8de89f3f450495082b124913dde860818d22cd3d7e3268f768233093c08c4bdbb28e2f6a1cac001072a1bfc7af4e779cee0c127ced47328b9363e6c791269b1336248b24e77961a4f0457b4d1b9a3642fa6f0d063223e05e48e747a1a29a4a4c957921b034a1e84be44d979cee37841848d969f3765245ba4f3f9e7e3a2a7cac9d116353e4670c80ad193d3e3e36499629f1b3a146f283091b311a8617586a09f170c245e24f8996b23e1e5788309160d26164c28e229f0b082410081fb24413ba6774824d04a24032774cee920252936526911d049e427261fc2b1047630fa643c6250c1e08cc643843308ba02da7c1c4310c9a18422e4c0ef0b913dde32c86109eeb0284c33938c9ee718747b1492b9bd224ac6f04f719d1624ac73b4f6f87d60f9c3334f69993a3a2cc658de9313a36727b1c2272c6d3d867b08189030e439a7b0d1a1031642c27aed1b303124b5a654cca922113d6e07180dd20dd31d663a8c2e9d770f8c75d4f5380020f441e28ff08ecb18042b985fb0af2566451e866686870d0c3b24f438d621a6cab482eb2a853cfe1848d9c8a0f1bc428386ee9e7b57843334f33a7964f34377475584a21d52796c6150bc93cae016989a93af2f8c2228bf084f705e44eb405f8b66017a0ddc647045a06ec13d4f25a43646e40c390fa867b0cf41a589989e470c246684b0196662cbc580830915d53c861bf83c507613c7e3ec83b085ab08141058a3f05aa488a78bc77926713b4e000838b2bce39442314e9982165632008c0e1002129f6c0e91ee930354c4769438782920e1a36ec6dd30a524ae30a8a7c867b0cf44c042b7814a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb40b886e52cca142479e9373027e0224045850f0a225ddcc94851d220659d429b8fcf0c561c8435284a503a60e9431393b72fea184433886450c9118ae0b6809d005a3cf43a9862a883b31fc7db8737083a4ee23a9c71b02da02740169777049619044fb988b06be0c740e986530c42390c74b8c7f1a8e0e944d7836c8c5707b41ad8d7d06b644122a5c7530a96403c8f1451da20605c4884871b0c5614748649854a213440c0b886e50e421894b328509020a3cf4c2a864d311544160988177173d440e0828930a20303dc09c50ff8c7e14d287ec08b12752df65be8b9116f60c245c65079a96e41e42ec422f84ee08bcba450d183e60fde1fb8d11100124fe49f94a8a16f0c144008c2506122f5a6a2cd45216d247e23b972d123e136a689c6b12c521b523d3c251049a1e9a32ac2df0ca934368a0817923f5342e6688d131a1a34544648d0aa19b028434384dc9a3f126c68f473187a61cc2688d0fd1a22466416d9264a0ff44d483f817923d141e61d186a9095537e624f8105056e10ba4ecc68108ee637c9c34731828a1cc23c6c1f303ea02244ec421383f6093c10981e50f1a1e7a64ec5e518b2327c64e88c9192d30be1058df8932311dc8664889985e390c4f883d503da311c3b192b91f6e434487e8cd08ec763a43d98ef10ec6507c44489908f6747940be90788ec71d8c3d98ef12f6a04d48da50fd9a220b6416b9174a1ef16accb85021950e4da41be417782ee408471e4c95992a3bc48c947558eaa21a2878d14d02fe425a85ac36f06f22a1a3aad299250a438484182070ea941c619c8a869b5b5994526c47709b236b426d98e109491e9e52690b488e7081c17f87a71b12346cb5a82d9001a11ca1d4d30b07521792810d291080214f48da92751d124aaa4bed071204225f235cc6b10d7a1ae283dd07b226125f64be91dea1cf11dc26e4d45849a351286ed2652502093c86e50e582a6052c89b45e78bce4b1a86fc04d21ad3b1629e83cd078e4b926d5c6e730d129660008dab0dfe05e47624a5394a6296286bc251295136b633d867f09b51ae635c8daca1ab4a24873929f23423a2493750c9a04a4dca854c62b29b140e61e983c725dd1cc616c8730898f232c25e44bf898e12fa7f2d8dd233538f685f91cf22ca479474491da989b5904a6c4a5994b23f940a391008ef71b3cbb5473583521dec39a8051009e45cc8c1917d0d9e509a61ed03902f2442a4fcc9f9241a0f3c8ff49f987a60f349004387870e27e471e431d989a0c7461e475382a21d4a851c08b26e54206b2095969c834adc94b86cf257938f68f1814b029e44524c2c98523d531fe027804d2151234663f9156906f399446888369b1b5904390497d92fa444251bc53d08390ab651b911b055a44aa6a2c2512191330e3678304986f03c45244985a26e05e484046498b4a19223efc9851d0918ee6618d451ad2354431d8c488f4f2a1c84e8d1b06e2428a350c3050f4e30dc3ef98151b6a3a4c65982970d411f7eaa38859280e553c6ca8e690fbe399a61bcd8d1c82391c3ef8e3c8f4f348c66a8d17186e0a5c3d350d388ee637cc2c50d1a4ce4ae412a90e0a0f7479c0bc907aa19b59d4865c49509b5431e1e98736a18b59acc9750c3aab63552110c1d9044142f623c84a8a16f494c86850afb1e6384a856d5851c5d429e97484b3236125fe272897ea14b452490a81792129179e961853d23dd09be9aa826f109e179cc7d50898d2e64826a4c69b12fd34ee8448dde99174ff46b64c3d864a30f2334c669144931ce31c896c9887310c6454c4d863a313469d431d864e0c741958c72991b0a646464c4f9a9215fc1958c4ea147094472f40bd8176648c05e50a1a25e47940bc9078a0e341c489491dea13b0c2ca2f4d938d76364a621c32b065a310a818d7c12a9d353e818907c94ef29dcafd8459052535266b883271975320e6a483271905322e6a783271915426e3228276a1331bac37e508f902e21c47355089861236526c9c6b10d7a364a626c31d06423132843c6970da113bea1484eea10b185497d5073a0e639aa83bc6b12b0d41ce43594152b012d561a086bd053e0c944f9c9f32b6a2d52181c303305d41b683485e70a0941963149064a0d753d447d8856a0d31bb442c94070a0a140c2fa86772c6d2d3ea448b4e89e31a7c2785065874641923d3c2eb0f4d419635497f29e7b1a0c79e50618b761eaa6afcd5f240d410e8218e4ea0af1a5cb269580a0ab104c7af505382c23dbc27e505182c230d2827cf8d0be1412e75d816109f9410e23896249a3f1b9c68f502983d6582a3d8c2070f613c367a58f0d02f23b3a6c7cd8f23b9274ea2e86f7136726cc4e9904702f640a2820c231054e06fa81ed2a1207a468a526ca4d02f23ba281fd491017940f616d92709d130364744503b84a2095492b4c7d8a3631f246ac8d525010b5656182d52476080493f5007ad5a17c2716c0931c593f965298a5922293d8e33e868d3096000216ac20905a92926000838b14913d868f291170562471279ec67d0d1e1a344b14df5842e074a534c68f2b320b4a50ec665143901fe42d807f1bcd23566fa923d14d241f22ebc20711a917562eb85d5011d3b860da97cc9d3f17f430186669cff189479e4e65a5b2491c95a908713924b32729c3d707a64bfa4d2c3491349367694390e3049e) (ReplayFast.packedGroup 6 0x1c244f281d3296627f42019499150e59949b989e5296627f41c5966b00ea0414b3a81bb30be0e0401b816b014a1284a0684731aee3eda250ca872cea35f46bb8fb709e1100e37397bb265616141ce87ed2f3e100cc35441d845e032c543841b26e601d4044808b2cca1b9c38683110e4200241c196410d4a11dc2f1895f12c6351c72186c9200e0c148618fb7064e618220dc0cb150e4dcc09f8075011259949b49675045e1c6c38a80090962106c810966b2c420a343308c4503a6351c6be888888372a1cb32937300ea1c54004871b027e020c0449369020a59d4373836906a6033c18882b91c8614d41a8841b0c42619ca4e878d271a316c0c2ce971a8e08241ea8a65030a0db49dc98a9064e08f43d98a4f2129106e74b8d470412390c1ea8ec509622a1cb3a81db0836128c7ba954914ce1e340c28a65083a4ee44db8a371db11076532841c883726bc74b8d470412390c1ea8a872cea0ea420d89b702fa3e9220dcc7f1f6e6024b3943518c96194c3df42b98c9a19643df40cb86e608bc19983510196106c15c84a1091a3c2c38387208573106c9b98089019604140b7958b26d259d408a97d306a208bc185830f06660c6437383710e421c2413b979f03da184c31690d502622e545d48b931de20a5c15c462dacea35f220dc3510386106a2aec41f082636aa20dc0cb06a208bc18583330e42517c1b8836f0e12428420d855d2b16042c6c482d91001157655a8ea71cbe4284103822f0616517c1878d1b04ee01341288429070e42941e9893e8837397c117830b28be0c3cbd88d1b04ee094421484a7045e118c20d84111b5510a62718ba528be346c6be818b2e724852065c351045e0c2c186830f06661b9c284850f0a2205ac1b8836f0e421c1c29687091df236ac0659373091e020c81286a92ede18b2065c22f0dce15747538429292e52c4043808304f2092c13983872e6632b4065473b93d2430a065ce5f0d5256ec06594d31502357c029836c8853157472f945f1a3659dc532804d04a23a9c85082070d5218b42148487073e534c1c397a10c5624fa2aed02508c61f6c20d84a686a308bc185830f06660c6437383512cea04149b993692cca02242ae97d321fe562c0b781d301220294bcf86251bde35f427883711ebe24bc52192910e762a2420044f197fa2f8460784f1176115761a8822f061e1b9c284851106e21c547af892f0e761424762855d26e604fc04196652cea08bc18583330632525c8048d7d118e4a442008a6d009a0944462836c918f17c46f08be1181e3c04608473bacca4da4117830b1fc217c497092db0d9e4a7a2aed373027e020cb3293692cea08bc185949725aa2ad48d892f9212243cc63a928d009e394c01d90d688e735f46078bb1170a15746034351b27608bc185830f0dce1424288816b02d20dc41b787151ebe397c55a8ec51d4e11cc4978a8106a242f41c384a70d5202846af805301a2092c320890d195a0db21a8c5091502397c85082071d4e3b1455a822f0616517c0b582ff2e72050464680d104962f5477382852e661e7c3cd8cad146a1cec46388df05d60d42780c6391fa132360a08f010336091c0a083d52142362402782d906da4dbc1268c8c9e0336240278189048e41141b6834f1f2124be32586531b5511ce85082071d4e3b14a2f90091a36013412882850f3e11ccb8f90bd070e129c35480a11abe0f1c21c892e88e7517c85081411afa11ca6f0cd7d173d32366f097331ec130fe1288d1a94eb478416d91cc845f29d461f817126e65994bbb930f0a1e022c11796410d4a59e4a66422f845e05c43728c3f020a59949878f3d1e024dcc04597772206440453a8721063a14b438483b9204a622c7218fb70c2617c464694a30f8a5344b578d46991b430c4dd8c99191a3a0a780c64f0cb6622a61fc22f06f608bc0b88a752f4e14245434a7586e208ba17ec08b011a0bf2117ca751e1208ba429c38b0002214c13c4a75845e4da498790b48a3b18a4a6843f793d22eca117c1710a3a14b4bbb85110a12143c79591092a5e500caee95952f020ee48388a7506d61c4c3848c3f045e07b41fb4c3fa8063c04bc099292a5e3cacbbb910b30be074c18e9299187e57ec13b90d0a21764a4a01952f1e565ddc2f181d3063a4a64c268c3ea213147483890758e1a0df2838c51d0e260ce253ac7150a3927e61e283cf1fd51d4e33885368a3b1d4cbb8817114ea1d4c28e89f906d614243b6886893af275c605500f88425a2a53aca752ee21d4a7b8d2c107a64b1253acf2b02e2143c28497770ea6500ca97851d13f21c6c18e929903a629d47628c3f2bba368426280eb1ee130fe45a924322724a1484192bf2582102461f4f7182e214243a9836b13f21c6c18e851d0ea93b1631298549c4b38947134a758ea627e4a01952f120e05c4284871b063a5ec428e836b0eab21a48708755031a466a4fcc3730ea524aea9583e5094d1d4e0b8851d0a121d4c4958a8706be1db4a2f492b8ea61c840b885090a6e147437289310222131e35284c720e91d4e0b885090a3a1c6c83898050e360ce428e81710a12232c498810b0222025c38d853708fe1b941be833b01760c749d2862510561d4c429c4c309111d4e1c595e31f6e13742f8938d320a16ec7b8892b10a63cfa324cec513f118ae1ea83d314e91476082816d0146)) (q (ReplayFast.packedGroup 6 0xdcc04f40d78c0217ec06b41b180f201dc39340c7818e3cdc0a28f10818f050c0a78f18813f01f419b82490e420dbc0d8809f06620ee406341b186e2092403e8331066e1c840d883b98a5a05c20d8c07d0492027c1b7835f03620cc41dc842900f90ee62b985750bb200041c586070bf615e46d8880103aa07c45288495194610aca6c900313ae329c0cd83668363027c03e85730492576c81285750bb20cc4000838b06de294424083b9036112063ed800107161a3498795ba87730f9c24a8ed284930ee412484c5013e01f419884298d5a1a0c346868f0d124c3c4b14249813e0d7c38a853507720dbc03e868f08521d9416883710eca0dbc341800107161804346868f0bf6199c539962712ea13747b78727092a4e9404281f729b2033c79382491fae35f47bd8e3d315a3b6c32a4429813e01f41dc833100020e2c30381b107ce4c3cc02842905225c52214c09f06be170438a859d00fa0cc419b80010716181c2b9857906324c3cc0297b12e2a219c04281d5194e10a40cd98ad16f910a62f88cf91b2e42147b443b98e2a14da063d66f00020e2c34785fb0af20b4406397312a89027e1b9809e870f07cc0f680312ed90dd68fb8c7b03d909c613886ca8197032cc4642c189aa133c42b41b7897a13f204fc38700fa0cc416086ad02e2236428786930e0e236403e86ad070e0b0419881710a1e1a4c511810505aa3cac9878375058a027c19b85372a92130c1af83710e423d7c9d881f5036d0e1e1dc86e3070e01f419886ad12621c1c08943b986e20dbc03e8331261e01f419b835f0e4210a4312809f070e56dc9d8833128e660144988c6b11b20ee4042810b2c96214c0db4429a9b20e1a117c22f0fe620021c3c07d06624c3c04f807d06620cdc356817111b20d7ca2f836f06e2397c1c387210e121c1c089816d013a27dc68d8251085242f21c3d0a1070e05c428888d92eee01f435682ab0e2a3d7c55a80290902027448282d10a6e5524c4b94b08a3b18849c044819cbe517c9d88d1b04a2264c0ad438793be5ce41c34431841607f410192208457183425e822a84e3058461a8a7f0b6908ae30285ff20a5027e04f94f9010a181430685ff30a20bdcadb99030132183c03e83310d5a4c3c795816d18d605c4287842b046a042c08988530e0e18141af8271045616bc3a941c38c0a18342ff8fb2813f01f419881c3013d0bbe18284e517f108be40098e717ad070e30285ff00fa1ab43838d38813f01f4198930f013d056e1038285285a0bba06bc4c502b5027e30786050c1a17fc03e8331066e1ab4bcf8f2b02da08d407f82a502160414089824b0e420a3472f835f28be0dbc85082d10282081c06b97b1013e10c45658ea7156a158451e85cf00ce333436584cd097a192462d94a881af397c103945f14ca35f4142879f0ec204bc6c4400f81ae094400740cb8dca4daa03ec22f00fa032c2ba85fb0ae61a3c304860103860c5ca6c97a728e6601404380850bbe199c3868d8c838708bc19980cb00020e2c03e84810e2a5364c0281c31cb1120606586010ae617ec2ba807d045e296c3909473300a021c8f940bdac8202f220bc327176d032e03e9771019608bc1998c4d00f90ee621585110a69032e03e8097045e1b9cadb80cb0e420d54383870929b25e9ca3998052766021c042807301065d5c9b993d906fa0c3c20b83b90a3a14b4be98481036e30d42dc863b04d61a8228ec6e729b20c3c20b94732b6e5e9c9d9980504f206da1dcc1ed03e600d401897d305aa5dfc6d583b90a39032e03e822f0dce1c5431694d92f4e51ccc02862501065d5c9b993d906fa0c441898403019614dc287851126ce10ac31e8853271a37ca316c22f00fa1b9cadb90090e2a0c3c186830b2f4e0dbca6c9473300a0214041853527b214249b3980d0c7a214c0f981b68b0b161435b86bd185116165e486b11799056e7b7815a89e35b3c75a8f3b02fe3bd2239c6ff1e810b56052851102dd06de6be910480fb08bc03e868f0c1213c418b837309e201f43478609045e0c5c19986e708e637bc52497b10d0614242028001071664ec1b885730cfa1a340db85750bb20dbc16a8ca714ca30dc81293731ec62964b9c814088e70dcc23944f1845e100c27845438a1214d2278c22f00fa1b9c1b58473ad1a3cf220ecc8306560cb462044038a12032a03ec07d038606ee284993a81970d5429a407d819606ec03e837b2f0208bc1b5952f080608b4a59827121364c6a201c22f08062584389992906d626d4434441b8e2626d2201d7812a5e08bc1b5966b32521c840e983792f1621a46bb9299250a44e484190e12486513411d8251185901f60dd837b080606ec065822f083601f4bc0900880fb08bc38a8379325254bcb3581d3195a1c6cac9847310d2290c03e8c4f03da107203ed299250a43847b890e500fa437a250c32b065a2de2239d593045e1c541bc966b0e3654bcc94973903da1d54627841d90d204c44d88327065630e220dc22f019606ec201871506f259ac38d952f280664a40cb8443120e5ec480488690eaa313c4db81ed0b4226c4358869b10d204c42a189b129d60c9c61c440386d606ee065822f150e59d49b9966500ea106c20e902103760e0c38996410d4a00244f294cf08ee4334a5941bb845e032c543841b083a4084864966b26e6022404596650e42) (q (ReplayFast.packedGroup 6 0x15cc169807d2f46133c13a8ca50ac252a4a1095650b8d09c61ad821f8d1e0b4c03e969f1f2e3f347b3959d04722a92063c0151ec6019434785730aea0fac2ec87272e76087c10c807d2e1a15cc2ba8ae315c22b6c56e8acf0e2a23242ce40159ec6221c2398f5300ca027c00080410aea0dbc13897391d66101400980c72d4e12049ac96cd298e1bfc00a8fa119ca3c12240d6a7018e004c7a98001008206fc1ca8dd11e9d11ce0328f6307d61c9c2b985752e76176406b80c7002608640fb8887000217042d782711d6612042028472886341d4390440d8d1e150a032c55b0ab201921f6c0010ae601447be8f6b1ea21f4c7bc42b986b64dfa0c2c00100821032032c71d0abe0ae434787090ea601942a38f632cea249454a8fc9030a0f04b3a86010d1e15cc2fd857907da0b3451e875487db0ae44928a950a760004020838b0ae65b5ccc696d31c06329c7fe96cd330d061649296750a7652fc155868f0ae615e41668a3d03090f06acc8b0a830b07ac0008041071604c452b938f1daa3d3c026887a82eb00047fc80111da10196341868d0aea15dc2a384db1ec604cc1e0968100ca061459140658a8e15dc2ba868d0d06136c7b187090ea60f04b40817500260ae429d81311c0605dcacc837714ae324c218806482ef15dc2ba868d0d06136c1e0800107160fb409896812d4e15e40ba8013008218042b985fb0cce05dc52b876103b20aac52790048ec31a3c39a82cd188505de09980fd057200041c585732dae057c9c28ca711ce07dc0bb47558cce5a7c8024735949200041c5857332ea18ec70d47099ec61cd4b3a85150e111cde0008573009a3bac76e87d31dad1c26198817080cb0004020838b0e6e014438480648e6b3d8c2a382b90a76000402086830c021a3430485750af215dc009817509b60dbc1af8e0306e21c7c0998277078232f40fa96a72d023d2c39a981914c21decad296c08ea759fc7b14709af7e3df237ccfc90d4300042b990051d9e27247b246558ae662b42f246499f263dec1278eec8c7700047ac857d1f9918b6316820b03fe3daa316cfab03fa3df2303c203170d177611c823d1d6d16be00083c5079a3fa22b0c14902863bca2a1c2d10671135616481d8899f21ac4389415104214fcc3644818852000402082712e7210146e844298292053c77d435180021bfc1a887af1f411036001943288073cc4b55997b0bc909d6000857304e90f5600085731d823d644e38fcc877301e403984648753000c79a80df1d690e1e269813a86b700041c585fb0af2085caa2435193f2000215fc0010716181c2fd842f0ae665d47ac8b1915a6071455541bf837e613c1008f5482eb35840ba41eb83d6266c7a242b980020f341e78ff2854b0f9c80742a380020e2c08284951cb259f2115c6830d1a5b2cb1384d72cde5a0411542759e623cec75a89c91e9d09c637b8dee826304c47a2422b830a38a20f5c15302a23cda0dfd84f1efd06de2bc857702d6240a0c2ce2b1ddd05deb6980010082000c39b8ffc82eb3d140a38f1082633b240be8fbe823342a437c407b8012027c03e86ad00f61b9c51185dd10b501ee04f800900f60256085893080f74c3c5118a8680131c5400497a7001204c40ba810508c2025c03e86ad0a6e1b9c15084bd299e5d6c014844b099a176c04f93a7130201ec9b194d9073220a432b81be80f701f4004813102ea1ab429b809f08964e9c4c0871b020a118404b86e7054212f4a67975b0052133425882d52b6e0df41a894d9105250340d7807b14da4a440bb8401033645948e792071cc6046203dca790be201ec6858c9d012a62a4196897a82eb150c04f807d071e5e9c42d821706ca4e24b3594d9300a07546438589159504c60048097013e01f435688d9261e05c40b697772206143c01282a51bce12a44ae8167036d041e0a393b8819705c4ae3938880131c540ba8009051e0ee404f807d0e3606140658def0a12127c2068125271204c2065c00906ee027c03e86ad0e360024146817503d606147218c45152a0ee40828d590c9e1984bcf822b1a8e0b341ea91f70196041c2c6827104ea3edc03d84b1188e1ecc6be820b0ec509d63a0805b31aa1b2c2474271859a07442f882712ae6522449e86af138a291449c89871482186c1a5955281975f34770966b019509c60148740820f01f43568107097a09c2115d79f05460a8411a80ca830b1994004417586d200260dd80088263189408281751bf2008c22b400980fa027c004818527121ab41dc837d057e08ac9d3871502be20b4aea81052b8e536c0988029159652c407e8d5c826301f404f95d527124e9c0dc82ff0e2a1ab438d865f2f625da429b844b1afa04c45d58b95174664cc5d3824991922e820f5cf491f8a05f47664185813e0ee4004837d0e2a01f40af82bf2baa041446c81c302da027429b93b1070e04c46be8b95172e2eac1848ba680130ee4082809f00fa1ab412488d90e2a0d9415c83511c8600a40f582a1274e0b348fb94b104ea00242669827188e01ec0c24275897a14da0f5c09f04920ee408288d906a20ae45658e7f0e2a00a41b2807d2eee3cac0b6809d01fa14dc1ad864104ea2f5431081eb024a100a0f5ce971a8e092c9c08e43011a07ac1dd83a514ce26bc1b68cb90751100e04785d303e10ee604f81bb150d0926201930e813f) (ReplayFast.packedGroup 6 0x6c402d80570d061a342b985751b663a1cb408a131412282c2de900480cb001400ac50928ad001e2ad800500aa016c2a3868d0d0636cc0d880570ae615d42ac96811426282450589e10b7a33ea002c00706f604c40638007002a566400297a30df1001600380b52b3204c40638133000a0054032868f2d96035c0f582cd017a09d4649862d0e361cd41b38ed102fa05d206bc377000d02d6003801500ca1a0c30080d70cca02d206bc1310266001c00a80652d96035c38a8a5b06d20a346e189a71f5d04c61b88006818f0bd4003c1770bf604c40328001071615e4003952f2a89001e0638177000e005409890810df105de003871b000e1bdc0bb97a3026200540328001071617ec2bc81852a8a0234042852308d906162b98ca51f9206ec8024177826604c4002801500ca18042fd86672d960d9c7a780c71f9a0ae40be967f1da104ce24a800482635bb400340c78dee001e0028065000e0574a3f80c7000a001c00a80650c021a3c2b985fb0af2199ca97992903aa09c41bc82cc818f00140038065326204e2003c007000a00540328001071617ec2bc813102660614aa28495018e1c545118f4b2bb60ae4b648176818f00140c296d700ca04c42bc85fb00020e2c00381332a8a12540f5857303b207dc1be93810752180439086670346182430080c683470aac0328001036e149420280f10dfe068c7f84185800e04cc09880150df104ce00281330592265c0449372826700140988015092a0dbc0f58007075204cc0008041200a3d947d48ffd0e6e1b3c2e64131800a005403285c1092a04cc11540c782663f8a003d67f000b00141bd8005002a15cc00397710262031c65286a107a904c6b768007000a15cc0988185018e32941ea85dd0d1e031c1698609037e0c741b58316830b64c400280651b423d8a098d7710009001e1b98005800a04c40c2800709e2566453483772e1a15cc2ba8adb15ba2b84552863b0b7a100a0c2d97f1ec504c6bd3800481af1a0c30080b5aa321c82003c371000b00040208573030a035c09884f10752031c1ad8ca507aa17742f2800707a202d42be8eb71dee0a1c0a4879d000a5a92003c5dd1ece3c3c768959d0402001c0a490bb13e906fe2b985e50aea2a9455d8ab70b7a5672098c18501ae031c0c281310d1e035c9bf970d0bf6005430097a30cce1d64802413181ae061406380d70d1e0b4c78440d78c02019400a86f704e218240df871506be265c106827302620614300801500ca1bdc13885fb0cce035c78641bf8dee17ec300818500ca0054138866701ae0ea4000838b0ae6329c1b7840d037e10a40db8525080a1bfc61b8fee84e31a0c3008de30e41035e07a80d6830b09c42e085750ae617643478579030a13c45248a3d05a60afc38d868f0af215cc51e82d309e20194000838b0aea19f42928f632bee06dcb868e7484e31bdc2e080650ae615d40c28a490a4a3d8c0db83eb0e4e5cec10c840c830b64c4a394131a01a3f6206bc01500ca108481f8524802b00541bd83c1002a061409880d7086256643328394830b0d4409880d7002a00041c5868f2dc60f0413895990862125416681eb017a09d4649862d07da1c6c0c2969f2da90e5634782cd072910c61bb8014878304c400a80650d1e0f0403e427184e20d42201cf6704823b421a8c40300ca005409883510d1e19941bb937f2b325c3456f421f81f6087a201c065002a04c406b959900020e2cb7183510d1e15cc2ba82d306ee5c344428ae115b62b74b5585bd000610a47878f670c0e3eaa1a8c68f0ae615e403e97cd05a5087e1f3817282630dc400a40d785ea005600a806502620574a3f80d700ca087c37b81310bf618042b985790cce0de41a8807d03b20e5656f969f105d0d4600a80d70dee04c41bc815d0d1e15cc2bc82cd03aa0214b9041bb8bba06ea098c0d700ca0054098871301e21254341868d0a1214cc51184dc8263019400a80d7043e1bdc24a85fb0c02199c000838b0e2604c41a882b900fa295cb3f813305564e3c52499752c7638521a8c5fb0c02199c7a78f3719863d12098c5fb0c02199c000838b0c121a3c2b996d706ca0d6c18b82b92cfe04cc652813104ee20dc29e904e857317ec300866700025a7c7cb8ff91ffe5b546b281511136319a10fd6ed01af005406b8553043d06ee2b985750bca167c65541a380021bfc1a88fa10d9e3faa06bc015092a035c03281a3037610c20d1c2b901ae005403285730aea0ba4b6b821f01e25e8c0d18ca51aca0f542ee85e5072a2af455d8ab7297254221cac573194a0f541ad8003026205f46f781511da210141ca427180ca59fc138435b80020e2c2b984028573170410fc065043e09c65248dee843f59fc00a40d780ca00540dd809f00020e2c2b985750bb25a7c7cb8f4f0e423594386836f1fb63eac0a780d72dc603c47a940d78006000402080d71e5e59d4198930e81af013c5374015802a019406b871b043d035e37b80159ec6005403286010bf6035c7b782711b6e199a138d52f0e4d035e06b8065043f15cc2ba85d9018e087a06bc3730029031e34785730af20ae40ec40159ec6221c0638f53002a138c032868f0ae615e4138937f086231e406b96a703b211ca138c0651ec6005406388871ea6138c0d1827101ae6634b66835b08e7004c2fd86010cce110c00080410d1e)))) (q (q (ReplayFast.packedGroup 6 0x28e4b3c8e71274e1a9c1508d0f06ca0dac166956510b647dc3e885bb200e112c2da90510e811d8e38d8b528ec30ccc56c9623160d1d66a4897d320c91a0e352851b0d051d563aa8c110e2a302a3aacc0b15322e143aa8bd30be21c6c607832d0d2e529442f87a50eb2301c3b08b9f178a02049d38bb08ec32e1454c832d0d2e1d84a524759970a2a6438d8c0f065a17c434b94a510b24c643b18759173d1d8e5c28a990e36303c19685f10d2e529443088330eaa2f4c31085750c8208b41a99009051a51a41398bd530ce07742dd87f118111d8642c93190eb34f845e247559f1617c2290c67b2065046e290811a88db01cc03c846d00511cce1e981530e6509b613681b329951d4e0d9974e8ea30fa44ea436184160d822e4c5c932511cde7838abe83ff14240ff46778cee4ab239ac75121651ca629e92ac8e4f3f4c8d740d581ba0354860470986821af4c7846ff8616602237cc137123d1bde36285b8863b04b4171431b863a0c6a27cc4fb09f223b2379c10f285d071e19481c6848b1874a52879704891afe21e87ef1bed1a862e794492e665da2349c5490e3e382a347c32526a6089c339cd63060e205ccb445498d1e05c43498e0917be1a3c3398525162a066c1aa8e0d0d421c54af8921b280654bc2a483790bc22c42350cb150d260d544e0807d0e0e17ea349c68f1c0e19cc7078e1106ce3832347cbdf0d1e34fc3498e110e2a382a349c6731c1e2c54aa38859263255a46bf468f98ee2f7c3398e0f0d1e37046bf98bb0d2e3832347c479274e33c458a86731c1e0cb42af86af1c161c546398e108ce71c6c705454586d2477218fc347063e19cc2a2885910d64c8a346c8172d311a26a518d5704d51a0e5a090bc88131a44246937e86b710241ad46638cc621da33ed01311d22cfa1c8d37328b9010e6b3804286370e4418d467789664a9232ac6972c9d084610898028c93192456689e3162519264e78ae7068a2b02179c933124226945ee42c985920d3c179413382660d1c4d68bd88c775f3416642e38d6e0b8a20bc41715fd18b638e82a288070d3c201455d88ee6162000c0010ab90b0600082c0838700040e1400980020022308c00120a901ee000807a8c1300046d544bf800212fa303c0011a3d180600094ac8bf7000483545f38002272a161c001058517b60008dc485ef000417b45eb80023d7a2eec001128d175e000988a8b9b00047c145c980023ae22e3c001131d170600088f08b5f0004636459d800217222bcc001117915de0008e3a8aeb0004a08457380025e7a2b0c00126cd123e000848e8abf000442b409980020262134c00104d1044e00081128ab70004b0e4543800255ca087c001021d1226000848889e3000442e44cd8002133225ec001097913560008610899f000434944bb864a1bca240cabf26522b92239cba527c22002227c3051cd62fc21bfc37f076110c619290688547147c15144298c362c6a20bcae906122c72206c6b10d7a2be215fc2bf06091026192832d18e1100e1a58bc087db128420b8b8e873b0e740ea43d58d9e606a1e0c33f2a650ea6198885a802719dc00943958c3a186c55543919f762aa418f8aa4871f0c2c87143678d62650a151c71f05450d6e6ff8321196d0d46411987a85eb0cb45c842f3869a333a164cbc306962e7215fcd3b1cdd0a8e28a82a31cda38841f982bf0e2e3aa215fd57118450a8e28a82a30573384c15c87171cdd0ae618286970d6263b4a4542a38e2e0c1434b82a32a36388a151c3050d2e522c42c9407275209d6aa78e4884e34e9c4b74257825a4fd48b3422b8186392a106c6810d0e2644a3041ff820a562a0f5c0010dce215ca5641bf913e44620ddc6fb20364e9c80641b7949e06c6a8a921683470274b0041858df63c4a066c8a9019905de19882a1071e4dfc10b836529ea59ac2ff954482eb57c4c6c413397b20d045e441319952446208fc92117750436686908a81f700042858ef881e318dc59640d7863e1f7200bc08d002d031e0868794817b03ec50e404b809617ca032c35f1759012e2f685ea802f01dc4ac40138d7e12ea003c3c911ad001630e878e80073e1c2f840018006001c0b28065000a18042fd804b20060dec000947f0ccd0006001837b002600147c988cb00025a7a009c003000a005a000c00107a2000c00280410d0618042b985750e4260541bc836b06e63e9c7eb87111f86221c4ab832b00263c9cb5382f280970194003800332623682001c0051e8e000c0328689000a3cf474384b10362016c7a98057002601640258005000201047938f7b1fda400c0a181ff06fe166405acf1f0e51000e00280010716232c001967f1ca1000e0038065016a0f9c12b968b000a3b2c00080071196058405e900307a23d1c00180410ae615e47c980c72dae3e9c0a78997041a3dec02885d709aa3f0a063c00500020e2ca938654816b001400388cb000a3fd40b080bd1e8e000480088871fda031c000837f000a3fd480183d1000618042fd80b50722199c3c487f5089e10e4a4c8eec818f10241518eca817b00147a38003000201042b9857532fe64c41f599611f265cec4ea81f704323e9c7bd814f00a202f49dc94a9315a092cb7f8648817b001400083c5079a3fb40788ff4816b15d42b98e1b0b3e3872032c007000a15348004007823e0016002800700ca) (q (ReplayFast.packedGroup 6 0x2a7c50a8aa10e5a216498c86bd0dfa18dc54b47418e362a6a396ca9d0d2e5324548430182d61cb400a426f853e0c02088c69704dd005600a81108e6b00543d944f9802a13e2394c01512b5087e00a821e82c700540b145fb802a17ea2eac0150ba901fe00a807e8caf00543a04457802a115a2fac0151bcd170600a89368ad300544144559802a24f22a3c0150b81145e00a86568a1f005445740b1802a02c2241c015158d0ffe00a83fe88db005448c446b802a244a233c0151221119600a890e88ab005422a445f802a117a21fc0151209108e00a890282e700540b943fd802a24021fcc01511fd0ee600a88a2871f005447d4283802a357212dc01511f106b600a88f681730054241408f802a23d203cc01511e501de00a88ec80eb00541fe4073802a0fe202dc01511d500de00a803680b3005404740578626158202ac055191e29d202ac8d122b500a639492a8804f4b7429e92d6804b1b8c3638542804714ecb4c850507e6152200ac05911ba20ec014807500e6009c0d680b9004a008c05b94570a1e005423681270e0e157a014c02700aa00a400ac01501710156013805900e601e423540278e3a02e42a6805904b601540138a7b060a263448a8a1f0d2e26aa013c0b900ae151c012802302da154403a8073004e01dca6f805b024e0cc415080b703aa57ec166836529e9016e1dc807500e601dc03c974108c9015e23380b9096210fc29c4055887e02e42a8854708ce0ee402d805500ae27fc14185f5071e1e644404283887e02e44ff855108ce0ee4141842288db0094011846502d9119e05c945700b2149c507446584b6015402b8a87061635f221fc0b90a52515a1dcc55501710e3e02d8057214e4be205cc07300f2016405c846b00ea096c0d6805b00ae0e3c26c83b90336281423689e681730e3c02c807300f210fc23380b90ad21454a2b40b9887e01e402c807308ce119423689bd0046096c05c838f00ae0dac3ee8517206e02b447e4517871e016c02a818d2f1111b61c7805b004a008c02a805725e21cd4259812d21de030c0c687dd02da0d4c494446580b2016c02b838f09b2283a21fc023004a05bc02d8057071e136402a8517087e065c23289e11d4a110cc1c44658a2e0e3c3a7443f80ae0154792438f871e5244a2b438f80ea01e41c7945708ca13f4425843e88cb156402b8055071e3c9221fc05900e6008c05c846d092a1f7a1c7c07300ea5d8202cc71f00b10a0e096899c80b301d403981ad28ae0e3c141805904b6233c4709073065a230a1dcc05b00ae48248b392170e8650e21c7c3b900e6015402b8f250fda40fc12d8025004605b4039805b00aa015c03c87df14ba127c28c84650fe21cd43a1843f030e05f41c747f180e601e4232825b00aa279c4de819b015a4304902942524211fb628699368fbf096c012802302da015402b8a5d037e26cc0bc830b2c3d1f3e365855e87731c7c3f6825a85071c543e787df28ae0a0c28483b885071c543e78a4504b601d403b807300f223940cd87df13ba27fc23282828fdb015c00447df8e2a27fc12d87cf148a01d403980250046015403b807902da515c47283fb033616bc4a880c32182142485f47cf8e2a0154a2b807500ee01cc03c88e500ae1f3c28a8d7c8f9f01d403b807300f21c54472825b28ae0094011816d00b2015402b830b12460cb453e85093011166618c8f3280b31c6c38a8a8f00aa1f3c804894911c60d3c54186b10c72247402d8059004e1f7cc6a85991f1e658c2dd8a55142e1a1c30c8d9b10de5114ab5897306621f423efc99511c624744a48a6b10aa27ea3e7c71b0e2a1f3c54747dd80b6015c96991a309664b723ccc05b00aa12cc0c390ec8e9f016c02b86e9a3724bd425993028beb015402b8ffa8b33016c02c85cf31a910fe02a80571c321d3c3a1442380ae22348b042d5868e4fea141c4452421096e455825b0e3622e212dc8ab0fba230412d86e9004a008c02a887d02da515c45890090d622a8cab3886b282a5244211425b90fa1f74460805b00b21c7c44e825b114e635431e85bb11620a0c34b888b112a55a4ad0935484b71c7c3ee88c11a9a21bc3f787990c620094011805502da515c16a88d90a1200a42218893077216bc55180c3069e1afc21f85f50cbe17ac12d83130b3243aa3eec71511551f6eaf194ff094e135c35480a082230444758816c8fa7260468847bf81ea02e23d9c6ad120a133a3d7c09b0a851e5e31497f68c7f18fc2b046bf8c6e030c35f479381a21e4a2fbcc4b060a17dc6a9871b0e2a35b4a098d6e8bef17dc24b8d6f0f2e21643d78d6d0a364c545708bb50e3a17c403e837311651ebe4528ae10dd201f4a488d43191655ea3cbd3191a5e2ed21eac3d514c11e565468ccb10fd1be6043808b011a1be20c2c18505e51e3e07581388f1b514cbe88adc8b1b1a942c68383093e0ea23bdc71b1ced0ee61dc80288ecb205443793348c1318242eb476188ee63aa379c34d15e1043ea8195950d8e043a311c6f30996203a19ac7130eca2acc3aa8623164e31f42f88b591cd621ac98887610c461d9463e83351f111d963118c7d066e1c4c3aa862318fa0dcc28d948f292253643b286830e360d7cb3290231d4e517c3ef834713751d96311833318f9188e3aa87630e26027cb1f86230c2617e403e851b0be23e342f88e850d62) (ReplayFast.packedGroup 6 0x8869d3807c8007000c5a941ab8d8a06461aa85fa8007623c3aa86f300062b640c893fb164d0646110886b282a4ca455940038be2000c5838221274e2a8c57893e110d650540d5844b166e37a411085f10d2e1bec0c8851931b506ae0d58af085bb1ab4c4081d10ab1000e17f800283572d440f082210be21a5c83b8c9b10d616ec2de941529160b720c8caf10d7a22642f880030d2e0cc49d3844b1546273c59b8a990c724f840c8812d10da21c40cb87fd10361dcc32b87e5032a138c0608d1309721b440d583610ef90b765a78b1685932844002809a85071b9425886ad05561b24aa4844b0d1628440028f0684b71afc55142379022129a009c441025a0eac00941bb83761cb2110c76316ad08362a78b3f0e2a2cea0f5c347000904de23b8a4d2cea1f6a025c2ff3279006600c9700808f17342088e7e804711f415484ce803f007c4b0871b0e3a1c4c182960d100218c401185bd0d32011c3d5884d1a0e27a49d38d50808f007c4b086b90e362004011871d0e2658341c185d9066659040238353274e59ac0ec83050d3216f43188801109a0fdc4f4834d1a82312495e924b0c2e0fcc11b9184808f1c6c18289610c622004199964108364eec437886b10664f24bed85488047258438d8383066659046098e671c360d34a8e894e803f0e0c19996410d4a1c4c370802308961b2400f804701120a2410d905b043a0854c07860101425184260837b06d226cc8068742808f0e0c011801f0dc21a9423b86c9099e0aa422583332c821c6c38e87130096011c25285350419011e36480a1008e13744f2813680971b84352802308ee1b2426782a708960e0c0eb801f0666590438e871309ea13dc303825b011e603c29a89b3201a0da44a6401f8dc21a9401184770d92133c15482a708960ccc1c196410e3a1c4c025837906ca5a24a5a94d9003e0edc29a894d13a6403200fd75705fa11dcba9801f28c20284338404b86660e0c01182c9262a1b8435284770d92133c15482a70896590438d871d12c21c4c11081d705060ed4025864529b20c440f5853505b90a0e153844b06220c541be9781213607b42db90150f8a55b4141972104190886199838300460b2498a86e10d4a11dc36484cf0e3a0214044822108060df4447972109c1100e1548e3f114108861c1802305921b2422586e1076e100c3528477099e0a9c2d685a50441100e37086a5004611dc36484cf05520a9c2b98916876f0d4c116902885931b8435284770d92133c15482a708960cccb20871b0bf217fc37a89db009602243008451014259a41a9902880971b242f1881d0b6207b41db835313ed011e050980b29ad008e023804b0e261c7429986a507060ccc38d81192fa607640118801249a4b2484b90f1048205f4c948b8b04ae3222011c71d12c20cccb20871b0ec61d04516956f10d64f24011404b808e1bd44b083331b261b849e3840305920cec0254403a9e619142b98014859325846c993c70e261c7429983332c8253641c197d303b21bd4352871b0dc2100c18b86870d2200542b9862f0dfa21ac9e481eb129a0b249e989be83d707ac9b485c91fa9100e1c183332fa6076438d871d12c21c4c29995c7020a0b7620d894c80970da4380886b27921c4c38e853306665f4c1c1964112c20764a6c856705ba1eba023c6a506661b840258047095d012e15083830e3a0ccc38986a706d60d9432b82cd1b625f4c0ea40478d5e4e9c19996410e362584023804b05ba205c438841b0e010b7642293d30d25012e38e871b1cc1011e1c183332c821c6c4b0804b145a0e0c19997d3008e0414b2094d9274e0a8460682dd0195011e150833326fe62c402342dd8666590438d871d0e260da41b587af0a66274c082816f013a118c8578d071b3a4a3c11e909280974e9c35780231026205c3fe8871129e1bf431c83051a2e3354682869909ca11c402582dd096d0e0e19996410e3625841c193a7084a100c2348023102e106c4a744af8542133c2fd8365081111a621284032fa60e0c9d382a10c4e1a943708543089625c435789610e360e0c9d384af06661bf443593c910da1ea4b208713060a2004412841b08d215269e98cf288d30cccb3c83830fea5904a6c862712c207843d585bb0b8a170c2c682e906f20d9416382e5239a4174aff911c880710941c193a70666590438d871d12c2385464c8d0f07e6187c11286390806112c73c841b2309100e4b0871d0be21ac42128383274e0cccb2084691a06152464284032649109638d871d1cc21ebc19996410e36384c5a3842510de1fa43818e34884b258438d830507064e9c2128d068feb617424f80468f5f1c6c648468b95a21ebc58144a9acde203c09e813b0d1612a42538033011654a23f8caa30fea33ac3f88ce10d6a208c42c931919d21c54677994d0df9208e67586972a6a30c23facced0e3633a23f8cce90fe21c6c67647f18fe233a23f9c4f308ee58d42938515149a288c3ed47f18fe21c5467747f195461fc467187f326a20cb461847f199d61ac434b847f0fe621b4435881b282a54ec66e851929ba1fc23f9cceb1cd6337a3f8d50919cd1fb60b584228fbf044c49840298052479a242c16b090a108a3eec34d2aa11ecea648ab88f333d6c8ee80df208d1d3e1e983d725d913c630285ff01de13c23a1c9091f3e2b6a396ca930e82))) (q (ReplayFast.packedGroup 6 0xf3c7de8fc10aae59ea004c0091f7a006c77e84951f81006e02087c900a23ce400680091f7a1f343ae87d9007e3c6c027806d0ae215bc2b681010e46024400d8071018a016c76f8f8101263afc079801d1f32087c0b98fb907ba3ed421c83ae803b00fc78d820303fa00747ab8f6d14763eb200dc0511e721f243ad87d50f0e00fc78d806901c603740728f811d7e3ee4081821f00363e641558fc10562108452f8f56818b00fc78d800d009e01b4038805b1f0203141328fac818b03b401f8f1b2e12040409782df1f323db413088db23ee3f2c1028f5680b73ab410381fb041208047cc8f6d1f963d5cbe781b30b0e16a415e805b099d003601f8f1b009e01b40c381891dbe3eb41328f8101c601c40fd820904023db47e5826d1ead00260288f390f921d6c01f8f1b00123bf40808ee52bf2040c75f8fb91f8256dc29e862d1dbe061c3aa40098ada00fc78d87cd0fb204247da80410f92014479c875d0e8e1f543e3804f00da0024041815f1f320e0c7e580e700e2080c0fe82071eae3db47c081b30b5643dc12f824b04c23eb476f8189025e0034062410989663c82073c0dd28e63afa004c0091d7e3f0408284611f8d00269b982ab0d5a3f047e380510c5a00fc78d804f00da1f240208f3901ba01c43e687890ef21d1c2b8856f03fe3b7c0c3887701261c8c3aa810900a23ce429e8fb9049600fc78d87cd03fe3b7c0c385090c5a12343c488050eba1f643ea87b500da15b40738f2109da04d47da81df05da00247b68f992f26249c503935e81cf00fc78d8ead096204ac272852f05e21c1c7cc8a07099d01463ea879100a202f601f8f1b0ada0f3c1e683d1078a3ef47dc8fcb1f6a059407c875102c6387c7b68f9903f23d5a028c7cd008200fc78d804f0ae215bc0288efd02021c8cbb8808f9d7e024cbc08ede80a756dc76f4051820a01040ae87c9024e3f1c2aa803f1e36013c03681392202034c7c08071040e08047cc82c71ead00fe7e3805102ae00fc7d8856d070e5654b9c8fb509623ef41e4837f2e52054a028cf39011e014401f8fb100da0f3c0a98789100a13ac25893f480a3288c77e803f1f6215b40288fb90206014c7de83cf02a63f1c3e687c90fb21d6c77280ff27ea292c258837f1f69014e5118efd00a23ee4081803f1f6201b42b5942f101e132407f811b1f69014629e808e807f288c77e803d007e3e040298fb901ce01b4bc194bf2bb24fd479c8f991f7a12c429e820707a6047440588090f0e1f1c1d9941f05620e0c7da80511eae3f2c3a98f6c80a7014c047c08f1f7902d62488fc080a70f8401f8f8100da5e0c79c80bd02aa288c77e810327b205647cc8145040e038c02983c9016a507c2588757027a03fc77240b58ade15b41e480b482ab00f401d8efd1d7e055407a80588297040c0d241459f6a0e04ae48fc6817b02249ec403f807e3f0420c862d0179047603684ea820705e475f97a31f8100fe01f8f39011e4fd4258810314463bf40bc8ebf1f8203cc21341039e723ee47de853d07a603947de8f3900da201c27540f78c5a000a058d4d31f69023e40784c51f8d00fe1bb8f9901ee3ef41f180b1011e052c7e58c2f042a3db47ab880f007e15b42b58103028a04743f040f781ee055c1bb8f991f7201b42b8856d07a60ec461080591eda07dc10e821500a23f2c7ab8383007e20d440687c700e21ce425a80db03ca3afc76f824b2da10ec61e981570ade15b41f283d91f963ed41c188350fb20ec4258813a856315c42b582b103950e0e2b6856b0d9e082c1eb85ca82a715bc2b583928297083c047414589923ed4029806d02060f2cbae41038ade15b425884c91f6a0f2c1d8406d828a3ce40a18f1b02923bf408181511f7a01b42b7856d0ad659bcadc84b109323ed4ba88fb0828b0de47cc8153029605147de8efd1e36255c7e343619c3256dc84541db814e40b20bac175069a0d2468a417599a20d3c6cf411380061c4c089817508ee1b1c0b893c70abe01f4af883151446076a18ac47709b6138427a83ba83b71b1c23b81710abe01f4af886e3021605bc04b81db0d02188c4ec41db8d8e11dc0b8855f00fa1c4430186050bf257c49e383170af20dcca2e8525092612742ae978d085d05d61aa8171022714b4a4894d902260e0c363852d0e2218141b08343000626cca0181db0d02124c18b81752c85076e363852d0e2a0e0caf883610686000c0898315049652c44d994032a5e178438885f906f60de438985c721a61244a4e899f03b626dc46a93b51a890d0e23b8a232195044e1c1852d2be21b1c38a836108ee17c438983190226157c07d86a9076a0d0c6aa43b58fae217cac08e82868717c47388e7930f63262089c3830e2a1c4c18a87552eee044c7418d5506863792089c52d2be211dc36386e302250e0e1af838282271ab408983b50aed0e0e1b5852d06aa1c54a4885f10e260c5412594b11b861d541c18a2314f90edeb21810b076b1be41dd438386aa0cec12587550dc652c453e810b297a1c2c231824b0eaa000ca588a7d02160254aec85d712fa261483f86130d9a26eca418e8286c314b4a4884770e260c5412587550d8e621428983ff296204dc1aa836b06be34d4aec8a7c862b0c5429682fd0eaa1b1c371800300fa11dc2a1855f052a1c547308d990782379218ac9890e2a343a17ec7133169) (q (ReplayFast.packedGroup 6 0x51144328583294a2d7a0afc6ad013711e4a37801d2ff2026ca6d84ad04f251cc825409b803a5fe4a4393f50e5a0e7ca69871515ee2cb459d8b5b29a25e840968b630b3e46b201cd73302a500965a3835d156218745928715169a18dc012815506524bec5a4402596922c9438a8b4d0c6e2ac4164861d0db6189400e86b1004a2cd4a3a92fb10de21b418c8323160a1b9c9d397d315462bbc60688b7168a18f4c8b8b430b0211d42dd83ef0b6a1354a698c86804b2d340128b050f822bba012d3a708962a8c5778b450f5616f4012401d8a32057c00e8b4d0e2a146400e8b46804b16eca448b42803b00940af8165003a069c55f851f00062dcc34b94c910c2217c41987fd274e2a8c57e8039167e112c5b494530b7652249b2403994661cb2012c16505fe007404d81a70e2a00949d381ab154606cc40a88171066218c0e48b3d15f22d9401c8b2e83931a5c3d941b3ad322cea00ec15f0366069c0aa8abf0afe148c00e8b7310be206c3d281c903972d840408afc839352242dd97d115f906ce0d381550352125c994885f0f4a0ca40d9871515ed06ce040812b03824cacc8441a78a46069a0b2c52302ca069e0af98d116e905960af8523034e06cccc2816516e506ce0d381a503531c5455c41a782be28320d2c22706464d4c3394165ab024d4c42c94070a61057e0b2851902be2a9c577861d1431057e0b285190d7a057c55899431575057e35e81650a3218740af8aa3139e4f844359415299219ac34b932116920fd4597415f82ca18740af8519034a069c5a48697274e4e740aa885f06520bac14b87a50256071c0e0932b1685069e0b2861d279e2cbc35e994302c906965148b0482cb148c5b88519169628c4598415f8a460bfc0f382ff0a46057c0b281a3064623320d1c341053e1af44f9416595d6057e28c852302be2bbc17f80c51e65057e31b82ff0f823c1a0abc07902c905560af8079834a05545518ad502ae2b5cc858ae503462b8c56f85af00f21664a7941a595a62b540ab8ad732162b949e881a482ab2b540ab8ad732162b940d18ae302aa4f44569415582ae2b5c56a990b15ca068c5718adf0eca4f3c419861515b617dc735886d2912645c40d85bb02a9069600f8ae28347007c0abc15715c61c6c56f4165b2162ca4572415795aa055c0af990b15ca17dc735886b282a0c0444b950915b5057ec858b3915c9055e2fb990b15ca2b5431b86b10d2e53c4a458ad282ab1e3456741538b725f642d9414b826a30fc72f4145a4e24a2c12790e881c7019c08640c5818a038a09ccc4f204d04d684e8a8680db01b4817412f91b2175a06ec6a901b904ae34d8802821f1b8c087411d8c5a37ba00bc085002d046e74d801e82130f243a741038c1a13c2011c6e70045003e100800e82030c9483640f380e6151a076c6250855039e7368dfb0ee2391a072cbcb17760c8c5bd40e395ce2bec1918aa681bb0e842ea9880818b0314192994a818b31441968d7a817b0cf41794051992a014205ac34f069236ea058c2ad1345023e71c92ba80e3288cbaa950280df3e6c7f3999c80db01b41928321196501b6637832d1bf501ae28f83a3281a18a4b33845480b72f543904051a4de32548d082db253d01262c98ca10bc9010607581a2807f01ccc24400595ea2bf45538631000900762408b748037132c2a1400d806a0e72004cfc1001a00fc00d801d1e7203e40048fb107c2574a01fc62d1f81006e01f8f1b00823bf408080511f7a016c024875f0ade15c401f8f1b00823bf4080801b009e1c940048fb1001a0f844f68ebf01263f0476f84192f29014eb89855a803700247d8803d003500360068fbd00a3002405a8fb0801b003479c8051007e3c6c029800d2f023ce2029cedf031a0dac7d64051801a3ce40048fb100a2006e00d8efc80a300247d8803f1e36014401f8f1b020200f40048fb1009e15c42b788490ebe1c940488fc12e9a023a006cfb907a6039429e80411dfa003475f80531f8218b43aa4053807e3c6c0c38052801b00f40bc800d00b601aa006c06d0efe00340d3406b80da1fe4275405b80123ec401f8f1b00a312c425980b0808300247d8801b893e3f02004c56f0ad6002400d8fbd079e0e4a00dc0090ade15ac1c980411f720f9c0288f3902ca03e402c81f700363bf41e883c5017a3f2c7da878b02c6387c3c18f9905623d5a028c0411f72007402885571f81007601f801d1e3501467e080511d7e00fc78d801b1dfa0404afe8f1680a301041528fb8808315bc2b5800916d5006e00d8fcb0ad615bc00483d10725006e2b5856f00120e4c1f581610ae215ac037806b079a0f147dc8fb507f23e0400d8f39017a03e43c580591c3e1e0c7ab81cb03920aac11d82cf1d7d006e01f8f1b003600760c397b11dbd006e1f5806d00363b7c077801d0e721ddc0d4853b13d5006e0b083f91f020fac01f8f1b0036120c4ea8f991d123db200dc5710ada03d475f801b1eda093c33181e48037573401a974e8013010401f8f1b0faa1f343c487910e8e1de40288f3900120f0c037806b079e0f341e883c51f7a3ee47e58fb500363e0402d8efd003a03bc07a8edf1d7e061c43b824b049e3bfc7b6405b807e3c6c02785710ade04040a58723030e0244bac8ede803b00fc78d85710ada058424189d51f3232c47b6401b80120f447e583cd1f72) (ReplayFast.packedGroup 6 0x196c38d86650bce15cc1f6814f05424e2416682dd1dc1053e2b981bd056e1352059c57313421822024c36906f602bc1469345029e288c24a81b12f4e18b402482ab0166066c5cc904700760ddc33086653036298454a8a4e81670dec0d885f106f60ddc33083d480930dec057828d268a02cc0a7871b144612543168093009226dc1b88a7c80931c54146837b03360dc433285e7242210746278049088a1a8a0a7c37b015e5e9c1bd814881675e9c316837b015e05c400f8525016605261b889b281671894be988d9020a127cae380730ab610ba057c62d00f5024e27f949100f6005a043c037020a17d2024c443004f009c8fd4041882e2c82007c00f0166003ca4c966b2342003cadb903523360104883817f015e012450880791bea0acc8b74049862e52cca80404182d605a4b3580372fc6468400795b7206a466c020916502fa0df45039369296617ec383900c801f003c04380490125021e007919b010e01048b28d7d0e5a05f4bd39034810f003c1bd91651afa3f94396400f86d201248c38087001d04260be836b22c902ce0b5835301a1024e8cd91870e5a05ac17f90b11afa021c04940afa326466c883885b055e0552043c72d233608e411e916f206a5dc4adb8d7d21620c44a798aa323ee02ca024d1872336003c11e903529b20fecc0291b128e6020c042977122ca08e48b7823f05fe42c40848f291fca0cb44169373104e3b6c16185132c82069c35781d5270259ac8bf870f049e64cc15094f319b234ac68c89452ad20db43e88d26801f05ac17f91872162466c0499165001e053c0a881491db602bc8da910702fa06640d08499093620b481a8755009251cca6c94df0e3e4052007d19b2162461c17f816b0126459404382e9015e3f94416936922de0aac1b291a11afa003a057d16521621cb46be818b06a60d545538aa3157e093c12986bd05ca50ac9a4409381b20104ba49107206a05fc0498e2d015e45fc3a287c3065e0aac159973322dd021e0b5919b2326021c0209749220e216c81a82af02fe0552043d18721624594043872d1afa062c1a9835506222a9c5518abf2ad2093c35e886d22fe1ea48fb82e7059a0a5c0aa4087a32642c48c380d923363ca47f2817d206a51cca6c8087010a020c1fd9373104e523c0d3830105561ab416682c303aa4e040d7966b22fe084c387824f0b2e1ec479486cb0bbe12f48dd86cf236902ce127917e808364a4082804106e6466c1bd918721620594059919282cb0dac8d090b104a25dc481a8373233608f406f8207050205948d88553237105963ce873f0f4600ec85881092e5e1ccc8d28499236902cec9482ab06f6461c06c882d06c645bc8d09771040208e4128903501660a0420291b90f3e1e6c3ce85530f0a1d1c39f91b1039a56f4b9784390af6469405091a88167037c12894c50165057e3f3840e8213013c5e34007a432482c003916881af027400a4025804a06a455f409ba9120e8c314940d203a10ca012cab9004a007404d85e5155a2aec3589917156e52242dd86971cd620c44368aaf103611dca6e409b955a18dc55d801709fe586c43594152a122af400f8f06804b1c6c55e4017803a0094a4883fb034e005c2f2809b0a5258d455f8aad155e2ae422c98570e322aecbd38abd0d3239ac796886f288a20cc420996d0c7a2ada04dc0171572005c04d8715157d026e00b8aad0df600949d283990c4a1cb4001801707f65244372801d0a6e624c04d8aa90b5e0c0428b8aa3036617342f580c32ee2100204dc0250c6e005c06b85ed0446026a06bcaa3313e2a9a04dc851154d005e012815f02ca1cb49d283990c4a026ca4886e5003a035c76298012b6e51ccbb88015010a020c42980170a6e06ac0828a2309465db426686d7021106aea48801d0c4a4e941cc8ec530021b94a39801510a614dc001808327b206aa00bc01d01ae3b14a3980830136005c00194910a6e4f6400e8ec52ee25e9c948947301a6020c04293a507321894c0080152b6e0feca4886e5080a06ac082910309465db42d784cd03e62a8c533827f0802093c0619273112254420d5cec52ee24e941cc949108f21b94b2d84c70d5a21d49c6863d0ac2145c18d83391f6d035e9d283990c4a026c1fd94910dca007432685eb0a6e15cc1118517002a070c26381b3217a1ab40f181551f36187406b4017a74a0e7c1cc862507f61b9409f81ab0c9a16742f5947f08ae15cc28b8f2b025e070c11a810b0282294c1b2801683574e941cc862529221b9476298012ee2005429b81ab0367130c24441ab827e4f6409f8a530a9604149b9910306ca0b14b35803682cb1c7c0af4109a4260424315872682bf059438e802502ca58d404d840502be0c6433e806d06021cb4a798aa3201a60fc5b78b2d100203c437e80c314c5057e0128165003a026c0d58405307e2dbc5b686bb01e2057a0d5cb5b034f11e437289550c521a220b2c02501362dbc00180f1165a059439681a716da18740f58b0d06020c1444b8e6b25f62d6c18c832902aa0a0c3fb8824834f1cb45b796410632660458682d526265fea0b2c09b1fed057e30c8fa2813711e400e97f928de000c0af815501361a940b28b3b16da4ca442f881b060a13946a4880082cb026c3528695003a5fe4a43815f02aa4e9431f838b0732088c28b81e306360a6418387bd2736))))) (q (q (q (ReplayFast.packedGroup 6 0x36c90880e12b6e411a06dcee32422036c860411b82ce29fa08cc01f003a1492078c5731342135200fc11b02fe007c0d686fb01e225dc0ab8d810336046403e817702e20d7c63e4177835a05dc8fd837318fa05c20bbc34d068e35ca0abc11900fa007c0dc40f1803e06b40bb81b5003e25dc0d683092ad221ac9e4871b023234dc7a184e301e2007c08c807d27a61a0c0ab41b58e3620020bfc1ad003e05de37d871b216d007e08c8333003e046c03e8c7c823306b438d817f274e106c0bb817f0236007c38d8337274e1ab4c378801036a0a8428d86a702322e2c1b58365150e02b41669873144647dc0ed800e82ef046c00f83350e360cdc9d386ad30de06b44bb957d10e206d441093af0a36007c19a871b035a05dc35341b5803e046c19a8977035a1ac46798be303363314702417f835a1c6c19b89772c8205fc1848d8312ee06b4184871b02360cdc62e8321015a06d4a868d94836b590428d982a82ff06d419b963f2152146cb3c964102361c6c0d686fb2eee3cac23189bb1c860dac1bc837b2a5e500cbc097832cee07542f1817f0fe207b473289a519462eea0dac1ad0e3625dc0ab8a311ba5055e0d686fb057d046e4bb81df023606d40ab411b83be660438d811b15462c340d6863912ee1ac41a28229277621ac988948c8237046c0efc0f10e362c6a08dc1df045a0d4c08d40f181e2189c0ef83332c7e007a0efc1ad0df61dea078c1df0e3606b44bb80f1165a2d6c5868e6b0ad621bc36f8ab883bf1c6c5ad871d12ee10140d686fb165a0fc40ef8157003e03c41998003029239ac43794450fde31f421d843d0e5a2ae429b83a7018661ecab58aa3289e58320efc1ad0e3a4e9c0a4825b0e81073622286330fd506b64b5871d31121c6c4b081710a3606b420294d912ca25843898dfd064206b4056908306e6259c82241b9a92205c20d6c7130e36388c0d681b5866e59020d6cb6f035a39bca48871d00f906b64b0993c82ef0cec2228443080a05dc67e89d106d6066c0d68e47060a0d7c1b4957d10d621c49e488210d4a4f4c99390af09c6146c94891ed02323abc64041adaaca21aca0a959b190105de29d840506a6200451589ba82933e540014107993e17c462c830918d1040e3f88f231a2903e607c81031b4d03e66d181070bca2bccacd80f910b10486acd85e4820f1c546d441038e36368a07cd3191b4a39ac6c540ef8c96194c26a401194fa1d52006d46901de15d4067400b8e3e002c1bc8d3d10b5002e38f871b0e2a004400586e70cae0034b1080f90a4a0c4c30840f9801a588438a800b0e3e004432b86590c9a14340d6400d8e2a002c38f80110cae196432f8665274e1c6c15086e705f60d9417c84570bba4e24b3581b90276040c29285170a1200341699935093e159c2f28909020e2e445bd834b16ed02e6006803680870bec17c805880231c5415080432712004400586e7274e4f64326865f0cb21c7c1b285eb059a47dcc1397cb09b211ac29a40438cca0c4c00880f908be115c35693d9045a040c15080b90d9208c460682330bfe002ca3f81210e36197c0218177271a136408e807b1afa1cb2021c7bf0d5a041416380370b1e041c396807b1d22127c0a4804311aa06d48e18caf23f906d60be908a8087010c6a2817d1dd241ba0a4cba317522e545d382491755041e5328c47080e3e146be849f023a26bc53e8a6103620f5c70c8175201a066c0a48ed9020d0486a3f962081f300440428ea32ba9011e0828063042e4dfa00dd03b219e093486c400d801a5512008c2fb01120a8442d82cd0242004432c864d0dce0bdc32f866500360754aa28465093e08cc023401b836a1584be940118e3e3f3a005c3e7054200449bf816705a6085c02c80f501f2002c22f84570d5a1b9cb9f84fd097a12fc38d801b0c1e08cc11880750626108c4d98525179e1cb203ac00d0711006e150937f06ca4e22008c3e705421ab43738161039a125403a805908be03e407a88ef093212f400d965d274e260400841db85b6418a008d0972592486c0be8010839f183c11982310b8101d615081610d5a1b9c03a860f046608c40e78123093217020e7c3e7097e574203ac2a1020a1b9c17c82cd0bd6073c052807502dd0736287821b12a507260b08656837b5abc2f841b38bee06cc613832b1e662fca0d9c4ff003e05c20d7c55f2eee1cd20d5c07d0e5906a642f886d29d106861158d2a82ff59041d241658bf23f720a8c0850421050e8dc927705b64aba008d2772526425c9648e2d03f643eca4091b9212e4b9c90d92fd028600420a7c0f91e0505268ac902b22ba45a44e49150825f59ac795404980920dec1b8871f0e2a3b0c03d81490cae04bcb3a8a4c825f0dec148828d00920dc41b4871f0c9e1c5432d871b0cca01ec0978149029e195c23b8ec306ee0a3c3568125299e01dc53883a109ae4314be69618829f195c372903f1d8a523cbf18573026e183c21f8317134e370c0ed907c82931c7c1bd807b00920dc4761836902c204149b98e910e0a032cb3587ec825f0dec38f807b00920dc476186650cb6193c1b483770522236422e8161091601dc082857301ba0524233966b025d05260b09373218a3b1c31d40af89ee13d403b4049af4e01241bd80af0291012646c862d00921d541bd8495020a0124057828d06e20ddc1b4864f0cc2) (q (ReplayFast.packedGroup 6 0x2d9a11ac01f166108c600f8b1e8457007c5b6421f803e35a210ec01f1d15085e00f8c2a842b007c66c4213803e36f2108c01f1839083e00f8db88413007c7554205803e308a101c01f1cb5080600f8db483ff007c74941fd803e391a0fdc01f1a4507e600f8e4a83ef007c71341eb803e3aa20f4c01f1975079e00f8dfa83c7007c73641db803e3a720ebc01f0671072600f8d30836f007c6b841b3803e2eda0d0c01f1c41066600f8be6830f007c6c24177803e372a0bac01f1871057600f8b8e829b007c659414b803e305a0a3c01f0a4904d60ba875482131f7c54340ff9f6e14242f340d3800603fc00f872d03123d7406991b081ff007c39681890a7a46dc8da80d3803a0472064c15d0391030649889b2812306dcc0d405d97720ca45c8404d8a4e14ac026805d0122007c02e852702e22364026852b07ea06cc28281df211e30aa048cc0103b6301202ec01f0a4e05c446c804d17da06cc5fa404d803e0174293804d049615442aa854d054614ec06984d31d32042c5118ea702de562c4f890390122030422680c881a7007c2938171009a15442aa854d0546034c1a98d7c81a705c425895b7292e562ca4c80d3020a397c52981351d4e2a1c6c490a506de06241e990a1222e091c10389cc8143525c6be405d803e149c15185550aa20174be98171009a153425893a706a635f4adb94972b16526404280d32eae03fc0828e5f03a642848528cad026a3a9c6c482070e6101762698e990216288c6af8ea72b1610e4050404d803e149c15185552962030402e85510a5605c402684d314463a641608d5f1d4e2a1c21c831919ee33fc6808669197d013600f852702e20a8c2aa94b1018201742958d7d0dfe0ceca90804d026a025c084814702960cac66490311981052e00f81a11a1239cc9fd4147803e33fc1958cbe82130d9403f404d803e149c0b88555054652c46be83112a421bfc06088d900ba15442a6852b096214ec2ed8105152a390c0b78091021248548b283d3028e013435684cd1cc633dc67f8d0101920d9c277874a809b007c29385db0aaa0a8ca5880c102e235f437f8109208a00ec2a6921522ca051c2a895211c862a5402684b10a764da48f28369218e081c7194109830e2b1202ec01f0aaa0a8c29394b100ba030685f8171014235f437f817b02fa427c2ed90168143288c0f1405d803e030402682a3296215442aa854d0a4e12c429d847700ba1014050920f242a05c4be993c70212445ca7f84a72a5a24ac45a803d029a1ab43548e9915020234863814b040a082c0eb83772471042600f85272fa605c42aa82a30aa2483c46c94b11446176c6be86ff108e0da41888e33091e093c36481f5239d028600f805d080a0a8ca5885550a9a149c0c581870142288c6be81710bb61bfc0849034814353fc25386a902ee028474c887480bb007c06080c30aa215542a682a30a4e12c429d81e70332062c0c3805d1c6246c40b88a231d3204d202ec01f054615542a68527236a01740b841e7a41e4854718814d028e445c511916483cb193c32d857283c73a6468d41df803e309a0edc01f180641cc1968b82836714ac37581db2752353440b88632a8e566ca8481e303be2ebc73581b283bf1ab415084cd03bd078e5f78e6b1829077e5c498c51715076e5fb83f50a0a205c431959b1721073662e81cd0e3e31620e6c1cd16f6007c0ed8c5718c2077c4358871282a20840f18c53154e4ebca848443105617920f1c01f18c254ec62f41df98c631547358c5e83b7007c6318c6106ce317a0e6c71518b9069e28c81a680731aa401c41b5836a0734833823920990736120823d244906d691e9281047641f200fc71d003d06b62b681cc804b0094555417f99ae32d20bbca8706be517a0b3c4710d6a15b433c83ac80734cac1cd803882cb206c3d297d1300e04aa09ec32b0e5904ee09d813d011200cc01881ed02a50566ca98ea8808b1bbc378866d0cde17a4022830682af43d429e90f8828b1ab4c1a40e19a8a437200dc01b0289036e33b919481b34a2c04cd0d90316477202ed3f51446042c9ec805d026901a632086670a3a0592029c0db013201a48e880531e9a038486080d923ba083c0b3890a80d3038486080d923ba19940ab80e1218203648ee806901a605dc8fd89c302b105de07090c101b215120abc0e1218203648ee815704aa0da48fd415780d2038486080d923ba034c04c8df1013201a407090c101b24774029817f243e034c8e388790f161e0c0ab92050afa563c155829314060b3ca2d41578132034c41e80528133038486080d90cca4772034c0e1218203648ee80531e9a01a432e8651013206b2034c15723ce06d412580e1218203648ee844300d2034c0bb826723f60b5c0f487390f5a076c90b995527d9076e0bf97b5243d055e0708156836b05fc2cb8e4507b60eec01781ad80a6034c05b417780a63d3417b415985ae05648f3821b00b10386adb805382ee014a06ac01f0e41014e82380e124221e64332904700a6038490884630826486a029d04701c2484406a879901a63d340d680532bb60a4a0d6d04701c2484406a87991e9a097413485f3208e0384908841f243505fe06d817702fe59ec3cc417f81b605dcb3d91dd01b256dc860415985be0b5c8b3815923cd05de316921a82cf098c17b4157a18203641bb91dc81b7) (ReplayFast.packedGroup 6 0xa8416640b181620b2c0aa420d80e616ba03fd5b7013a2a1c316807f136506bebbc81ae80ff01f4284807e823f0d341a48c3a817b02f408f820c846755f41824217a72e1402106c185123507860bb83250549006e00d81cc835b06b410b41bd86463dca0d6c715040906ae23c855f00fa52420c3cbf104b61c545fb81870e5906a65aa872c806b0d5c3238034830f2fcc34b86b10352206c3d28bf1177e0c240c38b9b175e0cac09597d1038216ec5c0979d01022fba0c3c6970d620d2caa8861d1701059e04e93f68293467494d82d92575043e55d8ab120be2aba022d3a9272e011207ec0fd0419040e2f881030506041c6ba89691b3d03f60878abb01fa038403780e1021e03f45b9887315f1043e07e80e105661cdc03786970c3a043c39698bb15f9043e34b86b506121d9c57540fdb1421c54400872d01c21c54182869731762ae2070cb0d01c21c5458940e18cea289c58740db89fe005a05ac5a1016a34a2069c6ad0c450236003955c80c71aa43504047a792505428340438b9e078201ac7150e2e00d436295f100860c14400820517ae1a5c14f872d064a3dcc5c54035860a1c5c37180350d8e4c7c38880430e5a01f42a18295040a2ffc5eb8697064a4d4c18385e90861010e2fd81aa806b1c5c3aa8035000e17ec0d58710806b0c1410286970db200d44008bf117fe306c5fc8bd7053e059a01acbf917e213948448c1b0b362f8c0d38c1280270c9439640118406200410281fb03fa004c0ed40078e2e00443aa8707000e0dcc1aa80072a5e0dec023868729e6564cbb883790581001e1aa80470d0e0044001804301c21b1400394f3062e643401a8a7d065a316464b84df186500d634394f32961001e1aa80470e2a0044001803509c617c407086c50d8e0cc418780630c8e0dbc1b8827704e63474adb97b1292e2ad404182b509a24dcc06d892d0d9e2b0c00387b7031230f2031c01106620d5402387150be200d436294b106de606c3678a610bb20ad43ac89430e761e52023c6c727e9010e00882fc806b004417e80350022626201ac0110be21a5c01a884f282a1c544f78002806b00442f88d49006a1c546aa4035802217c435790870d8e1b141aa8035080a4e9c1988715018e2604a6c8c99035a000a01ac5bb002200d4a4487151c2900d600886c50e2a06f2008c0113199006e056818680230d5407086c50d8e1a1433d80110e0e1c549fa8e91003605a43f683fd0a2659aca7a85fd20460dcc22e836f2cca57bc4ae8d5b324e014200dd7d3003659c44cc92de803701440f8808d1b620ef437440118e0e004419883550e2a0384363830f06e60dbc00d864706e209dcbd8803504f2525a01ad3f500860fdc014401b80221b1c9fa837306620d5438a80e10d8a0dc401a805500c6011c00d8ba4808f0bbcb7f80cf010609e49b980472295018e12b80632079011e39682ef02f2404201ad3f503e607d40468db1006a0ef406d95db00860fda008c3550e2a1a1c08780e10d8a1b1ca79831727ea6434008804706f60de4a9797712b26344416080bb857e1cb2023c047025a095c8d1806386922a8a023c72d05de12846888e7d2eae4da4a7c89848087009cb23825701a5004634383550d0a1b1438a8043278e0044a48846280870c5c119966b0a2e00dc0a389830196011c03190791611004634394f329620d5418b82330d8e4fd4b358715021e03843628033278e524405d8043039e0efc00894030e5a05243ca4043872e127c42d86ab06f203f402140119a5a0efca01825700220cb45c5410f8e0e1c54115868706aa0384363810f06b20dcc10282578336095a087c205025a066c087834903f5043e33d91a3021e47ea122c085051260ea070c0e10d8e1c5c38a8e4e835b0cb40568d4e81c31b1c38a8c890e2a1b143638e5705aa0b3c24b869705a61c54acd88630ed6217c3d2886110660cb430e83550db21b14363867b1b22341411297db28a639542dd81ad0382252c09582451a9609f419894b101c106b62c785930c520e2c34981ad261a2faa16ac49705a61c5434383550a761b1c323822d06b24e9c04f837306e20dbc13b8d1d2b6e36445fc8d4b03360bac78a91dc85a71c543638b3a859f1b1cc8342c98d2e1af43ee417795fe05dc164832d18c90b266e38dcd1b7e05dc8398dc883c318f431086a9310264d48fb982731a5004e0f0863500250b1e38f87171bfa0c140f386972c2639ac6e942c584562c6c59d908916590b0e71b8e791a1e110472742c1acd607b416092bb251640f4845823d03990b0616082c3233a46248c09195047a0b5c0e642c3831a436486d90e3047a0b640e642c1a06e063480c40cb82e2032c08283a882b3542472a40118bce004200fc01f02b1016e00f805a857f007c1f642bd803e661211bc01f046d01be00f806e818b007c06240e5803e0392073c01f01cd0ace00f8f9a8563007c1ad42af803e0c6a156c01f32a504e600f8138854b007c71242a3803e605214cc01f189d0a4e00f841c8507007c79f4281803e2f6a13fc01f1b8509b600f901e80db007c036411d803e0472134c01f1199099e00f993284cb007c6bb4263803e36ba130c01f198d097e00f8bfa84bb007c6ea425b803e2fd212ac01f1751094e00f8bca849f007c5b8424d803e3a0a124c01f1695090600f8abc847f007c57d4239803e))) (q (ReplayFast.packedGroup 6 0x57641db40318a5a524436387f32be2118c0899777062a042ca179783004d00a6008852d060a1a5c1aa95f10d8205ac0b4931f0c0a17e43638d79310a2644a4886f900520c64018812f062e4e742118681145e276442f838109c6206cbfb86551a925aea014c35502d214b401483792a060dcc0a440298fe61b1c29683552922118ca7294b102d2044caf898851af201241b780fb09261ffc0148027124e0fdc16b807723a1016600893950dda399c30d805880d700449ca957b1cce016600f8e12807f004430a9541003e39c201cc2c702ed00ce0088bf92112061a017c02f1aa100c6008861b08520cac6a0402f86562d1a016cc2500224e9c239802b90d65054a9a8b8a80471414b4c83f51c5d007e0158023003e4caca448219074600b428f8435094e13ec6698455070900b6a448023005e00b4301860b265608640e98a0100560e8c314803119a6129a018c03101e100b6017932b2912086401181d3005a0e8c35486290f2e0ad41f48978805f007c01180328057007c011932b29120864015802f0bc200ce06a86c50c8600e2017d32b2912086401190fc80574caca4482190046007c87e851f2656522410c83a30bc200ac2908161127500ae28f932b291208640e9802d074600e41c28a8508b602da011c023005601b428f85190232007ca4485bb002200bc7308de50d1e3262017c011060a1a5cac0885f10b2206ca0393551c9a04046eb402ba6560744a448219074618a4015826b094e11f41f58073281a10cc07a805909f64092015d32b03a21aa4091812500e601ac04d40238dce007ca448629005e174401185a726f616942af838f09a9008e00f948907461aa4198803f006600ac01181232b5e17d421a851f023500fe314932b0746522400f81d1290e00bc19886e700e6073c2b484d50c86168c04b855f086600fc29c848d0c5a04642048163136500be99581d1291208641d185e119a60fa41ef806e803f4caca448219074618a4354801f005e074422585e119a628841f4806fab5e15a404b803e805f007c23b932b291208641d186a9005e12ac03786c921461782037c3a308ee1aa401784ab2cea1b9ca4494af0046133c873808b054e1e5c2d280f2805f1b9c23b932b291208643548cd30d925354267401f834e05c2008c22b00de02bc0f58201002207f4102801f0d8e00bc19f834903ce07ec046872900f9007e00f81e3005e553c40c939b0eea09340cd80110d8e064c06181fb29ca01f40a693a7281e079a057c02f0df60352037c22b040200bc1268205033601bc0f3835306aa07ec0f586bd198a07f2037c22b005e0934102819b003e078c10082ff0e1207ac1ab80e703f500be38b81eb060a0ab438b81eb005e08141a68200805f08ac100871703d608cc43593c910da206c3d4886f106600440268305003e078c9e981a1293611dc27981ff005e087c9d3844b03f65f6c0ed402fafa20b8c09482a2803f00bc0f5801f005e07ac008806f03fa081440086bd0a4e0934115819b198a07ec115806f0022149c110406f805e07ac00f806f03f600bc0f58205100200443f9824d069a08ac0cd93a706a6099495d837323f501be00887f3049a00bc0f588010d7a07f4102806f198900be01781e7100200443f9824d0d8e14b4a7281fb040a07f43dc822a805f081400886c70a5a53940fd880106920d54aaa81fc803f0ab418240118402081405881eb0e2e093400881e7003e0c12008c0b103d61c5c00880af0119004600881fb069202c40f58203025a190c0fd800703fa04ec06180b9216603444c5802f02a502e638694b1215502c61a68203060a02c410f831d0f5221b411940b181620c149d382ac8163080c0fd86c32ace21c43b9834d025a02e40ca40afa74e01f4115401f9002081417f820309ca007c09686c3015e12e405881fb045220e405cc0c303f902c61d3833f0c8e05344dc87bb0f5239ec0fe81dd07561bdc0ed40af867e1fec98889b9029901be0cd822a80931b1c38886472be21bec02494b1008206b436c83050d2e4b0c60d8ba51716089430e94a510c260cc21b90e280931b1c38886472962061c020d1ef21c6062c95d401d81aa00161b8871f06d2007438a80af000a0124146837b1546000c1bb96210e5a010429a811908b9010607f8139069e009c2848fe0803b0014024837b01fa1c54020801d00de02c438f865681630da4b3597bd00920554146829106f603dc08e80cf0e5a0ddc33280b108a601de0c5815680df01040028369009203f4b3597bd0e2a0a34037900d016101be1479752803b5e9c020800506d2012407e966b2f7a1c540aa828d0522007400b84ff00de13e475d852f02e640347cf406f80920074bd3804101fa1c54146828f06d20deca05865714ee0c5a020c10500920da400293690e3e000c146837b2c421c5409381610192007408e900d004d0016024828f06d20ddc330865b000a03f4373966b10b60a840f2810501720b32002c0050cb619841bb828f06d21b9cb3583b910b6079408280b92c310016146804915461c7c00180af0cc2193c38a866506ee0a3c1b4827d01c2010403b937f06ea1054159806f0d0e16cc00281a304862da203bc28d00922a8c057829106d20dec092807701ba174c24f8a6d1fc20d149b2404181c21ab4a67801d301e0104324806f2679096e17f806e84af) (q (ReplayFast.packedGroup 6 0x2b40cc811310da206c3d481df00b200140d682970d360bacbe885bb291201240a587550b7a25fc108825f00be026c01f81dd001a0b84068834b04a9044e0d681018d7a03eec3f8186815b06b412986bd00921d5405682550696561c43787e902ba1cb43818186815b1cb40ae861f06a608b4030800504e64e9cb9980d1080a562412981df03660bac05682bf01f6052c02586a90b2a02340b2838b07de057a07dc0ad038a16fc1b7904881ef16ec06a40f5801a029a079ca012e6603c2003c20d000d018e03180068087010c00340ed81da001a034c069000d008e01180068017002c00340ef81de001a049c093000d00360068006805b00b400340f1a832001a002c005000d01ee03d800681cf3a7c00340dd9cfe001a06acacb000d03468048006819317b400340bda762001a05cc5eb000d02de7ba800681635da400340afb102001a053d867000d0286c8280068137609c003408d8aea001a03cc561000d015e02b800680ef595c00340758b9e001a039c65f000d01be32c800680db194c003406b8c9a001a032c64b000d0186320800680bf18f400340598c4a001a025c621000d012638f8006807f199c003403d8d2e1a7c2fb40398e2a001a01ac11f039900ce013825102ae4302018c47b00e900be10d8150805b0b74bce402b830a02f2014c2810359008e198800a803300f400c401f86761e9a008c24b0f25003e2408e8e800f001c018801f00522164a038275001d001e007801f00220c14ac08859280e553c596801f002200ac182958110c61dac4108859280e0d5438b8007005a003c01a954f27a6140c0cd93af08de06040c185410886157c08a80a709c601f4af8871100463814869842d093a5782015c00f007e00bc0158033007100fe007801f006200a46fe8859280e4d1c3b683028073007c37880108057004430a861b0056371a01ac011001e007c01f811320861bc200fc01f005f012c007401f803e00d45868011005e642c1948ab8806b007c0188b6e803f007c008832d006232d40178264803f003c00f803390b2501ca9b401f8022542400f8061291500c601c802c805300449ca957b0051007e6f6801f02ed00b6018802d0022003c3778859280e553c0c34031805a00cc42c8031184a004401a801317ad00d6008802f027a2eca019c447002100c60089615001d00b603080108057007c6f640299c46007c74a400f801e00b43aa8049005600cc007802d00525244017807d000500a60168031001e004418286970052200402f8de4805b00c400883050d2e00a4400802d006a01646eb805f853e0cfccb280fc80b300b4400812d060a139401580330a32012401493f52922003c38691b504f215940504049801e035201ac033002e00b40158033001e016400381aa805b004401580332922003c1828697006a1cb403e81ab000e00b201acbd700520bfc07e8801053e0bfc018800f00220c1434b832501aa4d7401a822e8067017c0198049005203f40088031060a1a5c02f939d10c6208442c93471002552c6c38dd680bf003c024802901fa00c400883050d2e20043aa84bb1bc901660088031060a1a5c9ce88631042216498c8029100255a46c38e5c809300440248031060a00a40198059060a00a416240598d2e64e402c4033860a00a40198be280b3361c85693ae809300ac23c800f005220043aa80491d0a001c2af8d55052e0d54001807d011a57c41614049801e1d5401cc031060a200416480108063004450f8011003e3cb2015c00f01aa003c73080291c9a0c1440080110d2e00ac035885f103625fc6a8802f1bbe4d542dd856310b24d1c3fe88611066139435b8c91044e09bc16c82d71c6a12e439583a730be39a2017c007032100ae00880651bbe001c1aa85fb005d003e008800f10021c5c7378bff005655a400f886b3182399a015c0110572003e01c871700220c1434b800f184a00ac227400f80721c5c28a80291002003c72e812d006212a4a6c817f206900c6400802900621c5c0078e5d025a392401c8011060a1a5c00f93f51d2a32d4a9a832d10be1e940408d6b274e0cc4a58941b1a49003e400830500221a5c014956910d65054a45800f0d26007c0ac400f90020d34096851500524fd48d0802900624fd428a830b001d00e60188717060a00a4400872d16762cb40968b6f069a55a443688710f521dcc1718079274e2a8c06181948063200438b90b70eda0c140088031061255a401c886b003e0122018c80100220c1434b80291bfa0a7c07e803132ca007c78e402980522ffc02f880100da2d1c02c86c70e2e0d5403e97d32be2539473481f527e6341a02cc801060a1adc008802900da35445a3832b0d3e2ffc737834d2a9a0162036c02917fe017c23b80110abe4e9c35786c71a0e39bc18295670d2e21aca0a825880bf00a46ef805f00cb00441928b4680bf00a40358859268e2d1c0148ddf00222004aa58bfe805300a44004049b18237b2018c0111c4637f430d996480531fcc06a80290a5a1b1ca72822f006252440248145026e09b41b2835f06d652c4aec80732535012618286b7005214b436386e506861fcc00881132eee53941178031060a524423f84630092190c6f1836b06ca01b42f3929b09c613d403790570b76017c032898b00e729f41fb4049aeee0122037c4930c45012629686c7062a) (ReplayFast.packedGroup 6 0x3e5b986b30b2e00645a68abf0c3a003c5b093650fc605543568049000604640888e010caa1d8459f400f805a003c42c940710c204e4011804b00322d340388aa3011a0fbc282407180322afc30e8b4d044a53dc599402d957e18745b9869700322d3403893a715464e74112802c80e32afc30e8b730d2e00645a680e1044e220c016c8610dba2cca00cc0710092000c45f88bb16e61a5c28c8b212a76217c431881b1042006407e8b3f0e5a13949aa8563041614fc2a0844901420ba41558331018e0ea4caf8495025a14248db401980321cdc00c80e115fa0a7c5b98697037900665b980710092000c28c8b212a76217c40d886110661fa430d8479157e00640168b6101b62bf403a97d116d209c40aa402d8fc6055415083310abe1abc2c0401980e201240018b73005a13a455f8519164254ec42f87a510c21fa430d8697117e16ec36780db16c24d942258b3302aa04e499f962b038e071415d80a9071a0a7414d801881b7012c50d949c805b2dcc0388519164254ec42f881b0c361a5c06d85bb30261b541748afd1a92055422583a902d600b49b240dbb0261952050c12502a901c60738b330fe6000c23f8b730d2e028456493931642183c301861b2916111443087e908160e2c06d807109c651ea038c45d00e256ea06dcb330006065c06d40a196e61a5c07387f31666000c27f80a1032e037406dd48b088a64fa050c51101ce1fcc5b98b3300061b9427f80db014203740048697080a51ec39784e301de2a8c11680a30386525408f40db81ce2dcc34b87f31666000c23f844301b62c847e7861b291651ec43084e30fd2631cadd40a181ce2ccc3f9800309fe0284907844501bb005c59040a181ce00245b986970fe62ccc0018005117e22ec0ce819f0142036c590947b0e5e4a3497f84e731dd028607387f31666000c3728005088a2c8402c81a701ba03b45b080a107164d9470040e7800a2cfc5b9867d157e1a5c30e80490006139432a94c90b76218c410853f0886039c29b948e824b352457e402f805e1cf2091c313038504861a7834d042901c603c8fce80df0dcc1bc8070801b01bc006411fabc6129c87383812a5904760048533023703fc70c4115847e2bb4577803d042e1bba089c9b11a660d246644101850a1e7ca54810126024bac3d092a882030db41e392f681ff1d347bb40e59a4203fa040c08106560c9c0ba4081985a0cb4130402381ca0dac072837301ca008c04082af01ca0024bc0810102134aec8ce818d21c50406bc180e5804603ec07240ffa1724562072c0e503ae008c157800900826514adb810513650396072802301f7012403e40e583ae002407280952b6e03ea072c0ff03ae039401140ff83ae008c4d981d7001259d407dc2af14f903de0048a7d01cb65141b2810500fd03560b888d90cfe1a142858108817718b4a2e40818aaa01f202ec535009a14e201fc03d0ddd008e01c815500120384005831f0d3e03840048afd31762afa009c0490005002e01c82b28013012401c8013179a00245dc802300ba2e44994885f0f4a002c0048013179a00fc011801317722e44994885f0f4a01749958c19010230a201fc72d004600240098bb917224ca443087e917d21d52005c1c1025630a2004c0390026008c01f8bdd1852161434b80bb10be206c04d8013007200fc5ee8023274e002419882a1179a0ea41668a2323ee002c39682f51a2102ee01194c91721002e1b580130046002c17a872c80170ea43aa8331001603fc396849500f64b22004c023002600e401f8bdd274e2eac1988c050e5a2e4430e832d044a566c00488610e92061a04dc3310016001417483650da603dca7a403f8046004c01c8c29179a1a5c14f81bd1721004e01f80130df6008c2c28bc90d2e0bfc01180e5039a187404d40458f3241ec0ad8d8e807f004c0d480228027004c01f802301f61cb405d80d5008a4f8443594152a120482022c0d5007e004c07d84790abe1abc9d3802317420114a8440d5807e004c07d80bb0662002c00284790abe1abc39693a70046069c05380d516ee2e8c196863112d9035601193e110d65054acd8b8d2a762dfa05dc4790abe1abc9d38023172a2f2406a80f9034e02ec5de40d58662002c00282a10c2a542442f88590b024c642dd958701aa58ca07dc03f002611e45ec872d01f605dc03bc3fb2922146403d952f00ee368423640fb804602ee3e58186815b002c00293a7014e1f3c4c0848503a24102022c859263203ea009c0ad0046004c0d48bc28027004c02280228027008c00980ad807e02b45e88bc31802008c9d38b9d27c221aca0a869729922e0a056c6fb0b0a02b49e58186815b53bc011409b8ece061a01fc023007e1a7c05686ef10b24c6404d818720e604cc9fd40ad804604f401f409b815a00fc04d8bc3030e008c09e8f32815b008c01f87550e5a551c42c931910c21fbc056822d01a2032405f81870c6e39aca328be4815b008c01f872d2a8e216498c818727f639ac2d0409b804600fc396954710b24c64080403f817617dc0119073030d00a695d83730219008e0148005015a066417f8253035a026c0d98267004600fc0a580a729124184108403f813606cc01182ff04ce094c0568199022621b440d886f1066077c02c80050d325f6c108805f089600fc12f80490b764d543aa409b84a6)))) (q (q (ReplayFast.packedGroup 6 0xc8412e400f8012000c0d78097013a3af2006c3530001002e1bc85f4800f0dac000c04900720074024800f00020cc41be94bf0016001c08d400ba74e52c2003c07b00050006003809d019a0dbc0248003013e001c00786e72b6e002c0008013001a0042009c003013e0c640368065016604140144011a5c64a840018011092a0432008c0270be21b3c96e4007801e012400080070632000c04f811b27b2288c04194730051001e007804906fa52fc003400f86e659ac1bc97712f06012401c86e72a5e003c35682a12fda53d406582572b26183c28b81d5006202b426682c0801f000c1b98001325203ec047400b86620004008945f0005001e005811a800300e400080190012003c01a861d0662044c0018049026a4d34431876b03360dc418c801706761b9c4568181261a00ec0558117000e0164a58801b0042046c04c801327b252fcaec80b301120194035805f03e6484c65e8033148e52a2010c003066203ea00dc009021605a429a811a80330cec00b80010072006400480cf268a003c1be80350c3a00e4000800f2eae02d434b94e10676026c35785fa8033002400b833b003252fc002837c803300e4000800f002e039401a832d0005005e01c800106e601241bc837b000654bc00b8009001e044caa388630ed60cac19d97832cd6065cac98181006a074cbb88c1f031a234a00bc0492a5e000c01c80010012003c19d83732cd60de4a7a83a904ae032c11180351a7a07040ea89411056001e3518cf48003001400383730092000c9d3807d000e002419d8017023656dc9d3800106de000c18c824b292e02140419373007e03cc42c876f02820cec08d80bf026241ec00c818f28b60b640224019831205e481b401781a2510c9ec40138006004c51193d901063e72009c00300120cec08d95b728ba0046a219372800f012419d966b274e08b4003822d2cd654bcbc0873c801701f4001400786fa0084bab94968003004c000800b002e4e9c001804d002218b400380890721001e000833b002e004c001804d00164f1c01c93a70012009400d8327000e0dc400897d3045a1cf404e816f020a0062009c0010016005c01c8013013a56dc0b781050a72006605d8002802700e4004800b002e0cec9fa8539023500060058017067600e4009800127ea0472009c0190072005c00593a7000214cc009800326d200b61b789b280270cec00b800b013a006401c93a7001200949fa853300065f4c0b78105026251740a3906503b2004a00cc33b00160064a394021805e0df200cc22d010a0a2c07497d30e790006001833b002e002c01c93a7001200949e3801b064e006400380110001001e00494f301ae0102000d3a7002e002c19d8019000251745118dac80030dc4be9814700c2001c0828477061a08b437382452766008400081f102ce1b2424384da803300e402e800b801200e400540178072002400c800b8016005a012c1b7069a072200dc1cd069a07a200cc33b045a0decbe9837329e60aa40b7809d0e7a0124a97401784120d34107401384f6516a008c0032b6e3a64004803900ba03fa007c121001d002e01c800b002208b49d3800303d203240fb82990092087498687690fd21c0c0fc4011801600e4007cea10692084a005c33b069e0d3410a8005000608b49d380d101e20324adb9733003607240e6800b001e03e40e280fb20b1003e02580f4801707349d381c9045a001407881dd04c6002c07c804b107e023402494f301f60dcc28688b3316d000e00780391d1e0024009800280170d44c3e40038092000c008800f00723a3c12786b1046a18dc9dd886f0fde005c005822d01a2032405f94650461004600180190016005c0b58039001e3a3c0048235154652c40618ddd0021006600780391d1e093c3588009046a18dc9dd886f0fde005c005824106a62a8c11f953d10aa08c411c805f00ad005e007824f001e00e47478249146208d2009c34d047d002e005800f80264fd40248019002603f4002800f0df614cc08c9293002e404c0048025212e08f411d92c912da4934198836f0bde5ccc0a18114804b56dc04b97491e49006600c8319002603f40128aa3274e03441a988a9292d009600c800f00120c6400980fd0df60d3cab2886b282a009430e832902aa02b48054025a82a2aeca9d8024803300b4009800f0032404c30e80fd02d600f43b396590c622caa01ec01301fa003c37d803d26c21f3a016c013001e0064809861d01fa00b434e8697007a2d749d38042805b003c00487672fae2baa00ccabb001e002434b86ef10b24c64ab481cc802f004c087800e8027004c00b800f081a1bec00c987f1601006600786fb01c221ac12d8046802f004c007840d002e05549d38aa30c72426200bc013001e103451240138026003c00486fb002e2bbc00c80e120361034380886b13521cda00cc1cd001e002430e801902aa4ca4bea886110b2218c55187ef26322084030822d00f22ba4a508aea8033003c0dd8fdf15f1005e00780092ad221ac988801901c200b40aa93a71546005c225806315762d9442a8b2e80c70e54164800e805b003c004956910d6505434f93292916009200cc00f0612385c55d400f807200645b98697001e2da40168abf2992217c43187a500e21b2422581550272018c0e54071969a1a3459f402d80322d3407081a5157d) (q (ReplayFast.packedGroup 4 0xd7c00695b700420ea400a4021a9b2024c2ed401f809201ec004800d29623c9200aca7d037e02040bd90c101860a4a003c009000e008c04e80eb0f1e0054c55937e803307b495c80510189004e01182ab0012004c002807b03360df409188d92eee3cac8818105328a288c01b8a5d1732299479280a5007612540778018803b001c004401b8012004e011801b00de004c46c801b1446008c356807b000a05c479597770216034ca4a881f012a11e423382b7046e028c53280ef017202dc9ec808b011204fc17d83a50162029c03481ef19b628fc060835f01b2007400f8ee928b21edc746803b2119007649a81008037006c00e836b06be09fc07b401d80360dac03d401b8072004c2f8801b06f6007404f827f0052565c010802480530de40a7807300ce3902012c067036a041a010c37906f654bc01280210be2162413f8067267a3602012c0230d5a09fc01080af0b16029c02d87d30205008679581d4803b5ddc795802306e60de4043809d04fe042200dc03900f6046cca28105002656240714013807217c414180131bd6006c6ed8dcf04fe3cca00dc02308f201da009c5f105060c940338171034e004c9a58d96803302445304017800a005ca5491d306de3a0200bd71d2952475c16c9154802717c41418843020d00460018269065a) (ReplayFast.packedGroup 3 0x10fc35682ab0092050483d82d1000a006c0cd91dd040e0054125801700a6056c19f834d00aa591c6ec954926b1005e002800923ba046cadb824706c21e048ad80df009e005a00ac00d0012046cadb800100560432006c0012bb2207ca4a80a50146003400088d90092001405e801b017200ac013400d86be0052000c009009200041af807b001a288c00ad3d9010651cc4d9400d80120004006804900f60d941af8005003e008400a84952962606c5458a7d14ba29940d88207047a00ec0be828717321e7c3d197af0e6629840399210802b012403d800900020d941af800d075201fc00a4021809201ec004800106ca))) (q (ReplayFast.packedGroup 2 0x28c04e804906d60de4a97873d00560062005d777004605b4082800a801b0124000800d001e0d7c1b28012801f00040068105328a288c004804900f6046a006c04900f6000400a800d0046236400b80d506ca003a00bc35f002b0054004800d023656dc0164015800205c4004800d023656dc0119777013a) (q (ReplayFast.packedGroup 1 0x32002c00503720dac1b99777000a0124003801b00125e0c0cb81090072078415e82b10b220042002c0050092027a002cf2b261e5e0c00280390016) (ReplayFast.packedGroup 0 0x1800500020074002c0050072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37040 : (runProg 6 (evenMask 217) (s37040,get4 s37040 0) p37040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h79 h86 h91 h96 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37040 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R (R Z6690 u46 46) u47 47),(R u1 Z6 1)⟩,⟨(R u4 Z982 4),Z4590,Z7463,(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),(R (R Z5033 u79 79) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),(R Z5585 u124 124),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z167 68),(R Z3982 u78 78),Z6843,(R u68 Z167 68)⟩,⟨(R Z1203 u32 32),(R Z4722 u124 124),Z7643,(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),(R (R (R Z5144 u56 56) u86 86) u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R (R Z5847 u56 56) u124 124),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4162 u86 86),Z7038,(R u1 Z389 1)⟩,⟨Z1469,(R (R Z4815 u78 78) u103 103),(R Z7840 u47 47),Z1469⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5267 u103 103),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6134,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4326 u91 91) u103 103),(R Z7224 u47 47),(R (R Z675 u13 13) u46 46)⟩,⟨(R u65 Z1689 65),(R (R (R Z4910 u79 79) u86 86) u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,(R Z5447 u91 91),Z2582,Z2582⟩,⟨Z3488,Z6453,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3762,Z6737,(R u65 Z23 65)⟩,⟨Z1018,(R Z4634 u56 56),Z7499,Z1018⟩,⟨Z1965,(R (R (R Z5051 u56 56) u79 79) u124 124),Z1965,Z1965⟩,⟨(R u117 Z2780 117),(R Z5703 u56 56),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4027 u78 78),(R Z6898 u47 47),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R (R Z4750 u78 78) u79 79),(R Z7702 u47 47),(R u121 Z1268 121)⟩,⟨(R u106 Z2181 106),(R Z5178 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2955 57),(R Z5867 u124 124),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z469,(R Z4187 u86 86),Z7108,Z469⟩,⟨Z1508,(R Z4848 u78 78),Z1508,Z1508⟩,⟨(R u106 Z2386 106),(R (R Z5307 u56 56) u124 124),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6206,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z771,(R Z4378 u103 103),(R Z7261 u46 46),Z771⟩,⟨(R u106 Z1752 106),(R Z4931 u79 79),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2639,(R Z5494 u91 91),Z2639,Z2639⟩,⟨Z3548,Z6506,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3808,Z6784,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z4668,Z7526,Z1093⟩,⟨(R Z2003 u47 47),(R (R Z5077 u86 86) u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2836 117),(R (R Z5743 u56 56) u103 103),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z289,(R Z4048 u78 78),(R Z6943 u47 47),Z289⟩,⟨Z1320,(R (R Z4769 u78 78) u91 91),(R Z7755 u46 46),Z1320⟩,⟨Z2220,Z5200,Z2220,Z2220⟩,⟨(R u57 Z3014 57),Z5990,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4238 u56 56),(R Z7142 u47 47),(R u4 Z548 4)⟩,⟨Z1566,(R Z4876 u78 78),Z1566,Z1566⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5359 u56 56),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3375,Z6322,Z3375,Z3375⟩⟩,⟨⟨Z864,Z4480,Z7401,Z864⟩,⟨(R Z1817 u103 103),(R (R Z4957 u79 79) u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2670,Z5523,Z2670,Z2670⟩,⟨Z3596,(R Z6553 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3877,Z6813,(R u4 Z145 4)⟩,⟨Z1161,(R Z4694 u56 56),(R Z7584 u46 46),Z1161⟩,⟨Z2076,(R (R Z5100 u86 86) u91 91),Z2076,Z2076⟩,⟨(R u128 Z2903 128),(R Z5819 u56 56),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4112 u79 79) u124 124),(R Z6997 u46 46),(R u4 Z347 4)⟩,⟨Z1363,(R (R Z4796 u78 78) u124 124),(R Z7792 u46 46),Z1363⟩,⟨Z2241,Z5226,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6062,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4286,Z7196,(R u68 Z587 68)⟩,⟨(R u96 Z1637 96),(R Z4893 u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2497 128),(R Z5408 u56 56),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3425,Z6382,Z3425,Z3425⟩⟩,⟨⟨Z935,(R Z4520 u103 103),Z7435,Z935⟩,⟨(R u68 Z1857 68),(R Z4995 u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2717 u124 124),Z5566,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3649,Z6610,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3729,Z6716,(R u1 Z10 1)⟩,⟨(R u4 Z989 4),Z4600,(R Z7471 u47 47),(R u4 Z989 4)⟩,⟨Z1937,(R Z5037 u79 79),Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z5673,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z3989 u78 78) u91 91),(R Z6852 u46 46),(R u68 Z171 68)⟩,⟨(R u96 Z1213 96),(R Z4727 u124 124),(R Z7656 u46 46),(R u96 Z1213 96)⟩,⟨(R u106 Z2164 106),(R (R Z5161 u56 56) u86 86),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2939 121),(R Z5851 u124 124),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4168 u86 86),(R Z7050 u47 47),(R u65 Z422 65)⟩,⟨(R Z1473 u13 13),(R Z4820 u78 78),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u77 Z2325 77),Z5290,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R u128 Z3245 128),Z6150,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z711,(R Z4346 u91 91),(R Z7235 u47 47),Z711⟩,⟨Z1706,(R (R Z4916 u79 79) u86 86),Z1706,Z1706⟩,⟨Z2602,(R (R Z5456 u91 91) u103 103),Z2602,Z2602⟩,⟨Z3498,Z6466,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3778,(R Z6745 u47 47),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),Z4642,Z7507,(R u53 Z1038 53)⟩,⟨Z1970,(R (R Z5055 u79 79) u124 124),Z1970,Z1970⟩,⟨(R u117 Z2785 117),(R Z5718 u103 103),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z238,(R (R Z4035 u56 56) u78 78),Z6907,Z238⟩,⟨(R u121 Z1280 121),(R (R Z4754 u78 78) u86 86),(R Z7720 u47 47),(R u121 Z1280 121)⟩,⟨(R u106 Z2185 106),(R Z5182 u86 86),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z5871 u56 56),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z493,(R Z4196 u91 91),Z7118,Z493⟩,⟨Z1518,(R (R Z4853 u78 78) u103 103),Z1518,Z1518⟩,⟨Z2430,(R Z5311 u124 124),Z2430,Z2430⟩,⟨Z3323,(R Z6220 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R Z783 u32 32),Z4398,(R Z7274 u46 46),(R Z783 u32 32)⟩,⟨Z1773,(R Z4935 u79 79),Z1773,Z1773⟩,⟨Z2648,(R Z5498 u91 91),Z2648,Z2648⟩,⟨Z3575,(R Z6522 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,Z6795,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,(R Z4678 u56 56),(R Z7536 u47 47),Z1102⟩,⟨Z2041,(R (R Z5084 u56 56) u86 86),Z2041,Z2041⟩,⟨(R Z2857 u103 103),(R (R Z5749 u56 56) u103 103),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z304,(R Z4060 u79 79),Z6961,Z304⟩,⟨Z1331,(R (R Z4781 u78 78) u124 124),(R (R Z7763 u46 46) u47 47),Z1331⟩,⟨Z2224,Z5207,Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z6010,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4248,(R Z7163 u46 46),(R u4 Z557 4)⟩,⟨Z1570,(R (R Z4880 u78 78) u124 124),Z1570,Z1570⟩,⟨Z2484,(R Z5371 u103 103),Z2484,Z2484⟩,⟨Z3384,(R Z6336 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z887,Z4490,Z7411,Z887⟩,⟨(R u4 Z1827 4),(R (R (R Z4963 u79 79) u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,(R Z5529 u124 124),Z2681,Z2681⟩,⟨Z3613,(R Z6558 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3881,Z6823,(R u4 Z153 4)⟩,⟨Z1165,Z4702,(R Z7594 u47 47),Z1165⟩,⟨(R Z2080 u103 103),(R Z5108 u86 86),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2914 57),(R Z5828 u56 56),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4122 u86 86),(R Z7006 u47 47),(R u68 Z361 68)⟩,⟨Z1394,(R (R Z4801 u78 78) u91 91),(R Z7819 u46 46),Z1394⟩,⟨Z2261,(R Z5231 u56 56),Z2261,Z2261⟩,⟨Z3158,Z6078,Z3158,Z3158⟩⟩,⟨⟨(R u77 Z644 77),(R Z4301 u124 124),Z7200,(R u77 Z644 77)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z4897 u78 78),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2502,(R Z5413 u56 56),Z2502,Z2502⟩,⟨Z3455,Z6402,Z3455,Z3455⟩⟩,⟨⟨Z942,(R Z4530 u103 103),Z7447,Z942⟩,⟨(R u68 Z1863 68),(R Z5001 u79 79),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),Z5570,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3675,Z6630,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,Z6721,(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R Z4610 u124 124),(R Z7476 u47 47),(R u68 Z1004 68)⟩,⟨Z1951,(R Z5041 u79 79),Z1951,Z1951⟩,⟨(R u117 Z2752 117),Z5679,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z175,(R (R Z4005 u78 78) u103 103),(R Z6870 u46 46),Z175⟩,⟨(R u96 Z1228 96),(R (R (R Z4733 u78 78) u79 79) u86 86),(R Z7678 u46 46),(R u96 Z1228 96)⟩,⟨(R u106 Z2173 106),(R (R Z5168 u56 56) u86 86),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2944 121),(R (R Z5857 u56 56) u124 124),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4174 u56 56) u86 86),Z7071,(R u77 (R u65 Z430 65) 77)⟩,⟨(R u77 Z1485 77),(R Z4824 u78 78),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u77 Z2336 77),(R Z5295 u124 124),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3263,Z6174,Z3263,Z3263⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z4361 u91 91),Z7243,(R (R Z728 u13 13) u47 47)⟩,⟨(R Z1734 u42 42),(R (R Z4920 u79 79) u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2609,(R (R Z5477 u56 56) u91 91),Z2609,Z2609⟩,⟨Z3505,Z6474,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,Z6754,(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z4652,Z7512,(R u117 Z1067 117)⟩,⟨Z1974,(R Z5059 u86 86),Z1974,Z1974⟩,⟨(R u53 Z2817 53),(R (R Z5722 u103 103) u124 124),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z250,(R (R Z4040 u78 78) u124 124),(R Z6913 u46 46),Z250⟩,⟨Z1302,(R (R Z4760 u78 78) u86 86),(R Z7728 u46 46),Z1302⟩,⟨Z2189,(R (R (R Z5187 u56 56) u86 86) u124 124),Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z5958,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z515,(R Z4210 u103 103),(R Z7125 u47 47),Z515⟩,⟨(R u96 Z1527 96),(R (R Z4857 u78 78) u103 103),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5325 u91 91),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3351,Z6294,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R Z4410 u124 124),(R Z7279 u46 46),(R u1 Z814 1)⟩,⟨Z1789,(R Z4945 u79 79),Z1789,Z1789⟩,⟨Z2660,(R Z5502 u91 91),Z2660,Z2660⟩,⟨Z3583,Z6537,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3860,Z6799,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R Z4683 u124 124),Z7567,Z1137⟩,⟨(R Z2055 u56 56),(R (R Z5088 u86 86) u91 91),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2895,(R Z5799 u124 124),Z2895,Z2895⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4088 u79 79),Z6972,(R (R Z333 u79 79) u103 103)⟩,⟨Z1338,(R Z4785 u78 78),(R Z7778 u46 46),Z1338⟩,⟨Z2232,(R Z5215 u91 91),Z2232,Z2232⟩,⟨(R Z3073 u64 64),Z6022,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4252,Z7188,(R u4 Z564 4)⟩,⟨(R Z1574 u32 32),(R Z4884 u78 78),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u128 Z2488 128),(R Z5393 u56 56),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3412,Z6350,Z3412,Z3412⟩⟩,⟨⟨Z899,(R Z4499 u56 56),(R Z7420 u47 47),Z899⟩,⟨(R u4 Z1834 4),(R Z4971 u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2695,(R Z5537 u103 103),Z2695,Z2695⟩,⟨Z3635,Z6574,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,Z6829,(R u4 Z158 4)⟩,⟨Z1176,Z4707,(R Z7602 u47 47),Z1176⟩,⟨(R u57 Z2095 57),(R (R Z5112 u86 86) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),(R Z5839 u56 56),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4129 u86 86) u91 91),Z7022,(R u68 Z371 68)⟩,⟨(R Z1417 u32 32),(R (R Z4806 u78 78) u91 91),(R Z7824 u47 47),(R Z1417 u32 32)⟩,⟨(R Z2268 u42 42),Z5249,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6094,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u77 Z648 77) u78 78) u79 79),Z4306,(R Z7212 u47 47),(R (R (R u77 Z648 77) u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z4901 u78 78) u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5417,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3462,Z6414,Z3462,Z3462⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4538 u56 56) u103 103),Z7453,(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R (R (R Z5008 u56 56) u79 79) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),(R Z5577 u56 56),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3686,Z6646,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z6728 u47 47),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),Z4622,Z7481,(R u68 Z1012 68)⟩,⟨Z1961,(R Z5046 u79 79),Z1961,Z1961⟩,⟨(R u53 Z2760 53),Z5692,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4021 u78 78),(R Z6879 u46 46),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R (R Z4744 u78 78) u79 79),(R Z7693 u46 46),(R u57 Z1242 57)⟩,⟨(R u106 Z2177 106),(R (R Z5174 u56 56) u86 86),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2948 57),Z5862,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z461,(R Z4182 u86 86),(R Z7079 u47 47),Z461⟩,⟨Z1500,(R Z4843 u78 78),Z1500,Z1500⟩,⟨(R u106 Z2379 106),Z5301,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u128 Z3304 128),Z6190,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z759,(R Z4366 u91 91),Z7248,Z759⟩,⟨(R u106 Z1743 106),(R Z4925 u79 79),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2623,(R (R Z5490 u56 56) u91 91),Z2623,Z2623⟩,⟨Z3540,Z6493,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z6762,Z35⟩,⟨Z1087,(R Z4660 u56 56),(R Z7518 u46 46),Z1087⟩,⟨Z1984,(R Z5071 u86 86),Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R (R Z5735 u103 103) u124 124),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4044 u78 78),Z6936,(R Z277 u86 86)⟩,⟨Z1311,(R (R (R Z4764 u56 56) u78 78) u86 86),(R Z7737 u46 46),Z1311⟩,⟨(R Z2214 u47 47),(R (R Z5191 u86 86) u124 124),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3010 57),Z5978,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4228,(R Z7133 u46 46),(R Z543 u91 91)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4871 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5337 u124 124),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3357,Z6309,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4418,(R (R Z7287 u46 46) u47 47),(R u65 Z849 65)⟩,⟨(R Z1813 u103 103),(R Z4951 u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2665,(R (R Z5506 u91 91) u124 124),Z2665,Z2665⟩,⟨Z3591,Z6545,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R Z6803 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1153,Z4690,Z7576,Z1153⟩,⟨Z2070,(R (R Z5095 u86 86) u91 91),Z2070,Z2070⟩,⟨(R u128 Z2899 128),(R (R Z5811 u56 56) u124 124),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4106 u56 56) u79 79),(R Z6979 u47 47),(R u4 Z340 4)⟩,⟨Z1347,(R Z4792 u78 78),Z7785,Z1347⟩,⟨Z2237,(R Z5220 u91 91),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6050,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4268,Z7192,(R u68 Z580 68)⟩,⟨Z1594,(R Z4888 u78 78),Z1594,Z1594⟩,⟨(R u128 Z2492 128),Z5401,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3418,Z6362,Z3418,Z3418⟩⟩,⟨⟨(R Z915 u86 86),Z4508,Z7428,(R Z915 u86 86)⟩,⟨(R u68 Z1848 68),(R (R Z4976 u79 79) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2713 u124 124),Z5558,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3642,(R Z6590 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3954,(R Z6835 u46 46),(R u68 Z163 68)⟩,⟨Z1180,(R Z4714 u56 56),(R Z7628 u46 46),Z1180⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5132 u86 86),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2929 57),(R Z5843 u56 56),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4143 u86 86),(R Z7028 u47 47),(R u68 Z378 68)⟩,⟨(R u96 Z1431 96),(R (R (R Z4810 u78 78) u91 91) u124 124),(R Z7833 u46 46),(R u96 Z1431 96)⟩,⟨(R u106 Z2279 106),(R Z5261 u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3209,Z6118,Z3209,Z3209⟩⟩,⟨⟨Z663,Z4311,Z7220,Z663⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z4905 u79 79) u86 86),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5428 u91 91) u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3470,Z6430,Z3470,Z3470⟩⟩,⟨⟨(R u4 Z973 4),(R Z4546 u103 103),(R Z7457 u46 46),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R (R Z5025 u56 56) u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),(R (R Z5581 u56 56) u124 124),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3696,Z6666,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R Z6694 u46 46),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),Z4594,(R Z7464 u46 46),(R u4 Z984 4)⟩,⟨(R Z1919 u103 103),(R Z5034 u79 79),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2744 117),Z5586,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z168 68),(R Z3986 u78 78),(R Z6844 u46 46),(R u68 Z168 68)⟩,⟨(R Z1205 u56 56),(R Z4724 u124 124),Z7647,(R Z1205 u56 56)⟩,⟨(R u121 Z2125 121),(R (R Z5146 u86 86) u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),(R Z5848 u56 56),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4164 u86 86),Z7042,(R u65 Z415 65)⟩,⟨(R Z1470 u13 13),(R Z4817 u78 78),(R (R Z7843 u46 46) u47 47),(R Z1470 u13 13)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z5278,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6138,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R Z4328 u91 91) u103 103),Z7225,(R (R Z676 u13 13) u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z4913 u79 79) u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R (R Z5450 u56 56) u91 91),Z2585,Z2585⟩,⟨Z3489,Z6454,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3763,Z6740,(R u65 Z24 65)⟩,⟨Z1023,(R Z4635 u56 56),Z7501,Z1023⟩,⟨Z1966,(R (R Z5052 u56 56) u79 79),Z1966,Z1966⟩,⟨(R u117 Z2781 117),(R Z5704 u56 56),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4028 u78 78),Z6902,(R u77 (R u65 Z218 65) 77)⟩,⟨(R u121 Z1270 121),(R (R Z4751 u78 78) u86 86),(R Z7714 u46 46),(R u121 Z1270 121)⟩,⟨(R u106 Z2182 106),(R (R Z5179 u56 56) u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2977 121),Z5868,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4188 u86 86),Z7112,(R u106 Z476 106)⟩,⟨Z1509,(R (R Z4850 u78 78) u103 103),Z1509,Z1509⟩,⟨(R u106 Z2391 106),(R Z5308 u56 56),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3317,Z6210,Z3317,Z3317⟩⟩,⟨⟨Z773,Z4386,(R Z7262 u47 47),Z773⟩,⟨(R u106 Z1755 106),(R Z4932 u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2644,(R (R Z5495 u56 56) u91 91),Z2644,Z2644⟩,⟨Z3550,Z6510,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,Z6787,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1097,Z4670,(R Z7527 u46 46),Z1097⟩,⟨Z2030,(R Z5079 u86 86),Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R (R Z5744 u103 103) u124 124),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z301,(R (R Z4052 u79 79) u86 86),Z6947,Z301⟩,⟨Z1322,(R (R Z4773 u78 78) u103 103),(R Z7756 u47 47),Z1322⟩,⟨Z2221,(R Z5204 u56 56),Z2221,Z2221⟩,⟨(R u57 Z3015 57),Z5998,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4242 u124 124),Z7143,(R u4 Z551 4)⟩,⟨Z1567,(R Z4877 u78 78),Z1567,Z1567⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5360 u124 124),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3376,Z6326,Z3376,Z3376⟩⟩,⟨⟨Z869,Z4482,Z7402,Z869⟩,⟨Z1818,(R (R Z4958 u79 79) u91 91),Z1818,Z1818⟩,⟨Z2674,Z5525,Z2674,Z2674⟩,⟨Z3603,(R Z6554 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3878,(R Z6814 u46 46),(R u4 Z146 4)⟩,⟨Z1162,(R Z4697 u124 124),Z7586,Z1162⟩,⟨(R Z2077 u103 103),(R (R Z5101 u86 86) u91 91),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2904,(R Z5820 u124 124),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z351 4),(R Z4116 u79 79),(R Z6998 u47 47),(R u4 Z351 4)⟩,⟨Z1364,(R Z4797 u78 78),(R Z7794 u47 47),Z1364⟩,⟨Z2242,Z5227,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6066,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4288,Z7197,(R u68 Z589 68)⟩,⟨(R u96 Z1638 96),(R (R Z4894 u56 56) u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,(R Z5409 u124 124),Z2498,Z2498⟩,⟨Z3427,(R Z6386 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z938,(R Z4522 u103 103),Z7439,Z938⟩,⟨(R u68 Z1859 68),(R (R Z4998 u56 56) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2718 u124 124),Z5567,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3651,(R Z6614 u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3730,Z6717,(R u1 Z11 1)⟩,⟨(R u4 Z990 4),Z4604,Z7472,(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),(R (R Z5038 u56 56) u79 79),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2749 117),(R Z5676 u56 56),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z3992 u78 78) u91 91),(R Z6853 u47 47),(R u68 Z172 68)⟩,⟨(R u96 Z1216 96),(R Z4728 u124 124),(R Z7657 u47 47),(R u96 Z1216 96)⟩,⟨(R u106 Z2166 106),(R Z5163 u86 86),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2940 121),Z5852,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4169 u86 86),Z7051,(R u77 (R u65 Z424 65) 77)⟩,⟨(R u77 Z1476 77),(R Z4821 u78 78),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u77 Z2328 77),Z5292,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u128 Z3246 128),(R Z6154 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z713,(R (R Z4354 u56 56) u91 91),Z7238,Z713⟩,⟨Z1712,(R (R (R Z4917 u56 56) u79 79) u86 86),Z1712,Z1712⟩,⟨Z2605,(R (R Z5458 u91 91) u103 103),Z2605,Z2605⟩,⟨Z3500,Z6469,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3780,Z6749,(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),Z4646,(R Z7508 u46 46),(R u117 Z1062 117)⟩,⟨Z1971,(R Z5056 u79 79),Z1971,Z1971⟩,⟨(R u117 Z2787 117),(R Z5719 u103 103),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z242,(R (R Z4036 u56 56) u78 78),Z6908,Z242⟩,⟨Z1288,(R (R Z4756 u78 78) u86 86),(R Z7723 u46 46),Z1288⟩,⟨(R u106 Z2186 106),(R (R Z5183 u56 56) u86 86),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2981 121),(R Z5872 u124 124),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z509,Z4198,Z7119,Z509⟩,⟨Z1519,(R (R Z4854 u78 78) u103 103),Z1519,Z1519⟩,⟨Z2433,Z5312,Z2433,Z2433⟩,⟨Z3331,(R Z6222 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R Z784 u32 32),Z4402,(R Z7275 u47 47),(R Z784 u32 32)⟩,⟨Z1782,(R Z4936 u79 79),Z1782,Z1782⟩,⟨Z2649,(R (R Z5499 u56 56) u91 91),Z2649,Z2649⟩,⟨Z3577,Z6526,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z6796,Z88⟩,⟨Z1129,(R Z4680 u56 56),Z7537,Z1129⟩,⟨Z2045,(R (R Z5085 u86 86) u124 124),Z2045,Z2045⟩,⟨(R u128 Z2890 128),(R Z5752 u103 103),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4064 u79 79) u91 91),Z6964,(R Z328 u79 79)⟩,⟨Z1335,(R Z4782 u78 78),(R Z7764 u46 46),Z1335⟩,⟨Z2225,(R Z5208 u91 91),Z2225,Z2225⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6014 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4249,(R Z7164 u47 47),(R u4 Z560 4)⟩,⟨Z1571,(R Z4881 u78 78),Z1571,Z1571⟩,⟨Z2485,(R Z5386 u56 56),Z2485,Z2485⟩,⟨Z3385,(R Z6338 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z888,Z4491,Z7412,Z888⟩,⟨(R u4 Z1828 4),(R (R Z4964 u79 79) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,Z5530,Z2690,Z2690⟩,⟨Z3620,Z6561,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3882,Z6824,(R u4 Z154 4)⟩,⟨Z1167,Z4704,Z7595,Z1167⟩,⟨(R Z2081 u103 103),(R Z5109 u86 86),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2916 57),(R (R Z5832 u56 56) u124 124),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4124 u86 86),Z7007,(R u68 Z365 68)⟩,⟨Z1398,(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z7820 u47 47),Z1398⟩,⟨(R Z2264 u42 42),(R Z5232 u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6082,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u77 Z645 77),(R Z4302 u124 124),Z7204,(R u77 Z645 77)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R Z4898 u56 56) u78 78) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5414 u56 56),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3456,Z6406,Z3456,Z3456⟩⟩,⟨⟨Z950,(R Z4532 u103 103),Z7448,Z950⟩,⟨(R u68 Z1864 68),(R (R Z5003 u79 79) u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),Z5571,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3677,Z6634,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,Z6722,(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z4612 u124 124),Z7477,(R u68 Z1006 68)⟩,⟨Z1952,(R (R Z5043 u56 56) u79 79),Z1952,Z1952⟩,⟨Z2753,(R Z5683 u56 56),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4008 u78 78) u103 103),(R Z6871 u47 47),(R u1 Z176 1)⟩,⟨(R Z1231 u86 86),(R (R (R Z4736 u78 78) u79 79) u91 91),(R (R Z7682 u46 46) u47 47),(R Z1231 u86 86)⟩,⟨(R u106 Z2174 106),(R Z5170 u86 86),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2945 121),(R Z5858 u56 56),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4175 u56 56) u86 86),Z7072,(R u77 (R u65 Z431 65) 77)⟩,⟨(R u77 Z1487 77),(R Z4825 u78 78),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2342,Z5296,Z2342,Z2342⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6178,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R Z4362 u91 91),(R Z7244 u46 46),(R (R Z729 u13 13) u47 47)⟩,⟨(R Z1736 u42 42),(R Z4921 u79 79),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2610,(R (R Z5478 u91 91) u124 124),Z2610,Z2610⟩,⟨Z3506,(R Z6478 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z6759,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z4654,Z7513,(R u117 Z1069 117)⟩,⟨Z1975,(R Z5066 u86 86),Z1975,Z1975⟩,⟨(R u53 Z2818 53),(R Z5723 u103 103),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z251,(R Z4041 u78 78),(R Z6914 u47 47),Z251⟩,⟨Z1305,(R (R Z4761 u78 78) u86 86),Z7733,Z1305⟩,⟨Z2198,(R (R Z5188 u56 56) u86 86),Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z5962,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z517,Z4222,Z7128,Z517⟩,⟨(R u96 Z1530 96),(R (R Z4858 u78 78) u103 103),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2450 u79 79),(R Z5326 u91 91),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3352,Z6298,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R Z4412 u124 124),(R Z7280 u47 47),(R u65 Z840 65)⟩,⟨Z1790,(R (R Z4948 u56 56) u79 79),Z1790,Z1790⟩,⟨Z2661,(R (R (R Z5503 u56 56) u91 91) u124 124),Z2661,Z2661⟩,⟨Z3585,Z6538,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,Z6800,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1139,Z4686,Z7568,Z1139⟩,⟨(R Z2056 u56 56),(R (R Z5090 u86 86) u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u128 Z2896 128),Z5800,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z334,(R Z4096 u79 79),Z6973,Z334⟩,⟨Z1339,(R Z4787 u78 78),(R Z7779 u47 47),Z1339⟩,⟨Z2233,(R Z5216 u91 91),Z2233,Z2233⟩,⟨(R Z3074 u64 64),Z6030,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4254 u91 91),Z7189,(R u4 Z566 4)⟩,⟨(R u96 Z1581 96),(R (R Z4885 u56 56) u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2489,(R Z5394 u124 124),Z2489,Z2489⟩,⟨Z3413,Z6354,Z3413,Z3413⟩⟩,⟨⟨(R Z911 u86 86),(R Z4500 u56 56),Z7423,(R Z911 u86 86)⟩,⟨(R u4 Z1836 4),(R Z4972 u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2698,(R (R Z5538 u56 56) u103 103),Z2698,Z2698⟩,⟨Z3637,Z6578,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,Z6831,(R u68 Z160 68)⟩,⟨Z1177,Z4708,(R Z7619 u46 46),Z1177⟩,⟨(R u57 Z2100 57),(R Z5113 u86 86),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),(R Z5840 u124 124),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4130 u86 86) u91 91),(R Z7023 u46 46),(R u68 Z372 68)⟩,⟨Z1418,(R (R Z4807 u78 78) u91 91),Z7825,Z1418⟩,⟨(R u106 Z2269 106),(R Z5254 u56 56),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3183 u46 46),Z6102,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R (R u77 Z649 77) u78 78) u79 79),Z4308,Z7216,(R (R (R u77 Z649 77) u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z4902 u78 78) u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5419 u91 91),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3465,Z6418,Z3465,Z3465⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4539 u56 56) u103 103),Z7454,(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),(R (R (R Z5009 u79 79) u103 103) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),(R Z5578 u124 124),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3689,Z6654,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z6733,(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z4626,(R (R Z7483 u46 46) u47 47),(R u68 Z1013 68)⟩,⟨Z1962,(R (R Z5047 u56 56) u79 79),Z1962,Z1962⟩,⟨(R u53 Z2761 53),(R Z5694 u56 56),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4023 u78 78),Z6888,(R u65 Z208 65)⟩,⟨(R u57 Z1244 57),(R (R (R Z4747 u56 56) u78 78) u79 79),(R Z7694 u47 47),(R u57 Z1244 57)⟩,⟨(R u106 Z2178 106),(R (R Z5175 u86 86) u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2950 57),(R (R Z5863 u56 56) u124 124),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4183 u86 86),Z7086,(R Z462 u42 42)⟩,⟨Z1505,(R (R Z4845 u56 56) u78 78),Z1505,Z1505⟩,⟨(R u106 Z2380 106),Z5302,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6193,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z762,(R Z4367 u91 91),(R Z7253 u46 46),Z762⟩,⟨Z1744,(R (R Z4926 u79 79) u103 103),Z1744,Z1744⟩,⟨Z2634,(R (R Z5491 u91 91) u124 124),Z2634,Z2634⟩,⟨Z3545,Z6494,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,Z6779,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R Z4662 u124 124),Z7520,Z1088⟩,⟨(R Z1998 u47 47),(R Z5072 u86 86),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2822 53),(R Z5736 u103 103),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4045 u78 78),Z6937,(R (R Z279 u78 78) u86 86)⟩,⟨Z1314,(R (R (R Z4765 u78 78) u86 86) u124 124),(R Z7738 u47 47),Z1314⟩,⟨(R Z2215 u47 47),(R Z5192 u86 86),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),Z5982,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4230,(R Z7134 u47 47),(R (R Z544 u79 79) u91 91)⟩,⟨Z1553,(R (R Z4872 u56 56) u78 78),Z1553,Z1553⟩,⟨Z2454,Z5338,Z2454,Z2454⟩,⟨Z3359,Z6310,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R Z4470 u103 103),(R Z7288 u46 46),(R u65 Z851 65)⟩,⟨(R Z1814 u103 103),(R (R Z4952 u79 79) u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2666,(R (R Z5507 u91 91) u124 124),Z2666,Z2666⟩,⟨Z3593,Z6546,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,Z6808,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,Z4691,Z7578,Z1155⟩,⟨Z2071,(R (R Z5096 u86 86) u91 91),Z2071,Z2071⟩,⟨(R u128 Z2900 128),(R Z5812 u56 56),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4107 u56 56) u79 79),(R Z6989 u47 47),(R u4 Z341 4)⟩,⟨Z1349,(R Z4793 u78 78),(R Z7787 u46 46),Z1349⟩,⟨Z2238,(R Z5221 u91 91),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6054,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4270 u103 103),Z7193,(R u68 Z581 68)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z4890 u56 56) u78 78),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u128 Z2494 128),(R Z5404 u56 56),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3420,Z6366,Z3420,Z3420⟩⟩,⟨⟨(R Z916 u86 86),Z4510,(R Z7430 u46 46),(R Z916 u86 86)⟩,⟨(R u68 Z1851 68),(R Z4977 u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2714 u124 124),Z5559,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3644,Z6594,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3958 u56 56),(R Z6836 u47 47),(R u68 Z164 68)⟩,⟨Z1181,(R Z4716 u56 56),Z7635,Z1181⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5134 u56 56) u86 86),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2930 121),(R Z5844 u124 124),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4146 u86 86) u103 103),(R (R Z7031 u46 46) u47 47),(R u68 Z379 68)⟩,⟨(R u96 Z1432 96),(R (R Z4811 u78 78) u91 91),(R Z7834 u47 47),(R u96 Z1432 96)⟩,⟨(R u106 Z2281 106),(R Z5263 u103 103),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3211,Z6126,Z3211,Z3211⟩⟩,⟨⟨Z664,Z4312,Z7221,Z664⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z4906 u79 79) u86 86) u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2560,(R Z5429 u91 91),Z2560,Z2560⟩,⟨Z3471,(R Z6434 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z976 4),(R Z4548 u103 103),(R Z7458 u47 47),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),(R Z5027 u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),(R Z5582 u56 56),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3718,(R Z6674 u46 46),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R Z6702 u47 47),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),Z4596,(R Z7465 u47 47),(R u4 Z986 4)⟩,⟨Z1924,(R Z5035 u79 79),Z1924,Z1924⟩,⟨(R u117 Z2745 117),(R (R Z5659 u56 56) u103 103),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3987 u78 78),(R Z6845 u47 47),(R u68 Z169 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4725 u124 124),(R Z7648 u46 46),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2126 121),(R Z5158 u86 86),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),(R Z5849 u56 56),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4166 u86 86),Z7048,(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1471 u13 13),(R Z4818 u78 78),(R Z7844 u46 46),(R Z1471 u13 13)⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R Z5281 u56 56),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨(R Z3237 u47 47),Z6142,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z4338 u91 91),Z7229,(R (R Z677 u13 13) u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z4914 u79 79) u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,(R Z5452 u91 91),Z2598,Z2598⟩,⟨Z3491,Z6458,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,Z6742,(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R Z4636 u56 56),Z7503,(R u53 Z1027 53)⟩,⟨Z1967,(R (R Z5053 u56 56) u79 79),Z1967,Z1967⟩,⟨(R u117 Z2782 117),(R Z5705 u124 124),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R Z4029 u78 78),Z6904,(R u77 (R u65 Z219 65) 77)⟩,⟨(R u121 Z1271 121),(R (R Z4752 u78 78) u86 86),(R Z7715 u47 47),(R u121 Z1271 121)⟩,⟨(R u106 Z2183 106),(R (R Z5180 u86 86) u124 124),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z5869 u56 56) u124 124),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4190,(R Z7114 u46 46),(R u106 Z482 106)⟩,⟨Z1510,(R (R Z4851 u78 78) u103 103),Z1510,Z1510⟩,⟨(R Z2398 u78 78),(R Z5309 u56 56),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3319,Z6214,Z3319,Z3319⟩⟩,⟨⟨(R Z779 u32 32),Z4390,(R Z7268 u46 46),(R Z779 u32 32)⟩,⟨Z1761,(R (R Z4933 u56 56) u79 79),Z1761,Z1761⟩,⟨Z2645,(R (R Z5496 u91 91) u124 124),Z2645,Z2645⟩,⟨Z3566,Z6514,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R Z6789 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,Z4672,(R Z7528 u47 47),Z1098⟩,⟨Z2032,(R Z5081 u86 86),Z2032,Z2032⟩,⟨(R u117 Z2845 117),(R (R (R Z5747 u56 56) u103 103) u124 124),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z302,(R Z4053 u79 79),Z6949,Z302⟩,⟨Z1326,(R Z4777 u78 78),(R Z7759 u46 46),Z1326⟩,⟨Z2222,(R Z5205 u124 124),Z2222,Z2222⟩,⟨(R u121 Z3036 121),Z6002,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4245,(R Z7154 u46 46),(R u4 Z554 4)⟩,⟨Z1568,(R Z4878 u78 78),Z1568,Z1568⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5369 u56 56) u103 103),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3378,Z6330,Z3378,Z3378⟩⟩,⟨⟨Z882,Z4488,(R Z7407 u46 46),Z882⟩,⟨(R u4 Z1822 4),(R (R Z4959 u79 79) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,Z5527,Z2675,Z2675⟩,⟨Z3606,(R Z6556 u46 46),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3879,Z6819,(R u4 Z147 4)⟩,⟨Z1163,(R Z4699 u124 124),Z7588,Z1163⟩,⟨(R Z2078 u103 103),(R Z5103 u86 86),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u128 Z2905 128),Z5821,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4118 u79 79),Z7003,(R u4 Z352 4)⟩,⟨Z1366,(R Z4798 u78 78),Z7798,Z1366⟩,⟨Z2248,Z5228,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6070,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4290,(R Z7198 u46 46),(R u68 Z590 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z4895 u78 78) u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2499 128),Z5411,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3428,(R Z6390 u47 47),Z3428,Z3428⟩⟩,⟨⟨Z940,(R Z4526 u103 103),(R Z7440 u46 46),Z940⟩,⟨(R u68 Z1860 68),(R (R Z4999 u79 79) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),(R Z5568 u56 56),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3672,(R Z6618 u47 47),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,Z6718,(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z4606 u56 56),Z7474,(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),(R (R Z5039 u79 79) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2750 117),(R Z5677 u124 124),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3994 u78 78),Z6854,(R u68 Z173 68)⟩,⟨(R u96 Z1217 96),Z4730,(R Z7674 u46 46),(R u96 Z1217 96)⟩,⟨(R u106 Z2169 106),(R Z5165 u86 86),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2942 121),(R Z5853 u56 56),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4170 u86 86),Z7068,(R u65 Z427 65)⟩,⟨(R u77 Z1479 77),(R (R Z4822 u56 56) u78 78),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u77 Z2330 77),Z5293,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u128 Z3247 128),(R Z6158 u47 47),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z722,(R (R Z4356 u56 56) u91 91),Z7240,Z722⟩,⟨Z1718,(R (R (R Z4918 u79 79) u86 86) u124 124),Z1718,Z1718⟩,⟨Z2607,(R (R (R Z5460 u56 56) u91 91) u103 103),Z2607,Z2607⟩,⟨Z3501,Z6470,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,Z6750,(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),Z4649,(R Z7509 u47 47),(R u117 Z1064 117)⟩,⟨Z1972,(R Z5057 u86 86),Z1972,Z1972⟩,⟨(R Z2805 u86 86),(R Z5720 u103 103),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z248,(R (R Z4038 u78 78) u124 124),Z6910,Z248⟩,⟨Z1299,(R (R (R Z4757 u78 78) u86 86) u103 103),(R Z7724 u47 47),Z1299⟩,⟨(R u106 Z2187 106),(R Z5185 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z5914,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z512,Z4206,Z7123,Z512⟩,⟨Z1520,(R (R (R Z4855 u56 56) u78 78) u103 103),Z1520,Z1520⟩,⟨Z2439,(R (R Z5323 u56 56) u91 91),Z2439,Z2439⟩,⟨Z3337,(R Z6224 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4404,Z7276,(R (R Z806 u78 78) u79 79)⟩,⟨Z1787,(R (R Z4937 u79 79) u91 91),Z1787,Z1787⟩,⟨Z2658,(R (R Z5500 u91 91) u124 124),Z2658,Z2658⟩,⟨Z3581,Z6533,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,Z6797,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R Z4681 u124 124),(R (R Z7561 u46 46) u47 47),Z1134⟩,⟨Z2052,(R Z5086 u86 86),Z2052,Z2052⟩,⟨(R u128 Z2893 128),(R Z5792 u56 56),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4076 u79 79),(R Z6967 u46 46),(R (R Z329 u79 79) u103 103)⟩,⟨Z1336,(R Z4783 u78 78),Z7770,Z1336⟩,⟨Z2226,(R Z5210 u91 91),Z2226,Z2226⟩,⟨Z3068,(R Z6016 u46 46),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z561 4),Z4250,(R (R Z7167 u46 46) u47 47),(R u4 Z561 4)⟩,⟨Z1572,(R Z4882 u78 78),Z1572,Z1572⟩,⟨(R u128 Z2486 128),(R Z5387 u124 124),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3388,(R Z6340 u47 47),Z3388,Z3388⟩⟩,⟨⟨Z890,Z4496,Z7414,Z890⟩,⟨(R u4 Z1831 4),(R (R Z4965 u79 79) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2692 u56 56),Z5531,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3632,Z6562,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3883,(R Z6825 u46 46),(R u4 Z156 4)⟩,⟨Z1172,Z4705,Z7599,Z1172⟩,⟨Z2082,(R Z5110 u86 86),Z2082,Z2082⟩,⟨(R u57 Z2917 57),(R Z5833 u56 56),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4126 u86 86),(R Z7018 u46 46),(R u68 Z366 68)⟩,⟨Z1403,(R (R Z4804 u78 78) u91 91),Z7821,Z1403⟩,⟨(R Z2266 u42 42),Z5233,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3180 u64 64),(R Z6086 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u79 79),(R Z4303 u124 124),Z7205,(R (R (R u77 Z646 77) u78 78) u79 79)⟩,⟨(R u96 Z1643 96),(R (R Z4899 u56 56) u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5415 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3458,Z6409,Z3458,Z3458⟩⟩,⟨⟨(R Z964 u91 91),(R Z4534 u103 103),(R Z7449 u46 46),(R Z964 u91 91)⟩,⟨Z1865,(R (R Z5004 u79 79) u103 103),Z1865,Z1865⟩,⟨(R u53 Z2727 53),(R Z5573 u56 56),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3680,(R Z6638 u46 46),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,Z6725,(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z4614,(R Z7479 u46 46),(R u68 Z1008 68)⟩,⟨Z1954,(R (R Z5044 u79 79) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2758 53),(R Z5689 u56 56),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4016 u78 78),(R Z6874 u46 46),(R u65 Z202 65)⟩,⟨Z1235,(R (R Z4737 u78 78) u79 79),(R Z7683 u46 46),Z1235⟩,⟨(R u106 Z2175 106),(R Z5172 u86 86),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2946,(R Z5859 u56 56),Z2946,Z2946⟩⟩,⟨⟨Z440,(R (R Z4176 u56 56) u86 86),Z7077,Z440⟩,⟨(R u77 Z1490 77),(R Z4840 u78 78),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u106 Z2375 106),Z5297,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6182,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R Z4364 u91 91),(R Z7245 u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨(R Z1738 u42 42),(R (R Z4922 u79 79) u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2611,(R (R Z5484 u56 56) u91 91),Z2611,Z2611⟩,⟨Z3531,(R Z6480 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3793,(R Z6760 u46 46),(R u65 Z33 65)⟩,⟨(R Z1070 u86 86),Z4656,Z7514,(R Z1070 u86 86)⟩,⟨Z1976,(R Z5067 u86 86),Z1976,Z1976⟩,⟨(R u53 Z2819 53),(R (R Z5728 u56 56) u103 103),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z254,(R Z4042 u78 78),Z6933,Z254⟩,⟨Z1308,(R (R Z4762 u78 78) u86 86),Z7735,Z1308⟩,⟨(R Z2210 u47 47),(R (R Z5189 u56 56) u86 86),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3002 57),Z5970,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z518,Z4225,Z7131,Z518⟩,⟨Z1533,(R Z4868 u78 78),Z1533,Z1533⟩,⟨(R (R Z2451 u79 79) u103 103),Z5333,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3353,Z6302,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z4414,(R Z7283 u46 46),(R u65 Z843 65)⟩,⟨Z1799,(R (R Z4949 u79 79) u124 124),Z1799,Z1799⟩,⟨Z2662,(R (R Z5504 u56 56) u91 91),Z2662,Z2662⟩,⟨Z3586,Z6541,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,Z6801,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,Z4688,(R Z7574 u46 46),Z1146⟩,⟨Z2067,(R (R (R Z5091 u86 86) u91 91) u103 103),Z2067,Z2067⟩,⟨Z2897,(R Z5803 u56 56),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z335 4),(R Z4100 u79 79),Z6976,(R u4 Z335 4)⟩,⟨Z1340,(R (R Z4788 u78 78) u103 103),(R Z7783 u46 46),Z1340⟩,⟨Z2234,(R (R Z5218 u56 56) u91 91),Z2234,Z2234⟩,⟨(R Z3075 u64 64),Z6042,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4258,Z7190,(R u68 Z574 68)⟩,⟨(R u96 Z1583 96),(R (R Z4886 u78 78) u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2490 128),(R Z5399 u56 56),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3415,Z6358,Z3415,Z3415⟩⟩,⟨⟨(R Z913 u86 86),(R Z4502 u124 124),Z7424,(R Z913 u86 86)⟩,⟨(R u4 Z1837 4),(R Z4974 u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2704,(R Z5540 u103 103),Z2704,Z2704⟩,⟨Z3639,Z6582,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3907,Z6833,(R u68 Z161 68)⟩,⟨Z1178,(R (R Z4710 u56 56) u124 124),(R Z7623 u46 46),Z1178⟩,⟨(R u57 Z2102 57),(R Z5114 u86 86),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),Z5841,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4134 u86 86),(R Z7024 u47 47),(R u68 Z373 68)⟩,⟨(R Z1419 u32 32),(R (R Z4808 u78 78) u91 91),(R (R Z7827 u46 46) u47 47),(R Z1419 u32 32)⟩,⟨(R u106 Z2270 106),Z5257,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3198 128),Z6110,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z4309,Z7217,(R (R u77 Z650 77) u78 78)⟩,⟨(R u96 Z1649 96),(R Z4903 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5424 u91 91),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3467,Z6422,Z3467,Z3467⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4542 u103 103) u124 124),Z7455,(R Z969 u91 91)⟩,⟨(R u53 Z1885 53),(R (R Z5010 u79 79) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z5579,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3690,(R Z6658 u46 46),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z6734,(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),Z4630,(R Z7484 u46 46),(R u68 Z1015 68)⟩,⟨Z1963,(R Z5049 u79 79),Z1963,Z1963⟩,⟨(R u53 Z2762 53),(R Z5698 u56 56),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4024 u78 78),Z6892,(R u77 (R u65 Z212 65) 77)⟩,⟨(R u57 Z1245 57),(R (R (R Z4748 u78 78) u79 79) u124 124),Z7699,(R u57 Z1245 57)⟩,⟨(R u106 Z2179 106),(R Z5176 u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2951 57),(R Z5864 u56 56),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4184 u86 86),Z7098,(R Z464 u42 42)⟩,⟨Z1506,(R (R Z4846 u78 78) u124 124),Z1506,Z1506⟩,⟨Z2382,(R Z5303 u56 56),Z2382,Z2382⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6194,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z765,(R Z4368 u91 91),(R Z7254 u47 47),Z765⟩,⟨(R u106 Z1746 106),(R Z4929 u79 79),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,(R Z5492 u91 91),Z2635,Z2635⟩,⟨Z3546,Z6498,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,Z6781,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,(R Z4664 u124 124),Z7522,Z1090⟩,⟨(R Z2001 u47 47),(R Z5074 u86 86),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2833 117),(R (R Z5739 u56 56) u103 103),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4046 u78 78),Z6940,(R (R Z280 u78 78) u86 86)⟩,⟨Z1316,(R (R Z4766 u78 78) u86 86),Z7739,Z1316⟩,⟨Z2216,(R Z5193 u91 91),Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z5986,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4234,Z7139,(R (R Z545 u79 79) u91 91)⟩,⟨Z1564,(R (R Z4873 u78 78) u124 124),Z1564,Z1564⟩,⟨Z2472,Z5339,Z2472,Z2472⟩,⟨Z3372,Z6314,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),(R Z4472 u103 103),(R Z7290 u47 47),(R u65 Z854 65)⟩,⟨Z1815,(R (R Z4954 u79 79) u91 91),Z1815,Z1815⟩,⟨Z2668,(R Z5508 u91 91),Z2668,Z2668⟩,⟨Z3594,Z6549,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3875,Z6809,(R u4 Z143 4)⟩,⟨Z1158,Z4692,Z7579,Z1158⟩,⟨Z2072,(R (R (R Z5098 u56 56) u86 86) u91 91),Z2072,Z2072⟩,⟨Z2901,(R Z5813 u56 56),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4108 u56 56) u79 79),Z6992,(R u4 Z345 4)⟩,⟨Z1353,(R Z4794 u78 78),(R Z7788 u47 47),Z1353⟩,⟨Z2239,Z5223,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6058,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4272 u103 103),Z7194,(R u68 Z583 68)⟩,⟨(R u96 Z1635 96),(R (R Z4891 u78 78) u124 124),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2495,(R Z5405 u124 124),Z2495,Z2495⟩,⟨Z3422,Z6370,Z3422,Z3422⟩⟩,⟨⟨Z917,Z4512,(R Z7431 u47 47),Z917⟩,⟨(R u68 Z1853 68),(R Z4978 u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,Z5561,Z2715,Z2715⟩,⟨Z3645,Z6602,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3976 u78 78) u79 79),Z6839,(R u68 Z165 68)⟩,⟨Z1182,(R Z4718 u56 56),(R Z7639 u46 46),Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5136 u86 86),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2932 121),Z5845,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,(R (R Z4148 u86 86) u103 103),(R Z7032 u46 46),Z384⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z4812 u78 78) u91 91),(R (R Z7837 u46 46) u47 47),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2293 u124 124),(R (R Z5264 u56 56) u103 103),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6129,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z666,(R Z4314 u91 91),Z7222,Z666⟩,⟨(R u96 Z1653 96),(R (R Z4907 u79 79) u86 86),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2576,(R Z5430 u91 91),Z2576,Z2576⟩,⟨Z3472,Z6442,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z978 4),(R Z4550 u103 103),Z7459,(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R Z5029 u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R Z5583 u56 56),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,(R Z6678 u47 47),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3727,Z6713,(R u1 Z9 1)⟩,⟨(R u4 Z987 4),Z4598,(R Z7470 u46 46),(R u4 Z987 4)⟩,⟨Z1931,(R Z5036 u79 79),Z1931,Z1931⟩,⟨(R u117 Z2747 117),Z5672,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3988 u78 78),Z6850,(R u68 Z170 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4726 u124 124),(R Z7649 u47 47),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u106 Z2163 106),(R Z5159 u86 86),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2938 121),(R Z5850 u124 124),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4167 u86 86),(R Z7049 u46 46),(R u65 Z421 65)⟩,⟨(R Z1472 u13 13),(R Z4819 u78 78),(R (R Z7849 u46 46) u47 47),(R Z1472 u13 13)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z5288 u56 56),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R u128 Z3243 128),Z6146,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z710,(R Z4344 u91 91),(R Z7234 u46 46),Z710⟩,⟨(R u65 Z1700 65),(R (R Z4915 u79 79) u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,(R Z5453 u91 91),Z2601,Z2601⟩,⟨Z3495,Z6462,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,(R Z6744 u46 46),(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),(R Z4638 u124 124),Z7506,(R u53 Z1032 53)⟩,⟨Z1968,(R (R Z5054 u79 79) u124 124),Z1968,Z1968⟩,⟨(R u117 Z2784 117),Z5707,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z228,(R Z4032 u78 78),Z6905,Z228⟩,⟨(R u121 Z1279 121),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z7719 u46 46),(R u121 Z1279 121)⟩,⟨(R u106 Z2184 106),(R Z5181 u86 86),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2979 121),(R (R Z5870 u56 56) u124 124),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4194 u91 91),(R Z7115 u47 47),(R Z487 u78 78)⟩,⟨Z1517,(R (R Z4852 u78 78) u103 103),Z1517,Z1517⟩,⟨Z2428,(R Z5310 u124 124),Z2428,Z2428⟩,⟨Z3321,(R Z6218 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z780,Z4396,(R Z7269 u47 47),Z780⟩,⟨Z1765,(R (R Z4934 u79 79) u124 124),Z1765,Z1765⟩,⟨Z2647,(R Z5497 u91 91),Z2647,Z2647⟩,⟨Z3568,(R Z6518 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R Z6790 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,Z4676,Z7533,Z1101⟩,⟨Z2039,(R Z5082 u86 86),Z2039,Z2039⟩,⟨(R u117 Z2847 117),(R (R Z5748 u56 56) u103 103),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z303,(R Z4059 u79 79),Z6953,Z303⟩,⟨Z1328,(R (R Z4780 u56 56) u78 78),(R Z7760 u47 47),Z1328⟩,⟨Z2223,Z5206,Z2223,Z2223⟩,⟨(R u121 Z3037 121),Z6006,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4246,(R Z7159 u46 46),(R u4 Z555 4)⟩,⟨Z1569,(R (R Z4879 u56 56) u78 78),Z1569,Z1569⟩,⟨(R u128 Z2483 128),(R (R Z5370 u103 103) u124 124),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3382,(R Z6334 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z885,Z4489,(R Z7408 u47 47),Z885⟩,⟨(R u4 Z1825 4),(R (R (R Z4962 u56 56) u79 79) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2680,(R Z5528 u56 56),Z2680,Z2680⟩,⟨Z3611,(R Z6557 u47 47),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3880,Z6820,(R u4 Z152 4)⟩,⟨Z1164,Z4701,(R Z7593 u46 46),Z1164⟩,⟨(R Z2079 u103 103),(R (R Z5104 u86 86) u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2908,(R Z5824 u56 56),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z353 4),(R Z4120 u79 79),(R Z7005 u46 46),(R u4 Z353 4)⟩,⟨Z1367,(R (R Z4799 u78 78) u91 91),(R (R Z7812 u46 46) u47 47),Z1367⟩,⟨Z2259,Z5229,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6074,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4298 u56 56),(R Z7199 u47 47),(R u68 Z592 68)⟩,⟨(R u96 Z1640 96),(R Z4896 u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u128 Z2500 128),(R (R Z5412 u56 56) u124 124),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3430,Z6394,Z3430,Z3430⟩⟩,⟨⟨Z941,(R Z4528 u103 103),(R Z7441 u47 47),Z941⟩,⟨(R u68 Z1862 68),(R Z5000 u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),(R Z5569 u124 124),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3674,Z6622,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,Z6719,(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R Z4608 u56 56),(R Z7475 u46 46),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R Z5040 u79 79),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2751 117),Z5678,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4004 u78 78),(R Z6865 u46 46),(R u68 Z174 68)⟩,⟨(R u96 Z1226 96),Z4732,(R Z7675 u47 47),(R u96 Z1226 96)⟩,⟨(R u106 Z2171 106),(R Z5166 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2943 121),Z5856,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4171 u86 86),Z7070,(R u65 Z428 65)⟩,⟨(R u77 Z1481 77),(R (R Z4823 u78 78) u124 124),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u77 Z2334 77),(R Z5294 u56 56),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3256,Z6162,Z3256,Z3256⟩⟩,⟨⟨(R (R Z727 u13 13) u47 47),(R (R Z4358 u91 91) u124 124),Z7242,(R (R Z727 u13 13) u47 47)⟩,⟨Z1724,(R (R Z4919 u79 79) u86 86),Z1724,Z1724⟩,⟨Z2608,(R (R Z5462 u91 91) u103 103),Z2608,Z2608⟩,⟨Z3503,Z6471,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z6753,(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),Z4651,Z7510,(R u117 Z1065 117)⟩,⟨Z1973,(R (R Z5058 u86 86) u91 91),Z1973,Z1973⟩,⟨Z2806,(R (R Z5721 u56 56) u103 103),Z2806,Z2806⟩⟩,⟨⟨Z249,(R (R Z4039 u78 78) u124 124),Z6911,Z249⟩,⟨Z1300,(R (R Z4759 u78 78) u86 86),(R (R Z7727 u46 46) u47 47),Z1300⟩,⟨(R u106 Z2188 106),(R Z5186 u86 86),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,Z5954,Z2999,Z2999⟩⟩,⟨⟨Z514,(R Z4209 u103 103),(R Z7124 u46 46),Z514⟩,⟨(R Z1521 u32 32),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2448 u103 103),(R (R Z5324 u91 91) u124 124),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3341,Z6226,Z3341,Z3341⟩⟩,⟨⟨Z811,(R Z4406 u56 56),Z7278,Z811⟩,⟨Z1788,(R (R Z4941 u79 79) u103 103),Z1788,Z1788⟩,⟨Z2659,(R Z5501 u91 91),Z2659,Z2659⟩,⟨Z3582,Z6534,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3859,Z6798,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R Z4682 u124 124),(R Z7562 u46 46),Z1135⟩,⟨(R Z2053 u56 56),(R Z5087 u86 86),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u128 Z2894 128),(R Z5798 u56 56),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4080 u79 79) u103 103),(R Z6968 u47 47),(R (R Z332 u79 79) u103 103)⟩,⟨Z1337,(R (R Z4784 u78 78) u91 91),(R Z7773 u47 47),Z1337⟩,⟨Z2228,(R Z5214 u91 91),Z2228,Z2228⟩,⟨Z3072,(R Z6018 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z563 4),Z4251,(R Z7168 u46 46),(R u4 Z563 4)⟩,⟨Z1573,(R Z4883 u78 78),Z1573,Z1573⟩,⟨Z2487,Z5388,Z2487,Z2487⟩,⟨Z3390,Z6342,Z3390,Z3390⟩⟩,⟨⟨Z892,(R Z4498 u56 56),(R Z7419 u46 46),Z892⟩,⟨(R u4 Z1833 4),(R (R Z4968 u79 79) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,(R Z5535 u103 103),Z2693,Z2693⟩,⟨Z3633,Z6570,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,(R Z6826 u47 47),(R u4 Z157 4)⟩,⟨Z1174,Z4706,(R Z7601 u46 46),Z1174⟩,⟨Z2083,(R (R Z5111 u56 56) u86 86),Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R Z5834 u56 56),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4127 u86 86),(R Z7019 u47 47),(R u68 Z367 68)⟩,⟨(R Z1415 u32 32),(R (R Z4805 u78 78) u91 91),(R Z7823 u46 46),(R Z1415 u32 32)⟩,⟨Z2267,Z5234,Z2267,Z2267⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6090 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u77 Z647 77) u78 78) u79 79),(R Z4304 u124 124),(R Z7211 u46 46),(R (R (R u77 Z647 77) u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z4900 u56 56) u78 78),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5416 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3460,Z6410,Z3460,Z3460⟩⟩,⟨⟨Z966,(R (R Z4537 u56 56) u103 103),(R Z7450 u47 47),Z966⟩,⟨Z1871,(R (R Z5006 u79 79) u103 103),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z5576,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3684,(R Z6642 u47 47),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R Z6727 u46 46),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),Z4616,(R Z7480 u47 47),(R u68 Z1010 68)⟩,⟨Z1959,(R Z5045 u79 79),Z1959,Z1959⟩,⟨(R u53 Z2759 53),(R Z5690 u124 124),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4018 u78 78),(R (R Z6878 u46 46) u47 47),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u57 Z1239 57),(R (R (R Z4740 u78 78) u79 79) u103 103),Z7688,(R u57 Z1239 57)⟩,⟨(R u106 Z2176 106),(R Z5173 u86 86),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2947 57),(R Z5861 u124 124),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,(R (R Z4178 u86 86) u124 124),(R Z7078 u46 46),Z452⟩,⟨Z1495,(R Z4842 u78 78),Z1495,Z1495⟩,⟨Z2376,(R Z5299 u56 56),Z2376,Z2376⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6186,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z758,(R Z4365 u91 91),Z7246,Z758⟩,⟨(R u106 Z1740 106),(R Z4923 u79 79),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2613,(R Z5488 u91 91),Z2613,Z2613⟩,⟨Z3534,Z6486,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z6761 u47 47),(R u65 Z34 65)⟩,⟨Z1081,(R Z4658 u56 56),Z7516,Z1081⟩,⟨Z1981,(R (R Z5069 u56 56) u86 86),Z1981,Z1981⟩,⟨(R u53 Z2820 53),(R (R Z5734 u56 56) u103 103),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4043 u78 78),Z6934,(R (R Z275 u78 78) u86 86)⟩,⟨Z1310,(R (R Z4763 u78 78) u86 86),Z7736,Z1310⟩,⟨(R Z2212 u47 47),(R (R Z5190 u86 86) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3003 57),Z5974,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4226,Z7132,(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1539 96),(R Z4869 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5336 u56 56),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3355,Z6306,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z4416,(R Z7284 u47 47),(R u65 Z845 65)⟩,⟨Z1805,(R Z4950 u79 79),Z1805,Z1805⟩,⟨Z2663,(R (R Z5505 u56 56) u91 91),Z2663,Z2663⟩,⟨Z3589,Z6542,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R Z6802 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,Z4689,(R Z7575 u47 47),Z1151⟩,⟨Z2068,(R (R Z5094 u86 86) u91 91),Z2068,Z2068⟩,⟨Z2898,(R Z5807 u56 56),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z339 4),(R Z4104 u79 79),(R Z6978 u46 46),(R u4 Z339 4)⟩,⟨Z1346,(R Z4791 u78 78),(R Z7784 u47 47),Z1346⟩,⟨Z2236,(R (R Z5219 u91 91) u124 124),Z2236,Z2236⟩,⟨Z3076,Z6046,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z577 68),Z4266,Z7191,(R u68 Z577 68)⟩,⟨(R u96 Z1588 96),(R Z4887 u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2491,(R Z5400 u124 124),Z2491,Z2491⟩,⟨Z3417,Z6361,Z3417,Z3417⟩⟩,⟨⟨Z914,Z4506,Z7425,Z914⟩,⟨(R u4 Z1838 4),(R (R Z4975 u56 56) u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2705,(R Z5555 u56 56),Z2705,Z2705⟩,⟨Z3641,(R Z6586 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3950,Z6834,(R u68 Z162 68)⟩,⟨Z1179,(R (R Z4712 u56 56) u124 124),(R (R Z7627 u46 46) u47 47),Z1179⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5129 u86 86),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2928 57),Z5842,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4142 u86 86),(R Z7027 u46 46),(R u68 Z377 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z4809 u56 56) u78 78) u91 91),(R Z7830 u47 47),(R Z1420 u32 32)⟩,⟨(R u106 Z2272 106),(R Z5260 u103 103),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 Z3200 128),Z6114,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),Z4310,Z7218,(R (R u77 Z651 77) u79 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z4904 u79 79) u86 86),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5427 u56 56) u91 91),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3469,Z6426,Z3469,Z3469⟩⟩,⟨⟨Z970,(R (R Z4544 u103 103) u124 124),Z7456,Z970⟩,⟨(R u53 Z1891 53),(R (R Z5011 u79 79) u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2736 53),Z5580,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,(R Z6662 u47 47),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z6736,(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R Z4633 u56 56),(R Z7486 u47 47),(R u68 Z1016 68)⟩,⟨Z1964,(R Z5050 u79 79),Z1964,Z1964⟩,⟨(R u53 Z2763 53),(R (R Z5702 u56 56) u124 124),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4025 u78 78),(R Z6897 u46 46),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R (R Z4749 u78 78) u79 79),(R Z7701 u46 46),(R u57 Z1248 57)⟩,⟨(R u106 Z2180 106),(R Z5177 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2953 57),(R Z5865 u56 56),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4186 u86 86),(R Z7103 u46 46),(R Z466 u42 42)⟩,⟨Z1507,(R Z4847 u78 78),Z1507,Z1507⟩,⟨(R u106 Z2385 106),Z5306,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6202,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z767,Z4374,Z7259,Z767⟩,⟨(R u106 Z1749 106),(R Z4930 u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2637,(R Z5493 u91 91),Z2637,Z2637⟩,⟨Z3547,Z6502,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,Z6782,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1091,Z4666,Z7525,Z1091⟩,⟨(R Z2002 u47 47),(R Z5076 u86 86),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2834 117),(R (R Z5740 u103 103) u124 124),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z281,(R Z4047 u78 78),(R Z6942 u46 46),Z281⟩,⟨Z1317,(R (R Z4767 u78 78) u86 86),(R Z7744 u46 46),Z1317⟩,⟨Z2217,(R Z5197 u103 103),Z2217,Z2217⟩,⟨(R u57 Z3013 57),Z5989,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z546,(R Z4237 u56 56),(R Z7141 u46 46),Z546⟩,⟨Z1565,(R Z4875 u78 78),Z1565,Z1565⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5354,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3373,Z6318,Z3373,Z3373⟩⟩,⟨⟨Z859,Z4478,Z7400,Z859⟩,⟨(R Z1816 u103 103),(R (R (R Z4955 u79 79) u91 91) u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2669,(R Z5521 u103 103),Z2669,Z2669⟩,⟨Z3595,Z6550,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3876,Z6812,(R u4 Z144 4)⟩,⟨Z1160,(R Z4693 u56 56),Z7582,Z1160⟩,⟨Z2073,(R (R (R Z5099 u86 86) u91 91) u124 124),Z2073,Z2073⟩,⟨(R u128 Z2902 128),Z5817,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4111 u79 79) u124 124),Z6994,(R u4 Z346 4)⟩,⟨Z1358,(R (R Z4795 u56 56) u78 78),(R (R Z7791 u46 46) u47 47),Z1358⟩,⟨Z2240,(R Z5224 u103 103),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6061,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4282,Z7195,(R u68 Z586 68)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z4892 u78 78),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2496 128),Z5407,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3424,Z6374,Z3424,Z3424⟩⟩,⟨⟨Z922,(R Z4518 u103 103),Z7434,Z922⟩,⟨(R u68 Z1854 68),(R Z4993 u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2716 u124 124),(R Z5562 u56 56),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3647,Z6606,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3978 u78 78) u86 86),Z6842,(R u68 Z166 68)⟩,⟨Z1183,(R Z4719 u56 56),Z7641,Z1183⟩,⟨(R u121 Z2121 121),(R (R Z5142 u86 86) u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),Z5846,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R Z4158 u86 86),(R Z7034 u47 47),Z387⟩,⟨Z1447,(R Z4814 u78 78),(R Z7838 u46 46),Z1447⟩,⟨Z2295,(R Z5266 u103 103),Z2295,Z2295⟩,⟨(R Z3233 u64 64),Z6130,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z669,(R Z4322 u91 91),(R Z7223 u46 46),Z669⟩,⟨(R u1 Z1663 1),(R (R Z4909 u79 79) u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R Z5445 u91 91),Z2581,Z2581⟩,⟨Z3475,Z6450,Z3475,Z3475⟩⟩,⟨⟨(R u4 Z980 4),(R Z4552 u103 103),Z7462,(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),(R (R Z5032 u56 56) u79 79),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),(R Z5584 u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3721,Z6682,Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37040 ok37040)
