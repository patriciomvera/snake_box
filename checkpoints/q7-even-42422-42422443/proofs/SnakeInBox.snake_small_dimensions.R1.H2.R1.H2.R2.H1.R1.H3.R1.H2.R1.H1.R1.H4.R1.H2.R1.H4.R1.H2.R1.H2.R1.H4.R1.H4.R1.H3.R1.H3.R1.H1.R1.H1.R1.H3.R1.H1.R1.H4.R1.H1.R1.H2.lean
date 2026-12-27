import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s18985 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 963857187447685150) (lf 155655) (lf 155655)) (node (lf 3020251171) (lf 138552693194836) (lf 3020251171) (lf 3020251171)) (node (lf 104576584825607806998102042) (lf 7969822190140798730272) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424567)) (node (node (lf 9463480452) (lf 102266124582956) (lf 9463480452) (lf 9463480452)) (node (lf 3959857203) (lf 6789041407241773760524) (lf 3959857203) (lf 3959857203)) (node (lf 909355) (lf 1153040263674527792) (lf 909355) (lf 909355)) (lf 3252619)) (node (node (lf 10268893333) (lf 7896044232040197341236) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198964) (lf 990882087504740366) (lf 138551150198964) (lf 138551150198964)) (lf 111830139851395718072385586) (lf 1026922978548154426)) (node (node (lf 105014031999119) (lf 963872580610670650) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663051) (lf 7010483406417541988374) (lf 1663051) (lf 1663051)) (lf 9445881521099734106302) (lf 117653516156956))) (node (node (node (lf 1597587) (lf 1035914782559535134) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292772) (lf 15435874394) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 2105565) (lf 990910676015448096) (lf 2105565) (lf 2105565)) (lf 3260741)) (node (node (lf 1543675923) (lf 11543461932) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 1153006176397639692) (lf 134702859493557) (lf 134702859493557)) (node (lf 1941613) (lf 140749837156408) (lf 1941613) (lf 1941613)) (lf 3506559)) (node (node (lf 85231410240267290920763402) (lf 963869282344288308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1153029266276384782) (lf 69823216705591) (lf 69823216705591)) (lf 8389566549) (lf 15435874311)) (node (node (lf 12013854883) (lf 139650460008506) (lf 12013854883) (lf 12013854883)) (node (lf 6107586579) (lf 103364160110614) (lf 6107586579) (lf 6107586579)) (lf 3211529) (lf 1035945568885194780))) (node (node (node (lf 1237127) (lf 117658348077086) (lf 1237127) (lf 1237127)) (node (lf 26941189349415) (lf 138003474448404) (lf 26941189349415) (lf 26941189349415)) (node (lf 57731139018789) (lf 6789194543922755797030) (lf 57731139018789) (lf 57731139018789)) (lf 3227993)) (node (node (lf 46731190542357) (lf 1144009971319881774) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 990893082486964236) (lf 1515577) (lf 1515577)) (node (lf 7449927727) (lf 140750239809598) (lf 7449927727) (lf 7449927727)) (lf 963857190736281630)) (node (node (lf 1279039888305586188) (lf 1144016568389681206) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228259873) (lf 1153006176934510612) (lf 4228259873) (lf 4228259873)) (lf 7986798647) (lf 1026907583170199580)) (node (node (lf 56628540203047) (lf 1135033558256894028) (lf 56628540203047) (lf 56628540203047)) (node (lf 8117540287063797563540) (lf 990879889286758426) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3195163) (lf 6862963501421172195358))) (node (node (node (lf 1812062219) (lf 7895990184446622285868) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 140748629434406) (lf 105015105872015) (lf 105015105872015)) (node (lf 135805189808295) (lf 140752253665318) (lf 135805189808295) (lf 135805189808295)) (lf 3408231)) (node (node (lf 118208171532435) (lf 117659421818926) (lf 118208171532435) (lf 118208171532435)) (node (lf 105016045559963) (lf 5903633721598635327502) (lf 105016045559963) (lf 105016045559963)) (lf 2105577) (lf 1026916381478387758)) (node (node (lf 52231030431771) (lf 117653784674358) (lf 52231030431771) (lf 52231030431771)) (node (lf 97926681115941660810297348) (lf 140750106034196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 208915598884972) (lf 98962086723612)) (node (node (lf 3825606697) (lf 138546787336270) (lf 3825606697) (lf 3825606697)) (node (lf 1108004270019068102) (lf 855768597904474138) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3309863) (lf 7895990176750040891422)))) (node (node (node (node (lf 286739) (lf 1134993975837900830) (lf 286739) (lf 286739)) (node (lf 3959775267) (lf 14362034262) (lf 3959775267) (lf 3959775267)) (node (lf 69825364451415) (lf 855787294031331360) (lf 69825364451415) (lf 69825364451415)) (lf 3309881)) (node (node (lf 81605370651179753903570950) (lf 1135001672419475500) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170899) (lf 846758103201513484) (lf 12148170899) (lf 12148170899)) (node (lf 109412288176133264657432618) (lf 103366441812024) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375485)) (node (node (lf 10805780629) (lf 98962086920244) (lf 10805780629) (lf 10805780629)) (node (lf 4228341815) (lf 1153012773601722382) (lf 4228341815) (lf 4228341815)) (lf 2007251) (lf 1089612)) (node (node (lf 855771900802154638) (lf 954865381624414266) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13624688778) (lf 990883187553255446) (lf 13624688778) (lf 13624688778)) (lf 17249067261) (lf 116553870327836))) (node (node (node (lf 172037) (lf 954849988058923038) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 1144052852273938522) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777825) (lf 6789149506826970382372) (lf 1777825) (lf 1777825)) (lf 3457357)) (node (node (lf 10403094675) (lf 138550008840236) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 990879888347234316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389501005) (lf 120959568150598) (lf 8389501005) (lf 8389501005)) (lf 98964972404764)) (node (node (lf 837756402512576650) (lf 12080332852) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216672799) (lf 140752253468686) (lf 69823216672799) (lf 69823216672799)) (lf 7852433461) (lf 17046683655)) (node (node (lf 88253503491431971867082756) (lf 639052) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430134467) (lf 1153025968278323222) (lf 14430134467) (lf 14430134467)) (lf 3162383) (lf 126450683035676))) (node (node (node (lf 335879) (lf 1035914782559649822) (lf 335879) (lf 335879)) (node (lf 61026184060967) (lf 1130507970409906202) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705543946405) (lf 7010591501604692099110) (lf 134705543946405) (lf 134705543946405)) (lf 3391835)) (node (node (lf 810731505810817156) (lf 102266258800686) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416614552) (lf 120958896668684) (lf 12416614552) (lf 12416614552)) (node (lf 1958119) (lf 140752253927494) (lf 1958119) (lf 1958119)) (lf 783720902088310828)) (node (node (lf 34636831121435) (lf 6040420406) (lf 34636831121435) (lf 34636831121435)) (node (lf 175926021652512) (lf 990879888884105236) (lf 175926021652512) (lf 175926021652512)) (lf 16577781975) (lf 810742494416699420)) (node (node (lf 783718705347707014) (lf 963886874261880910) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 9003002018649834291348) (lf 990883187821690906) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3473693) (lf 7895981169550786134046))) (node (node (node (lf 13624254603) (lf 7896017206044386557996) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 140752723574840) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1908841) (lf 7969822198936891752496) (lf 1908841) (lf 1908841)) (lf 3260777)) (node (node (lf 963857191877664902) (lf 125356003328046) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911276715) (lf 675618015739559950) (lf 105015911276715) (lf 105015911276715)) (lf 1153052362330144944) (lf 954862082686615559)) (node (node (lf 52231030431759) (lf 737334) (lf 52231030431759) (lf 52231030431759)) (node (lf 125358554259588) (lf 120956211937300) (lf 125358554259588) (lf 125358554259588)) (lf 9445872513900345131196) (lf 102258474139676)) (node (node (lf 11879653543) (lf 15435874382) (lf 11879653543) (lf 11879653543)) (node (lf 1777753) (lf 990910675612794906) (lf 1777753) (lf 1777753)) (lf 3457325) (lf 810734797969588254)))) (node (node (node (node (lf 1335429) (lf 7822257243650597011486) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 9371972927815693402198) (lf 12550774955) (lf 12550774955)) (node (lf 69825364451359) (lf 1044938478381236256) (lf 69825364451359) (lf 69825364451359)) (lf 3473723)) (node (node (lf 95668115988614) (lf 1135001672419491884) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339638464533) (lf 5903633720499123699724) (lf 31339638464533) (lf 31339638464533)) (node (lf 1941675) (lf 990896383974686776) (lf 1941675) (lf 1941675)) (lf 3473789)) (node (node (lf 14563942553) (lf 98962086936628) (lf 14563942553) (lf 14563942553)) (node (lf 4228309039) (lf 7010591488410552565774) (lf 4228309039) (lf 4228309039)) (lf 2023635) (lf 14228168788)) (node (node (lf 2214846493) (lf 9298122885732774887482) (lf 2214846493) (lf 2214846493)) (node (lf 12249124496039062568972) (lf 846777895082197014) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3162371) (lf 138546787237916))) (node (node (node (lf 1220741) (lf 1134993975838097438) (lf 1220741) (lf 1220741)) (node (lf 130304812884109) (lf 9372081023002843512934) (lf 130304812884109) (lf 130304812884109)) (node (lf 827491) (lf 7010555471708161441828) (lf 827491) (lf 827491)) (lf 3457359)) (node (node (lf 12013723795) (lf 810743596478529582) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 990882087370522636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2072813) (lf 14765490270) (lf 2072813) (lf 2072813)) (lf 125353251864604)) (node (node (lf 102264984453258) (lf 138550545711156) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551768223) (lf 6789077440436839301140) (lf 140200551768223) (lf 140200551768223)) (lf 16443547861) (lf 810734797835190300)) (node (node (lf 99517413531813) (lf 14227767372) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734814781461) (lf 120956346155030) (lf 46734814781461) (lf 46734814781461)) (lf 3227925) (lf 15301640220))) (node (node (node (lf 1253511) (lf 125354929586206) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1130507970812559392) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003056068993060733092) (lf 120958896881702) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539291)) (node (node (lf 1237015) (lf 954858784151945262) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1153025967607234572) (lf 1531963) (lf 1531963)) (node (lf 16040911023) (lf 140753059414120) (lf 16040911023) (lf 16040911023)) (lf 963864887183458348)) (node (node (lf 52229017165847) (lf 116553870327862) (lf 52229017165847) (lf 52229017165847)) (node (lf 13624729795) (lf 990888684977258516) (lf 13624729795) (lf 13624729795)) (lf 1007675) (lf 94564040146972)) (node (node (lf 1035923583015338118) (lf 1144030862041055310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106488855) (lf 990893083426488346) (lf 48934106488855) (lf 48934106488855)) (lf 3178785) (lf 9297933719155262193694))) (node (node (node (lf 11476885643) (lf 94563234922540) (lf 11476885643) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 140752723673156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15638241449) (lf 972880885416919088) (lf 15638241449) (lf 15638241449)) (lf 3457387)) (node (node (lf 3825410071) (lf 138550143057966) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 990876589946519566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 958515) (lf 12080021511)) (node (node (lf 88521357615247) (lf 17046683702) (lf 88521357615247) (lf 88521357615247)) (node (lf 117661100425350) (lf 6789095455934860443670) (lf 117661100425350) (lf 117661100425350)) (lf 2089087) (lf 6040240156)) (node (node (lf 12416524453) (lf 1144052852273938510) (lf 12416524453) (lf 12416524453)) (node (lf 14564384981) (lf 990882088712699936) (lf 14564384981) (lf 14564384981)) (lf 3178801) (lf 7822230222052832739358)))) (node (node (node (node (lf 1204363) (lf 9371783745845017919518) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 139652339056726) (lf 12550758539) (lf 12550758539)) (node (lf 69825364353055) (lf 855771896439357472) (lf 69825364353055) (lf 69825364353055)) (lf 3375425)) (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741415444) (lf 846761401736445964) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1859755) (lf 1153030368606601272) (lf 1859755) (lf 1859755)) (lf 3383707)) (node (node (lf 32437673631771) (lf 7896161325630509187124) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 120958896685070) (lf 8523341871) (lf 8523341871)) (lf 1728691) (lf 1089626)) (node (node (lf 2617548835) (lf 1144016568389943354) (lf 2617548835) (lf 2617548835)) (node (lf 5839167571) (lf 1153022669743390742) (lf 5839167571) (lf 5839167571)) (lf 3514795) (lf 14227767324))) (node (node (node (lf 188423) (lf 8486457123895660675102) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 140747018625038) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1859779) (lf 120958896865316) (lf 1859779) (lf 1859779)) (lf 3490133)) (node (node (lf 7748434236364146507923) (lf 963865983540707374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 846777894411108364) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980484269) (lf 17181409374) (lf 16980484269) (lf 16980484269)) (lf 783713205641134110)) (node (node (lf 18143888187405) (lf 963872580610506806) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196232862) (lf 6789095454835348815892) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 8523800679) (lf 86866653331484)) (node (node (lf 6641602578041397330052) (lf 1144031961552699468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 134704738771141) (lf 846764701210902554) (lf 134704738771141) (lf 134704738771141)) (lf 3211543) (lf 1144052852273938460))) (node (node (node (lf 1384601) (lf 138549069316126) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 140752723378208) (lf 97318524477583) (lf 97318524477583)) (node (lf 108203214782563847118798886) (lf 855775194974240806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613)) (node (node (lf 84023517546408279848181766) (lf 1144009971320078382) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11585104749883086422042) (lf 140746884366348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1958065) (lf 810743599364210734)) (node (node (lf 34636696870935) (lf 963886874261880886) (lf 34636696870935) (lf 34636696870935)) (node (lf 55530505150531) (lf 1153022669609173012) (lf 55530505150531) (lf 55530505150531)) (lf 2072701) (lf 11677319196)) (node (node (lf 3825541159) (lf 1135024762163740750) (lf 3825541159) (lf 3825541159)) (node (lf 119311441649815) (lf 120958896783386) (lf 119311441649815) (lf 119311441649815)) (lf 3309861) (lf 6862972508620426952734))) (node (node (node (lf 42334217805837) (lf 1144008871808253996) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 17181728862) (lf 11879686313) (lf 11879686313)) (node (lf 893003) (lf 140750106263600) (lf 893003) (lf 893003)) (lf 3359091)) (node (node (lf 5972893717) (lf 98962086740020) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021045) (lf 846764700405596174) (lf 139100906021045) (lf 139100906021045)) (lf 974899) (lf 125353251864630)) (node (node (lf 105014166282383) (lf 102260621803578) (lf 105014166282383) (lf 105014166282383)) (node (lf 1035945575395639430) (lf 693636812295585814) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 14093884496544365527102) (lf 102260621656092)) (node (node (lf 15637881001) (lf 14227816532) (lf 15637881001) (lf 15637881001)) (node (lf 12765696389844703002698) (lf 990888685782564896) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3473717) (lf 9371756724247253647390))))) (node (node (node (node (node (lf 548871) (lf 86867458834462) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 139652204838996) (lf 3959791659) (lf 3959791659)) (node (lf 16980353237) (lf 990893083829141536) (lf 16980353237) (lf 16980353237)) (lf 3473719)) (node (node (lf 11543879812) (lf 963864884029259820) (lf 11543879812) (lf 11543879812)) (node (lf 3959873587) (lf 846754804666581004) (lf 3959873587) (lf 3959873587)) (node (lf 811083) (lf 140752253747248) (lf 811083) (lf 811083)) (lf 3449251)) (node (node (lf 10805780631) (lf 102266661453876) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198956) (lf 1153011674090078222) (lf 138551150198956) (lf 138551150198956)) (lf 2023669) (lf 12483338298)) (node (node (lf 720663361889681550) (lf 12482887738) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5302231115) (lf 990879889018322966) (lf 5302231115) (lf 5302231115)) (lf 1153061709118619838) (lf 6040420380))) (node (node (node (lf 1597603) (lf 10603823134) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292748) (lf 1135033558256894042) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1810593) (lf 120957017243680) (lf 1810593) (lf 1810593)) (lf 3227975)) (node (node (lf 1812111379) (lf 1144008871808548908) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 6493974566855176880140) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389501029) (lf 120959031279678) (lf 8389501029) (lf 8389501029)) (lf 3539327)) (node (node (lf 85232590957989897410068490) (lf 117659824472116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705583) (lf 1153030365788028942) (lf 69823216705583) (lf 69823216705583)) (lf 8389566517) (lf 16912523388)) (node (node (lf 8338730055520019054755) (lf 9372080998813587701818) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430150867) (lf 140750106050582) (lf 14430150867) (lf 14430150867)) (lf 3260681) (lf 14362001436))) (node (node (node (lf 1368199) (lf 9298122870339612098590) (lf 1368199) (lf 1368199)) (node (lf 26941189349391) (lf 140752723279892) (lf 26941189349391) (lf 26941189349391)) (node (lf 107598678076773038304280644) (lf 990888686185218086) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277145)) (node (node (lf 46732801187861) (lf 837765193437495342) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 828739303558807564) (lf 3825655861) (lf 3825655861)) (node (lf 8523735119) (lf 140752253911108) (lf 8523735119) (lf 8523735119)) (lf 86870479028254)) (node (node (lf 1302559) (lf 5235114038) (lf 1302559) (lf 1302559)) (node (lf 3825606689) (lf 6051252713483388846100) (lf 3825606689) (lf 3825606689)) (lf 7986667575) (lf 1035914782559158300)) (node (node (lf 88858040197222780681601030) (lf 16912449612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9003002018649834406036) (lf 720660609083113498) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244315) (lf 774706002426953758))) (node (node (node (lf 9597722763) (lf 95669054717996) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 140752723509296) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076870068535266394310) (lf 140748629196838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424615)) (node (node (lf 711652314142883974) (lf 11677679662) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399648939) (lf 6789077437138304417806) (lf 103916399648939) (lf 103916399648939)) (lf 17248886961) (lf 11678031918)) (node (node (lf 34636696838159) (lf 14362001462) (lf 34636696838159) (lf 34636696838159)) (node (lf 116561454579844) (lf 990896381558767636) (lf 116561454579844) (lf 116561454579844)) (lf 1711436586065756268) (lf 1035926877187244060)) (node (node (lf 7046832169) (lf 139646433181774) (lf 7046832169) (lf 7046832169)) (node (lf 972895731106496662) (lf 990899680496353306) (lf 972895731106496662) (lf 972895731106496662)) (lf 3375405) (lf 783713202621235230)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144001175226859550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 1135024762163773526) (lf 3959775243) (lf 3959775243)) (node (lf 52232909938719) (lf 972880884343177248) (lf 52232909938719) (lf 52232909938719)) (lf 3359035)) (node (node (lf 783713206178758790) (lf 963864884029276204) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12550824099) (lf 990873291277369356) (lf 12550824099) (lf 12550824099)) (node (lf 1958125) (lf 1044938479991849016) (lf 1958125) (lf 1958125)) (lf 3391869)) (node (node (lf 12416393365) (lf 12080218164) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 846773496498749454) (lf 4228341807) (lf 4228341807)) (lf 2007219) (lf 1089614)) (node (node (lf 855771350710796430) (lf 116560715481146) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 42336231399437) (lf 846773497035620374) (lf 42336231399437) (lf 42336231399437)) (lf 17249067261) (lf 117653516173340))) (node (node (node (lf 303109) (lf 86867459031070) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 138553766936676) (lf 103915728511141) (lf 103915728511141)) (node (lf 17248755873) (lf 990883188492779556) (lf 17248755873) (lf 17248755873)) (lf 3490125)) (node (node (lf 12013707411) (lf 139649520484396) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 720652912501719052) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389500973) (lf 108864268386374) (lf 8389500973) (lf 8389500973)) (lf 98965106622492)) (node (node (lf 86871821664394) (lf 1144013269855060020) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015911243935) (lf 140747018584078) (lf 105015911243935) (lf 105015911243935)) (lf 16980549861) (lf 1144052852273938437)) (node (node (lf 88255274414894044227608580) (lf 139646433083468) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14430134419) (lf 990900779739562006) (lf 14430134419) (lf 14430134419)) (lf 3244303) (lf 737308))) (node (node (node (lf 598023) (lf 10603937822) (lf 598023) (lf 598023)) (node (lf 34637904994319) (lf 138003474497562) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003074085041039229124) (lf 7231952430489609371686) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440987)) (node (node (lf 954846693886673028) (lf 9297996778346138517550) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716906541208) (lf 103363489021964) (lf 101716906541208) (lf 101716906541208)) (node (lf 2089199) (lf 120960775340120) (lf 2089199) (lf 2089199)) (lf 94566925910060)) (node (node (lf 52229017165851) (lf 622646) (lf 52229017165851) (lf 52229017165851)) (node (lf 175926021586976) (lf 720657310548230164) (lf 175926021586976) (lf 175926021586976)) (lf 1024123) (lf 94561624227868)) (node (node (lf 8486285992611741450374) (lf 116554273030222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761367) (lf 990888685379911706) (lf 1761367) (lf 1761367)) (lf 3490077) (lf 774706003366477854))) (node (node (node (lf 10403045515) (lf 810742496966901804) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 16846127292) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13282128667113555558440) (lf 990893084902883376) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359083)) (node (node (lf 963857191810515078) (lf 9371972905825460846638) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911211163) (lf 1153003977508569102) (lf 105015911211163) (lf 105015911211163)) (lf 974965) (lf 98964972716084)) (node (node (lf 86441664369572614550798358) (lf 139646433181750) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 56630687948871) (lf 140752253517844) (lf 56630687948871) (lf 56630687948871)) (lf 9445872513900345000124) (lf 5100716060)) (node (node (lf 12416524455) (lf 1135033558256894030) (lf 12416524455) (lf 12416524455)) (node (lf 12691760790363645214744) (lf 120956614590490) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522861) (lf 6862999530218191224862)))) (node (node (node (node (lf 1597573) (lf 8412553054010376405022) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 126458199326806) (lf 12550791339) (lf 12550791339)) (node (lf 69825364418639) (lf 140750106132512) (lf 69825364418639) (lf 69825364418639)) (lf 3506491)) (node (node (lf 1140973581) (lf 1144008871808450604) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530148) (lf 846759202713157644) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1958115) (lf 855785090578890808) (lf 1958115) (lf 1958115)) (lf 3506557)) (node (node (lf 14564139161) (lf 12080234548) (lf 14564139161) (lf 14564139161)) (node (lf 4228309023) (lf 990893082621181966) (lf 4228309023) (lf 4228309023)) (lf 2023603) (lf 14227767303)) (node (node (lf 10625473221738958618640) (lf 1026922976333479994) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1495254455082844172) (lf 7010591492808599076886) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 3260675) (lf 139646433083420))) (node (node (node (lf 1351813) (lf 1144001175227056158) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 139654889193596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 843875) (lf 990888686051000356) (lf 843875) (lf 843875)) (lf 3375445)) (node (node (lf 14161207443) (lf 98967723868206) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 990883186882166796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1941677) (lf 127558114312296) (lf 1941677) (lf 1941677)) (lf 1089564)) (node (node (lf 18143888236565) (lf 139650057355316) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 846759203250028564) (lf 105015844126878) (lf 105015844126878)) (lf 16443547829) (lf 86865042718748)) (node (node (lf 125905692598437) (lf 1144030862041055308) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933972254741) (lf 140752253534230) (lf 48933972254741) (lf 48933972254741)) (lf 3277077) (lf 15435874332))) (node (node (node (lf 1384583) (lf 9371972897029367824414) (lf 1384583) (lf 1384583)) (node (lf 105015240155307) (lf 124809335013408) (lf 105015240155307) (lf 105015240155307)) (node (lf 9003074083391570215076) (lf 103365233852454) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 47832447049751) (lf 95663552053294) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909034) (lf 1153030365653811212) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 17114718383) (lf 1026915281966759980)) (node (node (lf 52229017165839) (lf 117653516173366) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161600707) (lf 846777894947979284) (lf 14161600707) (lf 14161600707)) (lf 2072827) (lf 11543085084)) (node (node (lf 1384489) (lf 117653784674382) (lf 1384489) (lf 1384489)) (node (lf 52232641372183) (lf 828747000140202010) (lf 52232641372183) (lf 52232641372183)) (lf 3211553) (lf 9371720695450234617886))) (node (node (node (lf 13624369291) (lf 954857684640120876) (lf 13624369291) (lf 13624369291)) (node (lf 97318524526761) (lf 15235514462) (lf 97318524526761) (lf 97318524526761)) (node (lf 128108541542568) (lf 120958896963632) (lf 128108541542568) (lf 128108541542568)) (lf 3539307)) (node (node (lf 5972893719) (lf 139649654702126) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 693632414249074702) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1007735) (lf 12080701492)) (node (node (lf 105014166282395) (lf 1144052852273938486) (lf 105014166282395) (lf 105014166282395)) (node (lf 126457193447558) (lf 846761402407534614) (lf 126457193447558) (lf 126457193447558)) (lf 14093884496544902529118) (lf 442396)) (node (node (lf 15637749925) (lf 963886874530332756) (lf 15637749925) (lf 15637749925)) (node (lf 14564384921) (lf 990883188224344096) (lf 14564384921) (lf 14564384921)) (lf 3244337) (lf 810734800385507358)))) (node (node (node (node (lf 1335435) (lf 86866653708318) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 9372081014206750490710) (lf 1417261) (lf 1417261)) (node (lf 1810649) (lf 1153025968949411872) (lf 1810649) (lf 1810649)) (lf 3408193)) (node (node (lf 3288473613) (lf 9371900847131911159852) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 7969687071156861091852) (lf 103915996995733) (lf 103915996995733)) (node (lf 2056363) (lf 1153040264211398712) (lf 2056363) (lf 2056363)) (lf 3408255)) (node (node (lf 50029859676187) (lf 954862083089530932) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 103363623239694) (lf 8523341855) (lf 8523341855)) (lf 9224480056518695862450) (lf 15301910628)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (node (lf 6107603027) (lf 891816090379272214) (lf 6107603027) (lf 6107603027)) (lf 3547567) (lf 1144030862041055260))) (node (node (node (lf 319495) (lf 116558836432926) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 140752723230734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1859747) (lf 103365099634724) (lf 1859747) (lf 1859747)) (lf 3424599)) (node (node (lf 1220629) (lf 95663551856686) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7010591487311040937996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1957999) (lf 990899682912272446) (lf 1957999) (lf 1957999)) (lf 86870478913566)) (node (node (lf 1279039888305635348) (lf 102260621656118) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 139650795946142) (lf 846761402273316884) (lf 139650795946142) (lf 139650795946142)) (lf 8523800663) (lf 954849988058529820)) (node (node (lf 8412490009117514285188) (lf 737356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121510330671253) (lf 7010483408616565243930) (lf 121510330671253) (lf 121510330671253)) (lf 3227927) (lf 6420241643651337650206))) (node (node (node (lf 92369178378372) (lf 139648580960286) (lf 92369178378372) (lf 92369178378372)) (node (lf 105015240155279) (lf 140752723410980) (lf 105015240155279) (lf 105015240155279)) (node (lf 108203214782563297027211302) (lf 1153025969352065062) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457381)) (node (node (lf 84023517546408279781031942) (lf 954858784554647598) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124557991190806554) (lf 990873291411587086) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1941737) (lf 95666437537838)) (node (node (lf 52228882915351) (lf 116554273030198) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412161093) (lf 855787293226024980) (lf 46734412161093) (lf 46734412161093)) (lf 1711436586065756268) (lf 98959670804508)) (node (node (lf 7046766631) (lf 1144031961552699470) (lf 7046766631) (lf 7046766631)) (node (lf 135804250415255) (lf 103364428546074) (lf 135804250415255) (lf 135804250415255)) (lf 3162407) (lf 783713201681711134))) (node (node (node (lf 80999653353768227677749252) (lf 837764093925867564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318457409704) (lf 140753059471464) (lf 97318457409704) (lf 97318457409704)) (node (lf 892971) (lf 7969849220534656024624) (lf 892971) (lf 892971)) (lf 3391859)) (node (node (lf 3825475609) (lf 12080037940) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021037) (lf 990879888481452046) (lf 139100906021037) (lf 139100906021037)) (lf 811091) (lf 1089590)) (node (node (lf 87421577519247) (lf 12482871354) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973286983) (lf 1153006177068728342) (lf 5973286983) (lf 5973286983)) (lf 115457101795695841518534718) (lf 12482723868)) (node (node (lf 8560118009301034123428) (lf 1144030862041104468) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12765696389844703002650) (lf 1153018272367902752) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522869) (lf 86866519310366))))) (node (node (node (node (node (lf 155659) (lf 1026907583170396190) (lf 155659) (lf 155659)) (node (lf 3020251147) (lf 9372081013107238862932) (lf 3020251147) (lf 3020251147)) (node (lf 16913244372) (lf 828750298675085344) (lf 16913244372) (lf 16913244372)) (lf 3522871)) (node (node (lf 43433863667727) (lf 94564040409132) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550840499) (lf 990869992742436876) (lf 12550840499) (lf 12550840499)) (node (lf 811051) (lf 140749300285488) (lf 811051) (lf 811051)) (lf 3187075)) (node (node (lf 12416393367) (lf 954862082686812212) (lf 12416393367) (lf 12416393367)) (node (lf 138551150149804) (lf 7305658328797149446158) (lf 138551150149804) (lf 138551150149804)) (lf 2056437) (lf 12482723847)) (node (node (lf 855771900802187414) (lf 1135009369000886330) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 6107537483) (lf 720658410059857942) (lf 6107537483) (lf 6107537483)) (lf 1153061709118554302) (lf 622620))) (node (node (node (lf 7158066364012550996100) (lf 1134993975838081054) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532857727317475340) (lf 16912449626) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 17248788641) (lf 140752253616160) (lf 17248788641) (lf 17248788641)) (lf 3375437)) (node (node (lf 1812127763) (lf 125355869110316) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 6789122472035066576908) (lf 103915996881045) (lf 103915996881045)) (node (lf 7315693645) (lf 107764756758596) (lf 7315693645) (lf 7315693645)) (lf 1089543)) (node (node (lf 102815008776339) (lf 9298122882434240004148) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705567) (lf 1153040261392826382) (lf 69823216705567) (lf 69823216705567)) (lf 7852564565) (lf 16912539772)) (node (node (lf 1351717) (lf 116553870327884) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 990896381692985366) (lf 14295916739) (lf 14295916739)) (lf 3293449) (lf 1144031961552699420))) (node (node (node (lf 1630343) (lf 9371909846634584522782) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 140752723296278) (lf 34637904994343) (lf 34637904994343)) (node (lf 107598678076771388835266596) (lf 8560081975002093977638) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342681)) (node (node (lf 83418980840614172431630340) (lf 7822257252446690033710) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 1153022669072302092) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523735087) (lf 990910678565584966) (lf 8523735087) (lf 8523735087)) (lf 10604290078)) (node (node (lf 18144022454295) (lf 116553870311478) (lf 18144022454295) (lf 18144022454295)) (node (lf 1441185969377509408) (lf 6789122476433113088020) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 17114783975) (lf 10603446300)) (node (node (lf 96218610196643) (lf 17046683724) (lf 96218610196643) (lf 96218610196643)) (node (lf 9002984002601856041108) (lf 1153009475872096282) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375389) (lf 774706002561171486))) (node (node (node (lf 10403029131) (lf 9371729710346070769708) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 124809335210040) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076870068535266394278) (lf 7010591507102250238000) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457383)) (node (node (lf 7895918115861830975622) (lf 1135002771931217966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399648923) (lf 846759202847375374) (lf 103916399648923) (lf 103916399648923)) (lf 1908913) (lf 98964972421172)) (node (node (lf 52228882882575) (lf 1135024762163740726) (lf 52228882882575) (lf 52228882882575)) (node (lf 125357547602052) (lf 1153025968144105492) (lf 125357547602052) (lf 125357547602052)) (lf 141304224522429) (lf 12080021532)) (node (node (lf 7046897705) (lf 15301640270) (lf 7046897705) (lf 7046897705)) (node (lf 1108004270019068054) (lf 990900780007997466) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3391789) (lf 95668115193886)))) (node (node (node (node (lf 1138821) (lf 837756397210255390) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 1144031961552732246) (lf 11745468587) (lf 11745468587)) (node (lf 69825364451407) (lf 120958896832544) (lf 69825364451407) (lf 69825364451407)) (lf 3391803)) (node (node (lf 86871016292486) (lf 1035922479140945964) (lf 86871016292486) (lf 86871016292486)) (node (lf 12550824083) (lf 666609716973174796) (lf 12550824083) (lf 12550824083)) (node (lf 2056429) (lf 140750106329144) (lf 2056429) (lf 2056429)) (lf 3416479)) (node (node (lf 14563877013) (lf 1144013269854945332) (lf 14563877013) (lf 14563877013)) (node (lf 4228341791) (lf 990888684574605326) (lf 4228341791) (lf 4228341791)) (lf 2056439) (lf 963886877416013908)) (node (node (lf 1318945) (lf 9371900854828492554298) (lf 1318945) (lf 1318945)) (node (lf 1495254455082893380) (lf 990888685111476246) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 2105599) (lf 6040436764))) (node (node (node (lf 565253) (lf 1035914782559551518) (lf 565253) (lf 565253)) (node (lf 103915728511117) (lf 139653278580836) (lf 103915728511117) (lf 103915728511117)) (node (lf 2105505) (lf 6789194542823244169252) (lf 2105505) (lf 2105505)) (lf 3539277)) (node (node (lf 14161191059) (lf 9372080991117006307372) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1153009474932572172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7315497005) (lf 118759873036376) (lf 7315497005) (lf 7315497005)) (lf 117656804573212)) (node (node (lf 102265185853586) (lf 125356405981236) (lf 102265185853586) (lf 102265185853586)) (node (lf 140200551866543) (lf 1153049057485979662) (lf 140200551866543) (lf 140200551866543)) (lf 16980549845) (lf 1144052852273938439)) (node (node (lf 99517413499043) (lf 963886874261880908) (lf 99517413499043) (lf 99517413499043)) (node (lf 963886882651390098) (lf 1153030366324899862) (lf 963886882651390098) (lf 963886882651390098)) (lf 3260687) (lf 138546787336220))) (node (node (node (lf 79791760605869320014184452) (lf 1134993975838195742) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 61026184060943) (lf 137999044821018) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003074085041039229092) (lf 990893084231794726) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473755)) (node (node (lf 954862087049461892) (lf 1135002771931103278) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416516248) (lf 140750105968652) (lf 12416516248) (lf 12416516248)) (node (lf 1958063) (lf 140752254074968) (lf 1958063) (lf 1958063)) (lf 837764097616855084)) (node (node (lf 18144022421519) (lf 138546787221558) (lf 18144022421519) (lf 18144022421519)) (node (lf 13356277955) (lf 1153009475469443092) (lf 13356277955) (lf 13356277955)) (lf 1040507) (lf 954857684640038940)) (node (node (lf 1035920284480454790) (lf 1026937269984591950) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232775721031) (lf 1153018271965249562) (lf 52232775721031) (lf 52232775721031)) (lf 3522845) (lf 8486276979910565527582))) (node (node (node (lf 11476787339) (lf 98967589650476) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 138001460740158) (lf 1450033) (lf 1450033)) (node (lf 15638257893) (lf 8560118009296671146032) (lf 15638257893) (lf 15638257893)) (lf 3391851)) (node (node (lf 1677910037) (lf 126455514972206) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 5903651735997144842254) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 958563) (lf 1026919680013271092)) (node (node (lf 86441664369572614550798350) (lf 15301640246) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 98531217821735768226848774) (lf 140747421237268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9445872513899808129212) (lf 5234933788)) (node (node (lf 15637749927) (lf 16912449614) (lf 15637749927) (lf 15637749927)) (node (lf 12691760790363645214744) (lf 140752253567002) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3408175) (lf 810734799445983262)))) (node (node (node (node (lf 1138823) (lf 102265185058846) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 9298194958719975735382) (lf 11745452171) (lf 11745452171)) (node (lf 52232641437727) (lf 7969849211738563002400) (lf 52232641437727) (lf 52232641437727)) (lf 3522875)) (node (node (lf 2214731791) (lf 7896161321232462676012) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530132) (lf 990874390789013516) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1958091) (lf 8560145035292481929272) (lf 1958091) (lf 1958091)) (lf 3539325)) (node (node (lf 7969822190145161576596) (lf 1135006070466002996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341879) (lf 828740403070435342) (lf 8523341879) (lf 8523341879)) (lf 2056403) (lf 1144030862041055239)) (node (node (lf 10805829785) (lf 12482986042) (lf 10805829785) (lf 10805829785)) (node (lf 52232104501263) (lf 990893083158052886) (lf 52232104501263) (lf 52232104501263)) (lf 3416479) (lf 963886874261880860))) (node (node (node (lf 1613957) (lf 7896161313535881281566) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486564) (lf 138003474382860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1876195) (lf 7231952429390097743908) (lf 1876195) (lf 1876195)) (lf 3424597)) (node (node (lf 12013756563) (lf 95662746550318) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 846773496364531724) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980484325) (lf 17181671612) (lf 16980484325) (lf 16980484325)) (lf 1105948)) (node (node (lf 18143888236557) (lf 102259816349750) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 990874391325884436) (lf 139650796044462) (lf 139650796044462)) (lf 16443416757) (lf 837756396002066460)) (node (node (lf 125906229469349) (lf 117653784674380) (lf 125906229469349) (lf 125906229469349)) (node (lf 12544308436063486623764) (lf 140747555454998) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326229) (lf 16912449564))) (node (node (node (lf 1253509) (lf 126454441230366) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 138003474546720) (lf 97318524510351) (lf 97318524510351)) (node (lf 1892455) (lf 140750106181670) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 11677581358) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 120955675066380) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1958121) (lf 1035922481221517356)) (node (node (lf 52231030448159) (lf 639030) (lf 52231030448159) (lf 52231030448159)) (node (lf 14161633475) (lf 990893083023835156) (lf 14161633475) (lf 14161633475)) (lf 2089211) (lf 1144008871808172060)) (node (node (lf 2751782949) (lf 1035945568885194830) (lf 2751782949) (lf 2751782949)) (node (lf 103367511432038939215151174) (lf 1153022670011826202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277089) (lf 6641611579735509680158))) (node (node (node (lf 1155085) (lf 94564040228908) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 17181728988) (lf 11879702701) (lf 11879702701)) (node (lf 909421) (lf 103365904941104) (lf 909421) (lf 909421)) (lf 3285391)) (node (node (lf 2214797333) (lf 9372080992216517935150) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 6493974567954688507918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 974947) (lf 102263507337270)) (node (node (lf 88521357582479) (lf 102259816497210) (lf 88521357582479) (lf 88521357582479)) (node (lf 1035945575395639430) (lf 7010456384819777716246) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 14093884496544902529086) (lf 139646432886812)) (node (node (lf 12416589993) (lf 117661971955796) (lf 12416589993) (lf 12416589993)) (node (lf 14564368537) (lf 846773497706709024) (lf 14564368537) (lf 14564368537)) (lf 3375413) (lf 8486313008707584557086)))) (node (node (node (node (lf 1597579) (lf 954849988058906654) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 15301640282) (lf 26941055082509) (lf 26941055082509)) (node (lf 17248788697) (lf 990899680899006496) (lf 17248788697) (lf 17248788697)) (lf 3522881)) (node (node (lf 3288604689) (lf 963864884297777196) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 990876589812301836) (lf 103916265447589) (lf 103916265447589)) (node (lf 1663147) (lf 120958627856440) (lf 1663147) (lf 1663147)) (lf 3441023)) (node (node (lf 50031738724379) (lf 116560312827956) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 990896381156114446) (lf 34638576148527) (lf 34638576148527)) (lf 2007157) (lf 15301640199)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (node (lf 6107619411) (lf 972880883672088598) (lf 6107619411) (lf 6107619411)) (lf 3383707) (lf 117653784674332))) (node (node (node (lf 581639) (lf 9371900839435329765406) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 140747018821646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1876069) (lf 990896382632509476) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 29139004465171) (lf 11677384750) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 7231952416195958210572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523735143) (lf 990910678028714046) (lf 8523735143) (lf 8523735143)) (lf 954849991347306526)) (node (node (lf 1279039888305635340) (lf 12482723894) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228325425) (lf 990876590349172756) (lf 4228325425) (lf 4228325425)) (lf 8523800631) (lf 963857187447488540)) (node (node (lf 8412526037914533249156) (lf 139646433181772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 134704470204565) (lf 7231844337501482516506) (lf 134704470204565) (lf 134704470204565)) (lf 3277079) (lf 6641602572536254922782))) (node (node (node (lf 1006739467) (lf 9372080983420424912926) (lf 1006739467) (lf 1006739467)) (node (lf 131404458762415) (lf 120957419937830) (lf 131404458762415) (lf 131404458762415)) (node (lf 131407277777095) (lf 882796792738512934) (lf 131407277777095) (lf 131407277777095)) (lf 3506533)) (node (node (lf 118207768879251) (lf 116559910174766) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559987) (lf 1153002877996924942) (lf 105016045559987) (lf 105016045559987)) (lf 2105581) (lf 837765197128482862)) (node (node (lf 34636696870927) (lf 14227767350) (lf 34636696870927) (lf 34636696870927)) (node (lf 55530505183301) (lf 120958896734228) (lf 55530505183301) (lf 55530505183301)) (lf 1711436586065756268) (lf 98961147199516)) (node (node (lf 3288670245) (lf 125351037190222) (lf 3288670245) (lf 3288670245)) (node (lf 118211661586583) (lf 140750106083354) (lf 118211661586583) (lf 118211661586583)) (lf 3227943) (lf 783713201815928862))) (node (node (node (lf 81000834017446539126980612) (lf 7896044227642150830124) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 5903597691702104670220) (lf 1466419) (lf 1466419)) (node (lf 909411) (lf 990896383437815856) (lf 909411) (lf 909411)) (lf 3424627)) (node (node (lf 5972959257) (lf 1144013269854765108) (lf 5972959257) (lf 5972959257)) (node (lf 139100905971885) (lf 720654012013346830) (lf 139100905971885) (lf 139100905971885)) (lf 811059) (lf 442375)) (node (node (lf 105014032031895) (lf 1144016568389828666) (lf 105014032031895) (lf 105014032031895)) (node (lf 5973286981) (lf 6789122477532624715798) (lf 5973286981) (lf 5973286981)) (lf 140204310388927) (lf 1144016568389681180)) (node (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (node (lf 12765696389844702937114) (lf 846777895753285664) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359031) (lf 86866653528094))))) (node (node (node (node (node (lf 286731) (lf 10603642910) (lf 286731) (lf 286731)) (node (lf 3959808043) (lf 1026938369496268886) (lf 3959808043) (lf 3959808043)) (node (lf 52232909938767) (lf 1153022670414479392) (lf 52232909938767) (lf 52232909938767)) (lf 3178809)) (node (node (lf 81604190059559036492267526) (lf 11543347244) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170915) (lf 6789068428839538032652) (lf 12148170915) (lf 12148170915)) (node (lf 614443) (lf 120958897029176) (lf 614443) (lf 614443)) (lf 3219847)) (node (node (lf 14563877015) (lf 963869282075770932) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 990883187016384526) (lf 1564735) (lf 1564735)) (lf 2007267) (lf 12483354682)) (node (node (lf 855771900802187406) (lf 7896161328929044070458) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 6107553867) (lf 1153009475603660822) (lf 6107553867) (lf 6107553867)) (lf 1148555360443678910) (lf 139646433067036))) (node (node (node (lf 106501) (lf 1144001175227039774) (lf 106501) (lf 106501)) (node (lf 11068532859376786243596) (lf 17046683738) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 2105561) (lf 140748226543648) (lf 2105561) (lf 2105561)) (lf 3440973)) (node (node (lf 10134659219) (lf 9371981911925203976236) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 846764700271378444) (lf 134702322458773) (lf 134702322458773)) (node (lf 7315693613) (lf 972886383780364358) (lf 7315693613) (lf 7315693613)) (lf 95666437472284)) (node (node (lf 102815008776331) (lf 9371909858729212428340) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216672815) (lf 120955809284110) (lf 69823216672815) (lf 69823216672815)) (lf 7852564533) (lf 17046741118)) (node (node (lf 55528894341157) (lf 126450682937420) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916691) (lf 855766398881218582) (lf 14295916691) (lf 14295916691)) (lf 3195149) (lf 125351037190172))) (node (node (node (lf 204807) (lf 1026907583170691102) (lf 204807) (lf 204807)) (node (lf 26941189316623) (lf 1130491477735243802) (lf 26941189316623) (lf 26941189316623)) (node (lf 130307766132933) (lf 1153018272770555942) (lf 130307766132933) (lf 130307766132933)) (lf 3359067)) (node (node (lf 117110136316053) (lf 7896044228741662457902) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416614568) (lf 855787292689154060) (lf 12416614568) (lf 12416614568)) (node (lf 7449731119) (lf 120959567380550) (lf 7449731119) (lf 7449731119)) (lf 10604306462)) (node (node (lf 18144022454287) (lf 117653516156982) (lf 18144022454287) (lf 18144022454287)) (node (lf 175926021652528) (lf 846764700808249364) (lf 175926021652528) (lf 175926021652528)) (lf 17114783959) (lf 1144001175226662940)) (node (node (lf 127004935774371) (lf 1144052852273938508) (lf 127004935774371) (lf 127004935774371)) (node (lf 9003002017000365523092) (lf 990882088310046746) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440925) (lf 7822194193255813709854))) (node (node (node (lf 11476770955) (lf 810742494550982700) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 140749837197368) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076870067985174806694) (lf 7231952435987167510576) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539303)) (node (node (lf 963853893275631750) (lf 1144009971320176686) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399583387) (lf 990874390923231246) (lf 103916399583387) (lf 103916399583387)) (lf 2105521) (lf 954862085975212084)) (node (node (lf 52231030431767) (lf 125351037190198) (lf 52231030431767) (lf 52231030431767)) (node (lf 1026937276495052932) (lf 1153029266679037972) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9445872513900345131228) (lf 1144013269854748700)) (node (node (lf 11342766245) (lf 1144039658134208590) (lf 11342766245) (lf 11342766245)) (node (lf 1108004270018969750) (lf 1153030366593335322) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3440941) (lf 9297942726354516951070)))) (node (node (node (node (lf 1204357) (lf 837756397344473118) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 125358687682646) (lf 11611234467) (lf 11611234467)) (node (lf 52232909873183) (lf 103364831199264) (lf 52232909873183) (lf 52232909873183)) (lf 3440955)) (node (node (lf 95667109314694) (lf 11543363628) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 1153002877862707212) (lf 1482805) (lf 1482805)) (node (lf 1941707) (lf 7969849224932702535736) (lf 1941707) (lf 1941707)) (lf 3441021)) (node (node (lf 12416458905) (lf 954862082686828596) (lf 12416458905) (lf 12416458905)) (node (lf 8523341883) (lf 1153018271159943182) (lf 8523341883) (lf 8523341883)) (lf 2023651) (lf 116557158760532)) (node (node (lf 18144022470673) (lf 117660227125306) (lf 18144022470673) (lf 18144022470673)) (node (lf 1495254455082893324) (lf 1153018271696814102) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 2105597) (lf 639004))) (node (node (node (lf 1155205) (lf 10603839518) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 139653412798566) (lf 103915460010125) (lf 103915460010125)) (node (lf 140752254075040) (lf 846773497975144484) (lf 140752254075040) (lf 140752254075040)) (lf 3440975)) (node (node (lf 10403111059) (lf 810743594062610478) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 846766899294666764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1941733) (lf 140751985410136) (lf 1941733) (lf 1941733)) (lf 8926216220)) (node (node (lf 102265185853578) (lf 126455917625396) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551866527) (lf 5903633724897170210836) (lf 140200551866527) (lf 140200551866527)) (lf 16980549813) (lf 774706000279355420)) (node (node (lf 125906229436579) (lf 116554273030220) (lf 125906229436579) (lf 125906229436579)) (node (lf 1744981) (lf 990910675344359446) (lf 1744981) (lf 1744981)) (lf 3195157) (lf 139646433181724))) (node (node (node (lf 1106053) (lf 1144001175227154462) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 140752723329050) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707908163813707907236) (lf 8560118003799113007142) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490139)) (node (node (lf 954862087250813060) (lf 1144009971320061998) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716906541208) (lf 990896381021896716) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114718439) (lf 17181671518) (lf 17114718439) (lf 17114718439)) (lf 954857687928700972)) (node (node (lf 34636831121431) (lf 139646433067062) (lf 34636831121431) (lf 34636831121431)) (node (lf 13624713411) (lf 990883187419037716) (lf 13624713411) (lf 13624713411)) (lf 1007707) (lf 963864884028997660)) (node (node (lf 1035923583082487942) (lf 14227767374) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 52232775720983) (lf 846777895350632474) (lf 52232775720983) (lf 52232775720983)) (lf 3522847) (lf 94568603549726))) (node (node (node (lf 13624270987) (lf 9371756731943835041836) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 124809335308356) (lf 3288719405) (lf 3288719405)) (node (lf 15638257833) (lf 1153022671488221232) (lf 15638257833) (lf 15638257833)) (lf 3441003)) (node (node (lf 2214797335) (lf 9298194936729743179822) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 846761401870663694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 958547) (lf 12080685108)) (node (node (lf 88521357615255) (lf 16912449590) (lf 88521357615255) (lf 88521357615255)) (node (lf 127008023044291) (lf 5903651740395191353366) (lf 127008023044291) (lf 127008023044291)) (lf 9335178535360133824700) (lf 116553870131228)) (node (node (lf 11879653541) (lf 17046683726) (lf 11879653541) (lf 11879653541)) (node (lf 1549287205720621080) (lf 140747823890458) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3457327) (lf 810734799580200990)))) (node (node (node (node (lf 1204359) (lf 9297996769550045495326) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 138552827412566) (lf 12550758563) (lf 12550758563)) (node (lf 69825364418591) (lf 990896382364074016) (lf 69825364418591) (lf 69825364418591)) (lf 3350935)) (node (node (lf 3288473615) (lf 954857685043019820) (lf 3288473615) (lf 3288473615)) (node (lf 11363716796102272647188) (lf 6789095450437302304780) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1958059) (lf 1153025970560024632) (lf 1958059) (lf 1958059)) (lf 3359103)) (node (node (lf 1269787) (lf 1144013269854961716) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1153022669206519822) (lf 4228243487) (lf 4228243487)) (lf 1859795) (lf 14362386518)) (node (node (lf 10805821592) (lf 1135009369000984634) (lf 10805821592) (lf 10805821592)) (node (lf 12322920488879339946054) (lf 828744801116946454) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3449251) (lf 116554273030172))) (node (node (node (lf 122887) (lf 954849988461625374) (lf 122887) (lf 122887)) (node (lf 8707655931444491223180) (lf 140752723214348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1892579) (lf 990893084097576996) (lf 1892579) (lf 1892579)) (lf 3473749)) (node (node (lf 14161240211) (lf 954858784151748654) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 990888684440387596) (lf 31339772698647) (lf 31339772698647)) (node (lf 15906676909) (lf 127555966140510) (lf 15906676909) (lf 15906676909)) (lf 774706006386376734)) (node (node (lf 15944730714125) (lf 954865381221548086) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044446) (lf 5903651739295679725588) (lf 139650796044446) (lf 139650796044446)) (lf 2023543) (lf 86866519113756)) (node (node (lf 125906229502117) (lf 14362001484) (lf 125906229502117) (lf 125906229502117)) (node (lf 12544308434414017740820) (lf 6789122479731647971354) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162391) (lf 17046683676))) (node (node (node (lf 1384581) (lf 9298194927933650157598) (lf 1384581) (lf 1384581)) (node (lf 105015240155303) (lf 137999447474208) (lf 105015240155303) (lf 105015240155303)) (node (lf 57731273252903) (lf 990896382766727206) (lf 57731273252903) (lf 57731273252903)) (lf 3375461)) (node (node (lf 84023517438318590189256710) (lf 1135002771931119662) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104751532957843482) (lf 140752253452300) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 2105583) (lf 11543814188)) (node (node (lf 17044242358287) (lf 138546787237942) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 828743701605318676) (lf 1613893) (lf 1613893)) (lf 2056379) (lf 95661135872028)) (node (node (lf 3288670247) (lf 14362001486) (lf 3288670247) (lf 3288670247)) (node (lf 119311441748119) (lf 855787293628678170) (lf 119311441748119) (lf 119311441748119)) (lf 3227941) (lf 783713200205316126))) (node (node (node (lf 42333143965709) (lf 11543167020) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 17181925596) (lf 11879702697) (lf 11879702697)) (node (lf 893027) (lf 1044938479454978096) (lf 893027) (lf 893027)) (lf 3482023)) (node (node (lf 3825410069) (lf 98961147215924) (lf 3825410069) (lf 3825410069)) (node (lf 103916399665325) (lf 6789122473134578204686) (lf 103916399665325) (lf 103916399665325)) (lf 974931) (lf 116557158711350)) (node (node (lf 105014166282391) (lf 963872580610654266) (lf 105014166282391) (lf 105014166282391)) (node (lf 126458200121478) (lf 990876590483390486) (lf 126458200121478) (lf 126458200121478)) (lf 14093884496544902398014) (lf 954865381221548060)) (node (node (lf 15637815465) (lf 1035944469373599828) (lf 15637815465) (lf 15637815465)) (node (lf 119311374647448) (lf 7969786161343779700768) (lf 119311374647448) (lf 119311374647448)) (lf 3424565) (lf 98966650126366)))) (node (node (node (node (lf 1335443) (lf 86867459014686) (lf 1335443) (lf 1335443)) (node (lf 11068262641749675245580) (lf 1144039658134208602) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832836769) (lf 1153030366995988512) (lf 14832836769) (lf 14832836769)) (lf 3547567)) (node (node (lf 1204243) (lf 117659287601196) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 693631314737446924) (lf 103916265447573) (lf 103916265447573)) (node (lf 9224444023323630321834) (lf 140752253812792) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473791)) (node (node (lf 50031738740763) (lf 9371900851529957670964) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 1153025967741452302) (lf 34638576148511) (lf 34638576148511)) (lf 8389566565) (lf 15436128358)) (node (node (lf 11476983971) (lf 138550948364346) (lf 11476983971) (lf 11476983971)) (node (lf 6107586627) (lf 120958896750614) (lf 6107586627) (lf 6107586627)) (lf 3178761) (lf 1026938369496236060))) (node (node (node (lf 1171591) (lf 963857187716382750) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 140754333843470) (lf 1433647) (lf 1433647)) (node (lf 59930430971941) (lf 140752253648932) (lf 59930430971941) (lf 59930430971941)) (lf 3211609)) (node (node (lf 29139004497941) (lf 1135002771930923054) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730988573316399126) (lf 7305739392490930634764) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7449927759) (lf 140752253861950) (lf 7449927759) (lf 7449927759)) (lf 954849991481524254)) (node (node (lf 1279038238836817932) (lf 1135009369000722486) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228325409) (lf 693635712783958036) (lf 4228325409) (lf 4228325409)) (lf 7986798679) (lf 86867458637852)) (node (node (lf 1368103) (lf 1144039658134208588) (lf 1368103) (lf 1368103)) (node (lf 9003002018649834406084) (lf 7969714100451206758426) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293463) (lf 774706000950558750))) (node (node (node (lf 1812045835) (lf 783720896786710572) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904783) (lf 140748629237798) (lf 105015105904783) (lf 105015105904783)) (node (lf 128108608413863) (lf 1153030367398641702) (lf 128108608413863) (lf 128108608413863)) (lf 3539301)) (node (node (lf 118208171548823) (lf 9371900848231422787630) (lf 118208171548823) (lf 118208171548823)) (node (lf 105016045559979) (lf 5682272792713718054926) (lf 105016045559979) (lf 105016045559979)) (lf 1941681) (lf 95666437832750)) (node (node (lf 52228882915343) (lf 1144030862041055286) (lf 52228882915343) (lf 52228882915343)) (node (lf 55531042086981) (lf 103364025892884) (lf 55531042086981) (lf 55531042086981)) (lf 208915598884980) (lf 954862082686615580)) (node (node (lf 3825541157) (lf 737358) (lf 3825541157) (lf 3825541157)) (node (lf 135804116066455) (lf 990896381961420826) (lf 135804116066455) (lf 135804116066455)) (lf 3260711) (lf 7822203200455068467230))) (node (node (node (lf 94567463469188) (lf 837764094731173932) (lf 94567463469188) (lf 94567463469188)) (node (lf 3691421747) (lf 6493893502061884063756) (lf 3691421747) (lf 3691421747)) (node (lf 909387) (lf 1153025970023153712) (lf 909387) (lf 909387)) (lf 3539315)) (node (node (lf 5973155865) (lf 837768491972378676) (lf 5973155865) (lf 5973155865)) (node (lf 103916332548268) (lf 1153009475066789902) (lf 103916332548268) (lf 103916332548268)) (lf 679987) (lf 954865384510095418)) (node (node (lf 105014032031887) (lf 954865381221711930) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047159881) (lf 846764700942467094) (lf 7047159881) (lf 7047159881)) (lf 1153061709118619886) (lf 116553870311452)) (node (node (lf 3154485291) (lf 9371972926716181774420) (lf 3154485291) (lf 3154485291)) (node (lf 12765696388194831515674) (lf 7010591498306157215776) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3408183) (lf 954849988058726430))))))
set_option maxRecDepth 524288 in
private def p18985 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35de1a9834d077d35c625585608b03155426985808c2b185430f86508d17150c3454d438aa6350a250c4a1038a240a31dc6830c75128625084b1126134362a8811d1a19358e30f861489431284259886c8ccb180c306c6770cc9128630686990d1212826a4c4891a9218426a2c551064235126a7c55105060c7c169460d8c16080c2a884dd091a122c30689330b0a0c1c6a7460d8c1a080c30585511a9f0b4c14188fa8d2f1a5c30585758a9a15d427c82d29a83340c3444d0b8aa20c246a24cf98aa20c3408f8cdf05aa121c68544a18aa212842b04cdf861a3372497c5570ad2142c17648b38866353a379c26d06951a2e06982be8c8f01e41af83908c1309bc1a5459d8b4601321f3c6530c11071e1f88d70838b1a2c1f385571b0e07146bb89330b0a35e4197857f0fee248c45986f30a8a24bc47d80d303822ed463180eb003e07420e2c4bb19f2337c49889290a9e0f9c6b186891a8e16740e38647126607146a04d87899a1a2c6c28d77126536162ab832d0b0935de66f89311aee24a26c1c45f08e536062ce85e29aff351c2b94d7b826a088a6a0c54f07fa0e144854cf98d160f9c65c4cdf92521a2c1f38d7b0806337c3b2890b123a191c1c2859d0c4a195c6a08d09125a12941af839100f221b410884b919f135061f389291af6100c48e839b12160e143b2854f05f621b403c84ad1a8119c633884889afb132c2bf4d7b8d160f9c6674d798a8e15fa345cd79125116562ca868a9af3163c498858d126635de2a783e71a8e071c26189129a8f153c34b869b0b3a165434486491a8e11e42b04cdf8a9e100c485891d070a337a6bac213093d071608b8765060a046c10881c50fed35ce2c689329ae30e8c1f24d6f8aae084c19684d305da144c2c34d6d8d32191a0e3c3e7038d15e62a685789ad7130c2bc4d698996161230dc54b095609bc2b0834b0d161a3430d4d538a7a15da687c54b0d2e1a6c2ce85950d1219246874c59815e04aa1d3c0af01d507161f38557065e0bd42898d5311f6071426984cf11660e9c49741c7838e15e21d3c1c106223162164c31905910e961d283a70049354e2ab832f0b0d0f9e1f389231226101c49443e792520f9c3fb840f12250f9e1f389330a8e155c19784cb0b0d0f9e6a9891287c70f9c28883e29acf13142a6853d064e15d22adc54d0ab634b46b2c54d0a7212f42ba445b8866116a6b1c5610952242a2c0c32d0b0135860f681e7089919ae2ce866b091119b624482510cda1a342f64d5f89121a2434c866a8b3316643274d5d8952356e206854d1ab2156c344859d0c8e1a5c67b4d59881a0e1c261854d09d613bc2b98d0107f1355e34686489aab15cc680cd010c913546010812a9a9b01cc1aa80b70049352e29d84130ae518a633b86289a770e0c03c838e96cb15342ba4ad198362d9409c8ad0838b132c49981c5099a22cc19388fa8c1b0c8447d41c58916124c6a581ed03ce0714498860d099624cc6a6854b097615d42af8d2d9a7a1a5a306c51d0a3e113449641c7862a23ea0e2cd51038a1bcc11f84c903a107166aa84cb126615346a581c5116623ec18881c7125e150425d8497091606fc30689031a5a21b40ff8d3a9a5b0bec696460d8a9a15ec34d85950c1a081c6a24d559226132c4998d53881a24a2331c6830cc5352e6a58d51899a22ca6a7c36b08b5353629e88fa9a97352c264892e9a9708fc3798455039d34ee137857b1a7609426a4c6770ce1351e2a783f909de157a6a2c28305a515ce2a685729a87100c29685669a830fe41c786470d32189269fc6471a7b1a6434445ef8cee17ba69dc5ef0cee1a7a2d1c6750b4534e61a68372856700cc0f3819b03790aa6154850b0565174e02181e904ae072203fc02f045a01fa056c6870ba502ae05680ab0a3534de14282ec9a6b00c4085805a9a67117c6914d31833606ea697c43508720d92696c1e903ce08d2695c5570422127a691c0431a4534a602181eb00b5349e05480c89a4b0ccc26983369a47073401183749a43043c0cb4d1f808a016a68ec02f00fd346e24484590cda1a343304d1983ce010c0cd81cc9a2f095c68ac04303d2073a689c54b1a220ff416a864709e2158e2ce86890ac534462a5860b0c2616742cc86890c9e343e1fd83fd09de11e42b14d0d85b2342e27f83fe8b2f069c2cb4d098aa612d429585689a0f153429e83290af519e668385630d121674305867905a612142804d0788ee11ec28082d31a0b19f4341860e8c4f029c066459786be149403c8431088a19642cb85e70c4e33ac24383909a071a643054d018b2a1a6a675c4ad19d5339e2188527094e339a67fc2c3069133f614282b099f7061412d818299f310c41af85250722111403a81a50475112e21a844a99ef153426183870ae613dc1fc461d84060b5a2cdc59b0c3933d608f82da82d7034c0b54cf38ac211ec1694cf18a4612ac2ae4ce585aa13c46724cef8d3633b6346860c99d701e41124ce985020b4a673c1a70889339616b847b0ab9338e2a686470c9216742ca86890d36156c23a8572859315342bb869b0b2a19241c284ad059213ec1fc42c98a9a13140ff857509121a6c346866c858f0b2402c82c699c3153c66fc39b07f133762a7811f05ad336e13784c506320d1c2ba8cd98c32335e34c869699ab14b42b74cd380f204f21bcc35106f1) (ReplayFast.packedGroup 6 0xb840964d6b883235aa6ffc10301c5167e2d7859e9bfb06dc25b84529bf70a0416c4df9850a146a6fbc213067537d628f855c9be701b40454df1842234da6f7c0671a3937b60d682349bd71a4c6f4c5cb027935ae18d8d6a9bcf1514267857e99c7338c1fc847908fe157469685729bcb335c1fc847f0ae5378e0428b1e9bc334b42ae4ddf81860edc2ae86390d2537762ae8ddb9a820b526ecc3a3077d375e6ab83f89bab12d429585669a7b12d469e4dd383e20b326e8c0af020a038a6e7c4030785373608580c89b9301ac0454db5815603226c5cdb51909110e25284429ae312ac2ae4d5386be330a69ec52b08953436035808c99ef134c6bc4cf589a61612679c4a90ab933a669f855e99cb12d46a14cdb8952336c670cd3f0ab9336e1ce8699870a0fe2346c38707f118ee30b864a8c5f02bc071444386be110a1eac62f0c760f52343c34d06e91a161c28ce0879315441e446798a9619e2341c54b19e51a0601f8dc88cff0e14686412f8aa204ba33bc54b19c919d62a68cda8ce7103467b46718aa233d2337c55119d119a601c8d8a8cab153469e461d8aa218720d4c02b0351194e2a58d708c8b15346a942d78aa20b5a221c43108850d86016836080fb009c03e407b804e01ea06bc03901ad036e01c80da81b300e406c40d580720352062c0290189021e01b8086811300dc04441c38076070a0d5c02b03550db601e836c8aef15342bb45e58d1a17922fec6990bf9002e33a800a8c4319d431045df8cea177a311c6750cd116b633a85ac8bbb1a042ee45bb8d0216ea2d8c6810b61187e34086228c0b187c30245fb8c3e17ea2f5c61f0bd5173e30f85ce8b9b187c2e646398caa18e2315c6550c55172e32a85ca8c6b19dc33845f78d0617da30bc6830c69178630b86448bb7194c2f045d98ca617622e0c6870b81164634285908b4b1a142ed45018cfe1402244c673091116863378488809b1694026459f8b4201322c9c59f0099002e2c9800a9b970d7c2528525072201d411d81a5088919262088325023e0b5427f854d05ae121c27c84810af61a6c3468649080135ae2a68d6a85a7154416942db8aa20b6a16ac55105a90b662a882d88ac3152c2b0457b8a9a15ea1fec54f07f910062a7840087f3153c1fc43fb8a9e0fea1ffc54f07fd111621884448b2f12b42cb4dc1808a37022d3c0410b4d36261068d889ad315546b44d7d8aaa35f26c2c4d31b0935e62aa8d7899ab154c66a4d61886a358269cc0451a710e9e02083a69a97130c6a54d378aae34da698c1e71a6134ce0f68d329a4f00c469341c9808607220e5c0430395073602181cc83a3010c0e84375808a0dd21b9c04506e50dc6022837086ef01141bb4379808a0de22c1c5550b0516162aa85848aff15542bf45878aaa161a0e7c043039d06ee01981ba85eb155c17a456b8aa615aa040c02f0101068e21d81a2819b00c406640cb8062032a064c0310191023e01f808e88cf10dc23346278062189a072c04101c9039e02080e681d7010407540e9808203a2048c03f0121022e01f808a811b00fc0464083805e020a071c04101c5033e01880ce889b10d42264451886a1142232c43708c9118e21b8462837300cc0dc41bd806606f21b2c03506c90d8e01a836286cf00d41b34369806a0da2176c55705d90bbe2ab82ee85e3155c17842f38aae0bca678c54b19e1113e21a844e88a710d4229456f8aa615ba2b6c5530ad915a62a985688acf154c2b34dbf807e36fa6dcc54b1b71196625986589a5f00d469745918b22002a6e4c08b00da371e037849e8933126410c82170a360ea61d483ab004937166098c8d068631e26e1c02100320e22654cca908ae31426e0c35106e536fe037808c9b7b00fc02182689b77129c0d382209b73153c2a68a289b6f01141f14db599420d0c6134c5b963e091c62d4db396b204cc5ea4db1898a12f44774daf87460f126d6cacf16c604e460b4dab826604e454e4da996d204e456a4da797822e0c0ab8afa9b4b005400b812a8ac7152c2b14459886613042a084589b47081c6c0c3231b0111660e084589b03131434bc54b0d2d182e6c0860a9b43147c251855d8a9615722fcc5f90bd319dc2f44d9f870e338266cc31506321b6a333ccd90691196e188827f058610c426085410382196c15d84690c0a116430f86669b3b081c685455f8a96157a674c20719d12d365a68aad026e2f126cdc4c909d134f61ce840907f51a5e2ae8d3d0d2d18c633b86309b330c6418786dc9b2f10242b94a9995322a9c09b8bb8953304cc09c8a988ac7158c3054c4b8d2a166c1a346658cca312a682c2031a151966017803304ea083411b45e78cb21a0c2f34c4b84fe0b0c15d4c299a0a140232dc033006a30a462784411895186668186188c7b19dc32d45b78c7a1a142db4d958c1a193233dc68d0cf614022d7c6870b5d362e05080d68b4f041c07140ad815a169a505c69d0c031a0c300467d8d0619f428046418d0219022e8c5d10b531a142d449e193c2362c50549e18812104c4f04d93861e0c5449f4d918d0e169a6c7c11100b5363667685fe8b4701342d186428baf1a042eb464f8226016a097c53b08120e741fd864f0caa184c35082d7090215ea096c12f003204b26c5c40d13b1362613a8d87899a09aa1e4c2d70c2a10020d4c1dd03510f061e085090791)) (q (ReplayFast.packedGroup 6 0xffa1f6c541062211640e0866487bf1aa4355805a86eb124c21a843909d229ec1158a5b08820d94538436784f207e4274435392520b0c4b442cb8d3633b416a42b38a4e110414942a794b229a41a18a62839b09d419a41a184ea13a2071c6511ac60b52025c5891af901262998e26800300e40008aea8007168c1f54001800210f401d8b09147628fc01e8b2301c6118400180b308be2cb422a804b009211ac3118643054e0d4c0734001800200ec58482cb162e28ec51f803d1646038c230800301660acc58186f11dce0a440648adc800700f4591803b1612038c22f8b2d0002000c29882cb05662c5c1b38b0281c700ec584803d164628fc51d80e3039a007c0d0837507ba348c073437580762c240718d1916060004001853105962c5c1b3847316590d9e298871d16421bc41de829115b909f60838e9e81c700ec5848d19160600ec58481eb162e016400086f105222b74023c0a701910006001803b161200f459180d1147e28ec29a800107ba09f40d08285008e074467b86fd0e0a1ca4390853d06420afc5058d64808f00f459180011bce28ec51f80030a6a0f742e98aff01c62c7c37e83150e510006001828f075e00040238367018e0d4c56e863f0b5e03121b3c0030a6a00ec584803d164628fc51d837486a7000c1d780470096041c1f78b24854f000c1d7803d1646011c02583cb07b20fb4592400386a600f459183df07b22c941538add00062c841a683610a660fda001c2a715ba00f459183df07b22c941e5803b16120ecc1b386e9000610f41598b0305220b2c58b436787660f2c000804700960a3c06285b50bc20faa153c03d16460d4c01d8b090c4e0a9c2998b0306c22c8438e8b2d03da360a1b0c34d06cd000e001804700960fac1b086210c850f7e1ef8b25007a2c8c22480e702022b7438983b3164211461a6836288930d4c01080a715ba0fdc299836716420ecc38943f786a600ec58482cb162e1c4c37883b305222c84581844906cd0f7e08383f686eb039c01080b308c20dd2071c10302ee03a407180b107b90d4e1a98aff020600ec584803d1646010451f8a3b08a2118405980e302ee2c7c1ef86a500b5114601e8b23147e28ec228802101620f741ba4451820600ec584803d164628fc51d80e701c60f740bb81a1163e07341efc1e903d62c3c19e8b1686a700ec584803d164628fc51d85d307ba114423080b306a6146a1eec3dd07be146a2e9c03b16121a1c0d085d31d0a2c5a2e9c343067e2c3c2e98b1e8d0f07a40f58b0f06862c5a228c03b161200f45918687164234646998b0308a22cb438ec4410e39348e02c8d229dd3029c08080e69dcf04040828add05222c5a772c19b03710bb6145821705d93b8e22981f308953b860868d269dbf2b2c61d821d18e93b7626f84d9093d3b6e21b85491c913b6625882f91c7d39261d18e489c27069c7094ce38a76338a76bcd3f07fd3b5608280e89b2f14ec6cb4ed3823e2dea768cd630d462d92767c5890ad13b3618a8b649d9707bc13d4ec996ca12041694ec7899635e2762c66b0bc5384e747827f1c25186630c83469d87080c1694757862a1d5a760c51305553a0e1428cfd0556042c0654cd188ae3342713c4b71c4d037600f801901ba3a0a75fc0ab1d6d02ce05980b10a353af603180809d7705c40cb4eb98516085c1794eb78212032a75ac4b708990b2e08281eb0595136e26d84d5093d3ace29984529d630c2c18889409d5f0f3c420400981aa00240e14ead8a0614441e14eab89a60cc42c24ea9815e169a753c1df005600e4078859c9d4b0f9c1624ea3803a0202223c44706c916c62d885aa816b02d428d4ea183ce072274fc3d901cd3a7605480ca9d3701940404e9980e204aa74bc063011915d62a88e950c6a184434f85749d2b13d427e8e9396ca33be67782d29d2307c40dd4e8f84fe0b0c1494e8d88ea2d92745c4f905a53a2603080889d0f042c158404d8bb20132742c10505993a0e1d483e49bbf148c6ef4e818a2614641f24e7f850a39ee1798df705dd394e1088e7b1ca539f608680ce9cf7142c1794e7980f2050273bcd2d0abd39d608180e89ce701940954e718bfa17d2737c06b025539b62fb82949cd714bc17c82850ad212441794e698a52399e161827f1ccb030c14a4e5586263952731c2f5051a03aa730c32d0426160428982f49cbf129471a4e5d85020b521a9c3530759396e1c283909cb3030c1db4e579ada171272ac0d30a860af2729c4b905f615a2728c4a90ac10af6161827f0579393e24b82f49c9b081c1e44e4b80f204fa14cc1a50531392629a851a9c8f01e41c84e4586521912721c48705b53906290855e9c7f14bc2b44e3d841a08e271dc20d093d38e61cd83fa9c6f134c19685869c6b0d7c2224e33823a3442707c5830b0a144c7074e31886e152428d4e2f8a66112a716c48307f104be08e812e9c5704040714e29850a0bca713c1b7089938960e082509a0f14f432585990cfa1a8423e8d069c4715242324e21850a0bba687cd0f0aed387e10c82f09c3b148c2af4d4f8406353a345c2830d15386e30a83fc9c330a0c16a4d119a220b5270bc10701d138562e786509c2717ec2804e1183d6073a707c49705d938361e183c10a620d92705c3f11c130e8c1e14e07821e0b32663c3d1198d381614282ac9c07303c60c8bc31c03) (q (ReplayFast.packedGroup 6 0x19e27a1c11f02321eba7a0c4251961399e73387ae9e7f0bd417882850609233e79685210aba1a442f481fd1e06233a79ec8790622219279dc77506221d62467c94f0622233a71ac96b0622239a554c1371551287e71a8a1e9ccf24ac733896a9e730a147424f378d12157a31ac4c70c6919e62a186789e6b04747854cf99a0635b467c45df8386177c2de4f33881e367a798c385071d0c2e1858c7c8277064408d813a9e5f0cf41a18c169e5b16342c78a3292e704744b94f2b867e04ea783cc01058e3c1c5aa811708aa03341fb8ed09e53047c77186151cb925ce79189729e4f047416b430b867e2fe216bc30b040e0b5a610c3b318413c961018f0300f218741a0813c9e470c2470c4f218616081c08e8f151e3f185416b4f1d897e19aa08ac3f302293c6e6b68ee29e330ffc78bc48705ad019603281309e2b04747714c118686304205ac0b502613c4e2f482229e233b8c72b813e8c1f183c1ff84830cf93c1e5e8837516a9174e0db8f07003a174a427c11d109d3c3e1ba85b503090ede09b83b6899f133c2a284649e1b154432586510cfa358c24282da9e170e6c1c383fe9e1300cc017823299bb046408f87ac94d30e6c08f838514d23372759c3631d653c1e1b18b209e0b054c5ff4f0380f212b41114f0180b209ea0b6c191010a103c0b64eff96ba2b2409c8c0c9dfb12bc7594efb895a18d277cc1f504f52be657c8b7f02ca303a77bc34f07113bd62028c909de72bec5c18165184530166028ba102a62b92602c151029a2c6a53dca7b180a2df40b28af694f729ec5cb815315c53bc65db8c0502b62df2777c211050a0bdc1794df185ee37c2776c38708013bae49882c312dd3b9e5a88bcb026e2ada772c4330a8207045224ee387363b0a768cbd1180604d45604dcb8c7a18a46e54ec3870a0ffa760c66f01013ae674787748477174c032823a8adf15bc17941af835e00920dcc3630371354600e8d509d430d3c1b14e9f865638f274bcbd1180604cc5aa4c6996aa2f4409b8ac0980324cc161897086df01141b7802481cb041c0724bf798020cf419f8bf6980331a41a08c009d2b0e6c1ff4e93944e27bc2038a189d230b341574e8d80b207ac06582ae8373114c77181b89d0f14ec4fa4e8584260cac17a467f863610442bb4489870a122431a8d630c9a19fa6ebcd97073a1024301cdd70d350aee14282bb015233f474882ac85770a1474181bb00b207c406582ac84a30aec12885ef0c0537b62818ec0841f083c6f64e5392be0c7c41e4e3f9c7e0c3c184895e9c7f263418a89369c7b084c69b4e2f814e0392715c53d19ae340c5b284811a15389e25386089af73a342ae460984de35ec3044dfd8066015c0188055059a0aa22d7c5af055508d610882349bf3351475c4de184de07fc6dd4d41840e36846a08d0a9b1b15743448d03061e14f468584811a65298e344848114c5360e10684b3093d351600d801f02552abe03c8aae925f12e4108892e9a6737845b24d3185023b0a05bc0f1016d341e2a68d068933155c24c4b038a7a2c0a03dc13500f5037602a80dc9a47029c7154d1f88fa3a5256ec28315b902b607780ac86cf12cc1b34a4f820e293a5c8c2fb1ca519a607686688e43163c390406380c63472592c1091d39000601b8000964314cc6fe4b15806634c2581c3211da2351256ec20306420b4a53dc14d02a22c52534c6130b320ffa30cc30b0c32089a532c2751c79298e68182d285fb0bf471f446388a2118a52dc40d07f929661ce83c894a711d423d8e928c9f07d43274a4f87b6039a522c67b0bfe0aea521c1b91c5e06ea131c21504c6371a51fc343172107de0fb805a80e301cc038849e947714c43894a3780e60e22506c19b1d41282e2548845870a0e3215fc283057e363416948338aae37e221cc439086e145c287837307c11cfe39f88451066101c427473f8e7e276c2078a0c8e7f105420589e28e731554269857f0a1e127a394c109032d1c862588d4289e713d427984888adf12442b7471d80ca3472389c4af08991c16257844e87cf00841b840b7858a0f9c06a40b5816e02d22eac093156916760cc81c2847b16742ea8192846708cc248823c8c4f044431346fd895e112a378c1f900b50f9e1f385be8dd33a5c195846a8d5707cc68f46a9801e005c02d46a5801a005402d40ab8156032a343c29f1b9919be0338069093d19960f38ee48c8705fc6e4456b880614b42b5463f8e721cfc20687468c4f00bc02d4227861619ba10fc21f08f6089a311c01d011d18860fc81f1089909560368255011d17860308086837b14bc29581bc8ba7020411d45b7806600bc11d45b58202029c06545af858e3a1c166404d809a06aa153c4b90a0e0a9c2c785688b4707d4166456587ee032a235c063011d01ee04c805f00f51186314838e854f0bf416384b90a0e0a9c21684230acd117e0818177032d115608480ce88930b5409d85cb0c2510d606b85b707d50a9e153845514d10dd605480cc854f112422f82a7092610d425c858f09d20dd4521822d0f6204e451b445f889203ec2c782fd008e12e410d8d43148a033400c80a90102293c51b80ad826a02b2023c101008d02b604c805f028a01ee03d80ad03250a9e2c78435086e11cc0fb82a68893112452c44558aca2992224c56514a50dd625c837487ef006404043ef890e) (ReplayFast.packedGroup 6 0x235474281171b421a246b68e95139d27f629783490a3a277c261855f0d12335c51589fd16c90d267a68a270a5e14d47a68a030a66128c28e87b70aba0d244e248eb9e9a14cc29784a30a6a14747808a03144e23ac2ae45778af215dc2408e8a9e0314bc2998da10d12335c6b684a30a3a36344b4867312a9270e78080e88907150c241452f8a5e270c5198f4d8a0635f62c68d7c9e073c0c3244f378b3238e24e1c52f0a6a14cc5128a0113863cdc20689ec9e6f0e14252835f0d0a1934733c629071928ae18a896893fb14f44b4499b9ace255233cc53d12dd14ce299896d0cf214d429989fd0a06266c7cb86891ada15c41508f9513ca21447998a1c933714cc515851d145a3cdc29e83150a66335c5b284c313c919e651585330a3a266c33c8a2d11d314f47a646798a6628ac28e899b0a6a27f43d88309050639046ed86790d1204645078d0310a2367473388e89f2f28ac28e855e945714cc2978a2a8ae7130c206857282db0c5c0b64f95865e160a7c9c12d17d93e46595814d17693e3e2048cda9baf0e1c2618dd69f1b12c42b34ecd99ae177629e8ecc801316ec2ee80088ccb08b438e422b84561992693c1091a4d3e2e14682f49f130d0464b459f81f2028c2cf45b38b66031266ac4b919a93e1e19d8d368d1b0e74203868c9f0b0df45054d758aae35d206ec05101b93d9629d8f649cbf149472f4f838a8e160a71dc5531c75110e2928442925f0bec4974da99b52308a442c88505fa2422242c5030095118e2a2846287df0e6c1f742d98c96194433e8d63090a0b62692c5471a49158e25585629a4b15fc69285829f03067c0e84f7f84ae3d1a2c3c4b50b0d113e236844e9efb163476343ef863e0fba6edcddb0abd3dee3aa82fd0ecd3de645182fd125533562018cd4869b0d341b24e4399da355c72141a1896613340d0443581e610d2721ce430801347e7b3840d1a3d3dde02080df00b50bf625c82fc9eeb0834266827504cd3dce6b186a30c2616641ce84090af611fc2004f71899a09a27b7c3a307e20f8c1f285030a9234e41e24f6d87e210ba2cfc59f01893dae08e8e189c8f0e142568e469ed304747614f67898610342bd4f658986104c2bd4f53898a3d4a7a6c28306423d326f4c48f092a13a2268cde90c2511962a484d108c93d4e26188d69e1b084413d41af895e14cc0d74d7b94a634ca23bc39b08ed34b608d8bec8c1f34b46d043ef8506153c08f8f0d0c1e0fba058c0b101d5353e25984e88ac7158c6a74c29899230a2241c40b090511de6bd847708fa34ca233c36f08cd3a0e14282b101523a0a736ce6d0d1d3bee2068f5288c712c42958462985312bc7b243ef87de0b6a338c55104060e0c77d41cf83da073a241c31f050615441cd811f1e1a10042438483185219c26bdc54b0cf619f434d868f1af53c3618f8283023e3c32680c6551a02365a31dc07102610e4e03c835f094e18a41c943b5876a18ec1fc4f6588da13a231ac3870c693d8e25982369ec312cc11c4f1d88663c726c0c203095636026cfcce11b3d3d7e295844c8aeb12b418782030ae93d765fb8c8e835f161c0d74e2583fe09bc712457589860e0c2ba4f5b89563632717c1011c5d3b2618c8ec89eb30ecc78844638992118a336c433098207043364d559aaa1a12231c46d08c6112a794c30d1e510d261af83489eaf0da47aacb6b199a0ecc6614f538aee34047a8c40d1b3d3d3e5f6813316d538b66ab8e2c8a0315342804f4d94a63632783c55119da3c1a764c4c516c9347e680868c8a03347c280867d1ac61a747644d1f890a347a7a5c189030a01ac0474e77898a0c6473b8b649aeb13346ba407d895634ca02ec05d012601f26c1c4cd1b053d1e0f4827a9e7b064408d8bc49e7730945b5813915ad3cb60c8811917893c4e173849e9e0f0b4c33d4f038c2a38e277ac11f1dc502d603880b49d67193432885e90b9a358c7924e3b89720a9c71d4e678a8e0cc272dc52b096a114a534c203061a29a22c3c0350066114a0d7c1af1d650cc626983310b0d33ae7928878943f12ac6b8826f03fe3c4c34842a18b1a289c796858d054214842af88eb8d1235b47a38e95023a1eda467c55f0bf61a52304c4cd0675174e0ff826f1e050ede3378d1c86931a246b68ee307361a3c30b86910c520eda150cf2d0b1a14842ac83af06920a841638c01080a321c2af8301060a1a3c10885f71cce27143448d6d18020b1c18383af1dc6045c17a828d019a2d543db80c312650a862c689c51e5a16341d78559080a0d24513858d054226821dbc3b71cb50a8679685210abe1a246b68ee3022e12a434885e90c520c1c2c68559050a37c479f82ef03fa124410c82131a3a3cf479d88cf00f209bc675833d1cb62b040d2835706be0a8422988ea86933cb42c685210ab20ebc2e982c71802101477a8c870abe0c04170869517a2166c1a487b702663c1a2e9cf2d0b1a26844e282850a42157c3448d6d0d2218f41d78559080a12a42e98a1f144e12a4290855f0d2a166c3448d6d0d2217a477187b70236216c74288ab11e607fc3044a1f822e1c7477187af114601e456482e1159d174e1d784b304223bbc17b823b0ba6045c0d28ee3143d19e614185210cf13d1e68184871a163d1c4a74f49873604741ff4f47890e0e14685896a9e8b046479142d3890a13f416946798732)))) (q (q (ReplayFast.packedGroup 6 0xbec381867d098a081c58186fa801f047436f400d8762003428c8710801b0034018870900fa003c36c86c90dc2069c03e86c90ab200bc01986a7060a2aba007c031001e1b4c6d0868919ae359c365400f801a0ec4007844f19e21a2466b8d670df1003e0ff84c50e12153402a80571b42357c348863d001e01e41c58ce707bd003e6d0868919ae359c34885e90e1207fc2548225034e1b92006c03100fa0034160800f08ee1b22007c0310e12003416084a9098a003c369870103fe11f2007c0310e12003416084a90a3e003c6d186cc801f147c6c08da10d12335c6b386f4801b013c007800d002614640d742c18cfa0a146cf82c10e12156c36986b10cea01e42758a1e8ab70c6426282851b3e0b042ab870909520ec428f855b189634cc137853b0d9e1b5476d86d0806300c401986590692191c17b8cfc8c8f196401a8b210e1212a403e86470dba1c0426283190a3e34cc29e86f48c8f00d45908709095201f46cc86470dc23e7436d465987621a2c33e84c50cb21c242548d330d2f14f437d468b8a3e148c227467d80fa1b8a32cc07d19b1191e103868a88fb0c8c34b44778dc21b7436d851f1eb5113e37385190dd90f1e25783c687630ec437d43c7806600d422743b187620f1c37582c304fe233c35743c7862a14f4290807d08ee09fc73b86d8876314f4290807d0762160473b86dc87631484474439399ae17d21a3c4ad0c8d039e28f8cda80fb039c1c983c70e22148432c86d71ae21a542cd868f0bee12ac2a6805500ae1bec166853d1b1a0c54381807d0b0211f437786ff04fe0a541a3867d04da0ec4386439387261c2237bc5870e350e4e39185870e363ecc37b835f00ae01541668033006a0e4c37f86ef034e30d21c9c6fb0dee16043818d050d660e4c308470d805e00cc01a8c35157a087463346f7878e1c42362cf9b0d09188e2618d54878f1c2407383c708061c643918d5d0e150f1e1e386230e421c8a311c7090c461c5c073851f1f1e1c622c0c2851ad50f1e28c871a81cf039c1e387268a3300cc01a853108a50f1e28c86c5006200d475583310a0614442c083c688a712bc2294563860637f228cc6f70ac6050c28c870c9513057c0ab8b848e1f2bf40ad8ae08e1b37f432c83028def100c37b45638dee050c28c87030dde1bec20187230a46158c7d946ff8dde0b0c37d46f7878e134c2bf8031006a109c1e046bd980a2be228cc5191c6e0f1e01880350a0614441e34581883a0f1228cc32d006200d435e850b0b0214641e245818a2610742c046bd8426003c006812b05e9038e07183fa8a4b2d245548bc0890730746108b4881cf039c39343ef95122d1c09a8b3a81cf35bc073800f001a04c2073cd6f0b1a0fbc37f86f700aa003c67b8eab01ce1c3435e80d31da61c3a1f7c7030df633dc75587170d8a150c24187230a420fbc38c44838b0e1c6c38c852509053ece32c86d69adf1c9c1968cf50b12196471b8d6f0a2635ac182466b886219ac2f18dba9a6b0d7c6734623806200d41f883c08b0f14ac2c345e18c460dca0aec15d0bc134be2a985570601177e116830481ab177c06a4a7187a2000a537c1f91a69190e08881968ab7128c28f855a8c0f34bc537842114e1169605280d684b7096c32142c58b4a181c16241c383b20adc0e14fb182f2065a7d7c01901193d0e1708300909f3d0c42787469f5b0a7c1634fab84d20cea7d4c05704f53e9e1ab83c49f3f0e1c7cf4fa5885a13a27d1c103032d312e6258da09cdb03e40014dcf83de06ea65dc3a307e214b46e746ab8922125c27445ed876632ea2f2c5e50bd915766418cbf068230921f3ce6d0ab90f6601986aa84fb09f41ec83e69ccb1a2466b83151ac9233e29188cf1cc93e860408083096619ba7b9c1c1116619846768d9c89a301e4268861c9b2b3654459460b844e182c6f04f5f818604ea522c27f0a520b0c522468b898a1a5a2bdc5291cc90c7e18f868a8903022c6e48e1e85b710241ce8f731c860b6c34d84810af53bb61ce8eec9e2f11b47af48b38a7e22ca200c30f081214ec1ce811d08023dcc78b4dfb823a37ea7cfc40f07f9357e21884a31abe3682798c4a91e613e7628f8d8c99df0c3c34bc6971f3a13c46774f9d96ca13ac34b4df5894a37d27cdc5990d4219446b18577861e15da7ccc349141a07240f582aa9f2f19bc03f4f958d3616543294e57870a395a6f5cdeb19e13d1e1a482b1055a07c47034e9183fe09bc3364e8d9ada335c1fe83fb08fe13dc2bd4e5787fa395c66948b3897e22ca671c39d0812338a52dc38714b535ee29480c3052d298e27f84f709de0c3c5298d7b14c615726f2c18500d606226cfc349006600c41574d6b8692015c019803100aa3a426adc1e71d190a861508de698a325fc346898694cb13fc2004a2b896629924fec2591e8d063e0b88d0c80ef063c03b813c91d70644669460f8c1e2d92322cd6d1bc914d618a86448a6731cc58c824718a114be0968e9b042208e2190c8bd064223221a4c5330a5e183c4fe852f069223ac29984a30a6a356c4c1453593fa0d24515852f0a66128c29a851d1e0235ac4178e4512a935ae6b58d9f10753c062088e8b881a20ba515c9fd069228ac18c84c51ace15e42068954945727f429783490a66128c5158d5b12a928ae4fe83490a7a0c547b38b6508fe14bc29985350a16) (ReplayFast.packedGroup 6 0xbbc36f42a98cd60aa238cc2e106051c5e643833d18e51c461278c42800b0adc002470f821a3a72157c287055d1c363578b768e1736ac59e813515151c2654b813916711c1654a813916691c0e1a18ab88d9f07bc36747019706305c0ac8bc0844b08940e541c3854a08da07bc0f7191503b60e180ec8dff0b0c4aa46fb95b604e454246f98a623ad2269c4d304d100f601e803b006e2c12076c0ed165e03c45a246f782a62b7a378c145029e05445f041e9972e052c5b841c381ea1bc207bcc1118ed010e02181e900b503b607b80f501da2df20ccc19903851bd60f781f505511bb63768af501262a8a378c0fb01de2cc2377c1ef03ea0aba376c099012a29fa302c6050ca1055e5cc8bd502ae2c5a375c2151b8e09a2373c04500b51b962a48d188dc7025c04d8a7c81e700e407941e38302348a0edc1db18d6077461b41db83be078461941d78dc6076c0f181d7189d076e3718c4103b631b2371c1d903ca078462246e184b207a40e446df9c3e009236ec74500f21f3a1f7ca9907dd001612380048db704d40998a8e8d9b1b64366814502962ba236cc6d90d9a1c3a36ccaed16de05945e14331850a1b6c3b486d90a260c4418a875906621df236dc3090ee51b6636c830d06121cca36cc2850e6a0c4c3b446d78a5239621c5c10f07151b561ce840b07f51b4e0548e728da3162417e46cf807e016a322c37f01fa000a004c6450d120022200cf9b08011b360a38a888d9728442cb89b88bcf069c6dd85e71cbd0b6e08e82da8d93102434246b3982e2d8c0998bde8bdb17b45b146b180420d92357c0d11b4e05140a68af08d53213c40c41ed808607b402d46a796da04cc61346a5873a0e6c44a463f8c7e104420c878c8d2f1024206878a8d17110445241af923e226c0d7898c8d07047452d467d8d4a1aa4098467b96f205345794013840612b4009467584be36fc24f456f86920a1417c856e8cd70a1c0dd431f85060c7c08f8e430bfd196e2c78ed88be7104418d8f5f02363a342e245f1862609fc2a7839d01a619ec2ff82bc85df0a3409282ee8bd702a409545d7862a14f4141844f14a61a242b045a9840633ba15fc2bf07a6116a0d4cb1503523462236c1f303f20aba0d4c46d0df9001e04b85f30be2175c2d481a9000e021a2bdc36306ca14c41e144f7862a199c29a44f388220fea275c1ff070a174c25685eb09e5138e2bd80c31e55035627584f709c500262b0855f08ea13ac6bf400583ae00242d58087000a001c06a4659865e383a327c1ef0555191e08e861c89ff13fc16a463d9e3e3c2a31ac3851dae33ca29fc11d05af0b5c6b1802f0d2a14fa30ccca9196513c61878b650d3633b42ca855f09e21a0a305c32f1ad1182618a8d1e8b6f0c547b2459d805600b429384448b0f158469f868c8b0312dc10882f71dde06dc11d453f89de157a1eac53f06d612fc2038387073a0f541cb400d801a3dda233c00d08cd0dbe006836e8ac7003432741f7801a07da1d4c00d0751126600684988ab700346a64521801a363a1d2c00d07490c9e0068d28804b0034012405b801a016a079c0f314e10c8e265860886430c8419383231279146606f818889c733a41fd41bd837a15a2267c11d1a250b6e29d82da894f0d246ad42a18ae20a820eac1d50b3912261a48e0488fb0d2441942ab86920aaa158c34905610ab61a482ac85770d2415d447786923a0a237c54f0c6905b608d816c86173cbc185444f862a38aa1f6c3091ed508ae152822a87bf2ecc0ab8b28878f051c573406384ea018a172c303060a0b94157c349055d0ec62378d9a87170034378419382a6064a160cdc11db9089e2ab82851db50896125824718ad072e5868b07048a2c720d7c2d113fe069c0d785f51a0638fc69841af93fe149c747895e80fb2d8409c8acc80af0074010813080ab015460d833d180d01561a18f88806b025c04d8a8480670d2414482b0806303cc06b402f8c26358c2cc869507fe11e42b040119ed61854761400f8a42338474a400d80fa0034007802f0dc1003e008807d001a1b7436d828300620b04251851f1bba003c3534031802201f400686dd06121b6a006c00d00221c0a006c031006a0034590871b0582350437d4031802200340188562805f00cc01a8efd001900462c0800d8dde00343938033006a00bc382805700aa0b3c01781af0e3e004403e81cb0dc61c6c32d86fa805f015c02a82cf058211a4112871b0dfe00ba112c07d0dc60f1c38f83ed0df500be03e86e3005e00cc02b843d044a11cc36b84b31b421a2468182270e06084411b84e31bcd0b060188722844b01f4019821b04de069c7d48c2c835f01f400880570392133a027c1c1116500c62c3871b00fa1b8c006807d002200d402b87270e321c847be87090e221c5c1af804b0a8a072c38f86fb03821c2c2038c5c8027153c244400d806219f4009831903fe003434b8ec90d3e1a6c35185e919da166c39185870e361bbc6fe82f90d661c0c713861c8063004c10d807d1f5219f4137831903fe1314006854d006600c429c87230aa6161c258871b0e3e129c30581a7086e13243358703185e30c41c082df093d00c633e8013001a3b2434f85e91bc21bdc3914013801a004c39184b100621b5c2db82110e0500c636b80131e1237f4377826d0cfa004c6fe86ff0c31004e00687230dae)) (q (ReplayFast.packedGroup 6 0x1a6c6ab8ced0e120b4c2788671135d04be187812f13bd19564428add129115461cd8aa485b712c42c7856685970b2c50189ef144e047479a864b0ca217dc2e68d6309c61bb2165c2cb13ae0b6c504811d1e6a248c29fc6511ac6173432585f709c50b6e261866085b30a0429482d8859714ec16d82cb073224a4552853e8597243c48d84c305950b6e14082db0a5215444ef853b061e19547b245518a7604742a842db85020b6c4fc453f8a7e2442376c3ed11f9198616589f28cab195434d46318e4200ba165c11d070e103416544f589ea28244db8013113d14fe187812e89f710c46a444f192360bf444b44ed9126174c4d544cf89da13ea1cbc11d072d116e6098acd026a2f721e4c5b50db50b6e18782da872f0c2400842d78612047456f40098a7610241ce8008805f00bc2c68d7d1d5635a46f3853705ae0e5c4c88985119624fc4ce84bf06d6070422d8af50cc10e5e50b83070dda23944f68f7312dd0b5e2c68eab05ae263c504853f11c10b5e2c68d69060e35f429b8de71d5613c416b899d13060e1c3468407097e0dac3268631072d0b5e1ce811d05ae0e1c20384cf08f60f2216bc11d05ae0a0c15f8d1085af0b5c45a44f1932a277c200c8e312d23dcc51042bf92aa23544f48d9d040e13040e082be805f00bc2008973143510065128401132226141ce8609127d1006512811d13c210044ec84c3070e0b2e7cd8a65059510064f08400805f00bc4d0899511de10246eb87a5126900be278898114320e7408e802f1e4625c24c0ca2709e313c433bc11d14c60c3c01786771a7e13fa278c9df09e2282227ecda1143913ee27d84f509fa0b641ff48ef948e2602278c53b09e1239645f88e511ae2bcc1f646ed93d61bb451188ef073a04742038e4c95fb1a3457cc1c11b29268e6558ca7079e2e6a4b9c9f1134628a457686511ac625ca57acd570d1a265a278c4c309e12bce30a8aed880e1c22473cd9d11cd2bae18885e495d30c4426085e486a30d4451b4ae1879e0f345d54a99823a13fe27f8f188bcb174c2f28e248cab0e6454c4551873a195416cc55105b11c2608e8eec8c230e747b442bf8c22183415f428b8e120a2a56fc39d00212b6e1098f0c953314a454c4ad99cfa0c0453e471196c21c446094ad584fe0b0c77244eb8032020450842c989d60b22271c28109c63972165c30f059615e2552c30f1a3d1a9e3538bee8c0f181c607428b968a2a9409b8bb68347085c14581a2800b025c0024ac797ae2d6c09b8ac6959f14b42b44ab995722d4c09b8bce95532ee40ad8b7e82932aa40a48c188c0f32241a18c748a2f05845dd816716dd141e28385171f4e181a55ec2c3100d06ce1a681b30dcd2ad6238805a955305245544aaf9eba2fdc60a834318f52aae63a8b1b048e314a0a4c1490de22de40aa8b7482c3056c0b08b808dbf302436f8bfc8e071c0c55a4149829205145d345d18ba23a22554cbc302b22e12550c511077d067e0f5819e953f12441344a9985023c1a54bc81110260d7c40645a9895616a2380c4d70e012a3e5b68ad90272309a52aca4b146b295409a8a348e0b1c145c14a8d97de2b6409b8b6c8df71bec57d4a8b96c62f7c09b8ace8ccf0c643338ec895132a245a58aab026e2f0a544ca89167e04d45464a89827204cc54f470189ba127a0a7c7011512053c0a28bde95132ddc0a48ba4876b0e6c1da4a8799923344630463d823a18f2536c27700b509e613c805a94af0cbc7c14a51825a3cb2304c53d0c1129360c482e1030524ee18a893a948f35642af86891ada335c33944f7858613da3d2cd470a691bde0418ad68d9b1b345ac414d9de61e945d8814d164d091662d824504962c2236cc16702d22baa366c139158919ee36686d90cf6054437b47af8f5e295c523816114a11a0634089ff93fe3e420c9c09503250a1e70882868d9b045c3664a4989623c5a2cfc0290b3d0f9e29183e694830c4474844678a92119a3d7c7af0296055452447af94da052452646f994821be452a47a582a2054c57347938c2a1872371c2e10669015602a86e318fd0c861908eb1064223ca34bc7930d2e1e34209879c8f271e943d784070f2529fe7498a7f081a10244eb4a7f93be104c50446f98266292a0d9c1b30df109ce139805a94fb2d74606813317b129c65f58b690266308a529cad517d604d46114287941a074414382aa943f2b6c542813715e120ce50f8833029605445bb4a1f97822e0c0ad8c22919f233c5e28b8702b6309a467c8cf028a052c5da4a11984a2b5c09a8bec87ef0fdc75b473982e63712129ccf504a61ce24ffc15302a22baa386ce9b03051a065c38c2702ca2bfa2c2c6750d01160e2c2858280fb01f460941138e1a044c156470d855a374c15846db969a1b6c3868b408b0b16142898e4e8ddb27ac1c38a22813b027437649b981ea03ec5ac48cf96f605445f747098e1204d40998a8691672fb45b5813715ad067e0cf81c88e2304cc5ee46e397f60cfc637409d813a1b8a386c13915410f7e1ef8bec8e17020c1f746af845a020a292c70b0a490f1e38686af078e369a112cb6b184a04cc5f641cb844a072c3888c7c912b3cfc181483397d605145d8400581e20012393cc0d159204d45ec47239bca04c40c2471b8e362fe238fc219011d1c6e55b813916a11b7e19e8bf485530aa4156466b85da) (q (ReplayFast.packedGroup 6 0x147a0e3c047097e29342878549049e0dd477081c707c637046c1424f808e12fc2898e85008e093c0e381828bc300bc209842f07e22b622dbce9b1dfd15e66d98c068aeb104c6e244c986ea011c67d824f808e0a3473e824f019d071e1f881c7049f0f8c2a485e0816b12c42a98549099202d2122c24518fe311c1278b0e87630ec40e444fd896608bc04081fb003a135455a836509f90ec61d881d0800b2ecc6308c9f19060014594454190ca21e40e088a680c7060c031846a882710b420944f784223d82209c5750a821084209802f09ee36a416384ed070d13de02383751dc211e61f184f71aee11e22bace9b0a8114ee163853b1961154627b8e088a8310b416384210826150402384f189e229c22a0c2c70842104c0c18ebd14a613b476844f589ea2f4229dc4ed190d14d628685491b820dcc24f801d04be023a21dcf8103a210ec380451f851613b45444433886613b455c4507996e30ec6528edf0d1513f628383c50a0a19ba229c3e308a60f921d5c5571e250a360238375030502e61d5828d017113de281850907c910c6564843117b113d65bb8af1179600145e443fb87f62472278ce9709db0d4c267840d1801133e37f8912805700a40158b428983038403244bf838e033a23cc1c708a715241b9443796662dcc09b8a9288273df401740dd81860fea05ac4370169033e06780cd1cfa0372017c413005e182c00843d1995a0f445d0443397b62d7c09b8aca886304dc5ae4413805e162c004440196b22f5409b8ac487f70b0c4ae43f98586258a128c541098209421e6cab509d10b6616c88a2876b11544594393879a0f4c5ce41339332239c4b5402f80121c8400483b507263754008802f07f20fec200813305b6147422989d70736153429d89e5122610c47098954826710046ea82db0a3a104c2068dd70265104e743854d121e27244e6839d0862384c4a844018866223a1fdcdd5114227e44948a1d0b2e26ea1fcc01100120ed41c98dd5005e289c1fd88ab140610041fc43fb93ce245c4d588930b2e27421c9c00908060fec209839308a7375c2294133923204cc4ac445393ea0e6c30489628867375c44f439393f22824494839312d1104e1fd8a2714062864200c68d0c9617dc4998e6912e10fee4f789df139e275c4d486c90c9617dc4898e6912a90e4e73483930b6d0fe63658926876b163c004439997f22f2c09a8ab6870f2d546018139158100be17d8cd50b1e24bc5c88173005d0d2e29282e11b590c766dc88ad145228c44e388f5070a0afe256843303fe130415f42d980f226f2169c319062a22ea128c1c1062209fc1618250801300440048299865e0a562c68d6884470c442608e2481c722ac47985d31389002600880e3052a002451982990446375c50b422393c20a144ec889104463a1408b89d9073a27841fd85990d4214d44ab4223873a3d4c46b8d97063207fc137869f0d361a8c2f48d570b360d2c1fc8479044604d4680429993c237c477783070656045c7a985790d36355c52d8f531dde045c68089d880130a5400880e300120a641698a190b0e12ac45542d3850a224c4ed8653073a1a246b682d31d0a045c76189aa85a7224c32986910bd213b446c42998b023bbc08b82991432161c25484a3137d0a664ed89e70946147c14c4009852a291c00489d6852b2894513829513be28246a5869b0b2a194c45042cb8ca63944443429581c600446f88581060e0cac14a84c305962584503853d0c1d0b2e6a5869b0b2a13f214ac9d311a6277426284a30a3e0b2a071c0e314660b4c4f08295124a0b6448a429585a627844f682d912ca04ce1c382c304fe14d427b869d0d3617dc6ab83f909de0a540998a5a85b30e1c1ce86031a95038e16982d9063a245c493868d0b321a4c071855e863b38743448d6d13de1a3450c42d985a6291c48982d3148e148c67189d685a728944ef8a2705a61a6c2ca8e1d12510b4e6a58a08859714ec6994299873a161c67186351355038e49985231465013e06183b480970fb44a74013870a133c009402f86ea3a6c03e4011805e0044071858b1d56379c4ce8433132a153c0258d690e4214dc183829907360b2c25f804f118e24e44bb81c1148a179448086d110f90b2e21988c3126a25d426081c1148a179447f86d110f50a664c3897f118a24dc57c8c50809f1a34326860d1192013c49e40e38022268400880e3131d04be295829908a5038e00889951bae260a008c02f025e162c75587210022038c165811d07363cd43288d63009635a429b830705b2191c31e8e19040e22bc368885e8597162c6f38398857f3b142e940e39bce0b4c08e8d69060e038c70c86130b322bb44fa40e3870e22dc4ac8207080e2962008c58b1bce3aac00889df023a0e6c165828311aa27a44eb831d0a820afc07142cb8596277a008c8d11392272c4a8831d073a047400889a48733100450442d391b627cc4ad8f7313ed0b2e45a8f21128504be0178631059604bc2c782fd05a6280c513811d1e6a193432885e90b9a358c1f68ceb13890b4e4ed89e3112626ac08e8eb30c2104be165812f13ea275c261858f05fa13d42a8889d0aea26d2097c2cb0a7604bc2098399154a163c17e84c3061e3d9434f869b19da0b4c2788671114113c61878f650d3633b42c7828f0ca9104e20984c3051e163c1878f650d3e) (ReplayFast.packedGroup 6 0x12c2ab800b01c6003400482851c92089c29b80f50d36355c09881171d0a3bbc111413194b627b207ac573097a27aa071c00b0096108442c84390aae05b42668fa10822046c5f78c27151e343469189fe801710e42ab8405075e012c307800d0012089c4f8800b04223bbc17b80e31be1002e518800d051e271c1c2872d0e56153c18e88ad1e7212b403c8117071e18943168d6d1e3a17341ff8205040204fc09e83a1073e002c07a85b28097012c2db804b0c6200242028a47135210e4523800d074611f429b822706923944348862914163cc41ab807500f236bc05d80c70262084417b82791ec104c6165831510e1038e259817d1d3608e416083e2809710143188009001a0d2407183ed0d221a243148d030096282c798835700ea01e46d788ab038604ca071c631001a1014210828507da1a442f481311d0a3bbc0714131938a0ebc00483cb001a089c08b83ed0d1235b434886290692282c7988ec306ae01e41d08daf04e20bdc0a18e9f195e0a1c7c28c55026215040be8df08c63183c06a86028c1f216c08d819113de25c420783131c05183679689888a733df400844bd8a7212f42b985dd12ad180e523882e89e7046c27945f193de3cd44d0431b9cd225aa06ac41102360c6c06a8d0e8bdf38540b545e582361fe218cc3190ead178629e87728bbf0c0c38545d79f5e03aa009c11d0025172e4b485d7132916de33b8a47130515fe08d8cdd132d15e641687fd0fba2ba43e245758ef6175c3b9456b8f6e1e143d58d5d0f1d150e7208e5113610fb672889c482671a24681813307da2304793894087db1a24681813307da2682025c9bd009625f2111cdb10ad61a7c2a185ef111227044668223129915ae76485dd117d150e34f85e91152174c47842cb85961a4c2e5868919ae00346b28b650986150c79c8117111a392c4d3454385961a2466b8ec911d909c605d800d05961a4434985e90b96038c79c811704e204fa012c2ed004905b608d89ed11e23e7c70a816c8a77210406783cf1525070e259820d04ea070c51544098e7e105c42084091095105e2088417141114d642580e790a2208c07388408a3f064408d8e568a2f25541f689828a1f046c354416b862605aa27ec8eb10e513c6187876889db2aa40a5815116e505860a481610a2e1bc45ba44cf82aa145a1fcc3f9124506ce0d9845082c3052c0b044c98a8617c2079c37b01e503de0c680f689271e141af87b0887310e421384c8887313242c6849314e610e453f44c994ea124e210841b0872124c287857f14fe29e2260c1751a4510ce00681968827005c02880ca87bf12c476743b18e062a9a157c12d1d3234da138c8ab00f227120e4ca0d055e0722003c00704e10e961818895050a3a1438f42ff86923e32178c4af06c90a9e09a8ab284bb0e941e14255957a1fda127c24b0df5071e25984cb1d81061e08e881481bb0034096407d80fa2052067c6dd104500161ef800480fb047442540258cd6049c012402f9d7a1c32006c2c7001900b64af831111bd00360068413005e01f40ca80cf08aa00b40b781731f0603742118c9e81bb13b406e8bb519820ad447d402d805e104c006807d032a033c22a802d1d8e10ca016c02d0105033e2968cbb19ca100c1f880c90d62376203ec02f0826003401680cf030e0dd438e807d05fe295c0e3418788063db2067c02f08260034016824f030e033c27e8578819f00bc209800d005a093c0c38083019e3c3c1788537060e133a127c56b1976093c17f4187882600bc2a380cf01061b6a016c413005e00b47c184f10846104c006802d125e12e46a18f0f030e00bc7c181c709823af40c441c7951e13b40e34187830e3af436d40b580ae02d41b9402d882600bc7638254805300a40168b6684ab104c12a800d0972104c12e82fb17223a6c1d8428d9d363cea12ec413005e3b1c00684b90826350c153802f066a0974276828d0af23a6c0e3428d808e39f414680cf07c6099429a425d801a12e42098d43054e154c0178d8b04ba132465c8f97151d037665080dd16d90ec603e8acf06e90bc66038bd5026a2b12032c32b00c7084c6c3400d805e104c0328a5700c6011c00683b102de0bc42ef8433880213b454642f180ca018c1d8817702de00bc2098a57008e0bc40f684328763003428f8305045a00bc209806514ae018c02383b109da2a3a28fc0630826011c03e8e9b001a104c031804700ca0ec40178a5709fb13b43534065882601941808435884632d2032c02f0826018c070804706021c44032807c80c700bc03184131d8e095621184f0826332bc21a8ba280c7003412a8063024e04c41828a4d04ea023a098c02f08263b1c27e853a80c700bc00681311ede018c202852484ab00bc0068131060209542db84fd801a00bc0988f6f0809095601781311ede10142f04131897e1324286850f0a920fc41f182c106e6095400e8021030606241758130876315e40e38665191900361d88301005e00342098a5709e3327c2768cce899f30041a984cf1df60fea1d8c413196a0036211800c83db08446f741a183da06820e3c6cd180d00362ba800d1e86104c02a400d8bca00bc20985751a5e0c0418281c714ae13c428f8ebd030e0cac25980df0082106c0408405001a006c1d183b109f9179601785751a5e0c0418281c7149a00bc2098a571d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x64408d8899025e24144d689450daa181472a42bb8b1636120a0c0c3037a08ec2cb8e790b92171c2f485f70ba639a445d896702823982132c64d0c9617a42fb85d31cd21f5a0dcc39b0a9e06f411d87c30f7a14a40dc864b1dc6045c6f38d850b061f343dd87bf060e2b520dcc7bd0bee39a43df4141896a14ac0dc412f870a01e42568cd308c21722009c00b0282004c3d5800b0282004c2c78403025e086c3a2877b023e09942088f030822047c3bf83851c361922132c7870f363ca47bd412f825e1d1c39d87370e6a18fc362412f8ef6047c097864908220c943098f37043f1dfc3a683851c361872097c7870f3629a43aa40138026212c009812d0b1e100c097821f132a046419282bb03222eec5df826506720ecc2668e3b1d422ef215dc403063606445e142658b1e0bf40968bbb166e0ce406684cd1b8638ea10fc58f002629444bc887f032201e40418aac825f26644fd884f025e086c1328f78825f26f445181910575004e2c78403043e0d1c00982fd05b2205408e812f07aa1fb429f8e38825f04742c782fd1e2a192c32885990bee17346b186a1061e138c16a84f91ece1fba009c12d05b2004c40687c307aa047471c830f0f25004e2c784b105b2154c0978f150ca216646b186a1074e047403c80131e2212ec05d831c874f0f442bb412f8b1e0b6409783a70c9a3d4440743a789620d242b487c10aa618a42f48e470ba60d5c54b87d91cb61334152831d863a1b6a16cc811103a0b6408e83851f360ff2097c7c10fd6165c409812f081a203a097c529018601e41cd86990c9a192c32886290bd217dc2e68e471cf20d5c09743479032143c41e88271dc60e9c41e850f104e3b8c3288d630b9a19342f488191e4a1f4a132c281018606441868448843f04b42c78f3c8283002c2018141043e1eac3a287990f0a10441cd865b0d0a1d94294877304fe341a10fc00b0282099410f89bb1096163c0de8347018622840c88e790b8e17dc7348968868f196c494421f80160504132821f068e208a1eac40d10350d1e32d85f31215087e0a0858f037a196c20183470f9e1fdc7458079018614a42cb86850c9a192c32886290bd217dc2e68e471cf20d5c0978e69100904be72d812f034a0d0c10f43d1881a1f121a3c3850736163c0de865b023613cc326862907a201e41a38e4707aa17cc49643d5896214ac0dc80831eb22a6a1e8c5f310d9099600584031362002c201826513f10c6e20c89ca84cb002c2c781bd0806099441d42d9881a20a2132c3850822046c1fe86510b9a23ac44c4141880605043db41b99aa235140dc41418b1e06f432d885b032209944fd892b05b2030c0a085c70bee0c6a132c26505e224341e2cf5f0b8a35b479989aa85e3046c0c88ee30ca2173466982f084cb26cc132840f13a10e9e29f82fd0ff10dae14080c308910aee18684d0837b0bec0de423b85f237e415d41bd9bf212e41088b91047606f40f7852e8577342415d42f19ebe21ba15dc2bb1cd5099641e851f1135094e4c580131131061e08d818681cf046c08e88108043228417e8928801710840058de700423aac0738f7d002203ae3ac80e98f661dcc3bd878f1ee61e8a073c4210c15008600580e7074e03a43a28d7d084235a419985110a06379c7be83770aaa1e8c1328d231daa03ac0108555080a0f146e18365040a12bc18182531b89099633d8dbf040a0c0c1b540e9874e039c210800b0aaa36142c18f7d099635f4281851101220f446918ed501d203ac02c80211b86101413283c505e203d416f8dc487a319ec3a243a7825a039c210800b1bce36146e48f7d1ad20e9c1bb82e10d020dac39e43939aa228da1b5c9a307260f42073c00b0aaa10840738f7d099635f46b482390a06144420283d507de0ccc1b5840707fe2132203c57f0cf636fc102830309da2f6a1f7cd690996379c2aa8d8507de024433d884d0fce215c418880915fa210a1eacd690996379c2aa8d51025a34341d38a3705d636141ee813f1a9e1a0441287e710ae20c440487d1098e2baa073c00b01ce04b42aa8421099635a411c83330db6116c1ddc30103860c0a1b5c12d1a4603ac2ef8dc30409039e00584211b0a02442a58de70aaa10147be84cb1afa35a41bb82390a0614441ea83ef0cf6039c415881f107e200c42487e3070612a41b58a41183e2eb456980ad17cd039e048867b0db60eec07384071b1614d453786fc81cf139426f844b01ce101e417840710810fbe69180eb078a0fbc0108dc306ca0b7c25780f487ab02446a88d45146e0e9c70082eb03a204fc7b086810872212c42a882f108214ec1ea443995561f921ffc8251012210c16b8816858316d4568400b8582002c51243ed9b921a02160c00b058226ec4ef89691ca2130c76686888583002c513426595b604fa025c09104ca0b02005c00b0f6a15ac005c04b001628cc6c989ed07da1a6c6ab8683133d0fb633c8f6687bb10e426d41c78872071a1d5c43907550ede21c8db4874310e4380439f8872161218ec439076d0b2e21c86ea858310e433a4287887218ea138c4391d81098e21c82c0847310e47d04223887235d2038c43900e1081621c8d82840310e4131416d887211f2055c439015504fe21c8edc827b10e41ee40b3887202ca099c4391d7d04c621c8d2a81eb10e424f40e38872146a005c439080a) (ReplayFast.packedGroup 6 0x952186c20d04ea13346de423b87e208ea0f4c4c30b5105467568e0907820f84298834c828b3bc40f48151028a2f4a16cc2c3038b071448182fd0fee1d9408c82d912620c6c25089291a8624744858ee30ca2358c7a288fa85b31d9416c830d12650b664948765001a1fdc0c8811b1efa23ec16c8922861b0c34494431b9ae6163c49489310eca0c3600680d50fed0bf600687648297301c5ea814b19410b5e29682da85ab193434f867285a72e840a28c0e85830be473f40b381660f6c70b42bf8a062a8215ec29b01c508f6006875881fb03f41bf823c83270b4c71a4095812a17440c941079906041c20d8c80820f041c5c7804107d2108c00542a1815e05bc6ff410781a20a845fd8c83020e106c6428c81079e0af4005803f04761b040088a4d18f10af61508c830836320464283cf001608ec35642bb949e0aea083c107171e05446424107831a041c020800b1905041e0838143190a052c3178bcc85770f5c07142a18846320a050c0a11d4e0a442d9426f890a0f7a132c4b10445097e0068425083e0f8c0088e6b001102ce05985a684a7002c21742518b1e06f211dc0411b6d05ae0b580088443148c2af83290a7a1a3c34486950c02335c2cd82bd1c8a054467f421f82e63bba09dcdf30276022a101c321158d07fe1028334837304745f6416b801a15bc00841618212040c2a841498a0a14541e14147828e2bc4593814b15f5051e0a4814702a62faa0a4cc2302be2f020a0c84f0efa143c4cc41318836002a097c3ed119d047e3be83090ee903a60a484cf02c102ee1a485ae816b12cc0984013861e24ea005c00b002602ec010858b1d56379c05a87590ee21ea47be8d690f3a0cbc3c68f730ef102d62c5811f0019008605d87ab0026002c2c780bb0806003432d8011001a0bf404184b106920a3c2a98a2713be03a426680b50282130c2a68995137625a40108a1d07062b74256820309f503a6513833505a60b047a540bb8026002c05d812f0b163aac6f387591efa35a419780e8827701bc07a412f801602ec20187b70f3217843c2878f081a188a05dc0130016003405d858b023f14e417c8658817702ec0058403138a26c41cd894b0c1226a2069c2cd091102ee009800b080602ec008811f0b1e003417e808309620e142a9813b02d6034c19a8141025e18946b68d031ea2145a0a0c4cd0282037c53683cc82d722ac4f784ad1a7618946b685f0828313340c283e3030633ec12f84e9185237041ee413b870a00341a4811700ae02d4771836309aa193469e8629025f04bc25284ad114904be1c6838f06be01e4452411f802602ec006800b0806163c17e8a0304a6130c4e740b58962154c14380b501c20f8a069c3c9030902ee009800d0cb6002a009c0bb0f5602ec4dd80bb109602ec00580130b16034c096811f025e0464186819109a20dac010412f81a602ec4ca411f8b16100c30640bb81761e1405d87450016004c06980bb080604bc08f81b8825f02ec069877a8177002c2a9801301a6071c096812f1046162c4bd8cf90b8a04ec05d86da825f002c2a980130b16034c0e3812d043e0474097839b1e2a0e5c32686510a7e17a42e68d631e4a088478a86511ac617343268629023a0e140c8813b19be2efc1d9847b071904be7be858b080604bc41a81ff0c221f7c3288d631e4d04be7be8cf90b8a04ec05d8191023a04bc201816b028213f20b5c58b05fa05aa10fc21f102a162c08d81911dc604bc32885cd1ebe240c17e8880843f3df42018811130e046c0c8840b1785071e0e38082823f3ca477a8a690ca2358c08f858b043e0bf4791875a843f047c791874a83731ddc186811f0b1634943ca81b908160bf410f42218f7e0bf43f441ff99ee1ffc16b883482d7100c16383fb05150506352839681a7002c009858b080606f411d82bb1efa05ac06987590f061e5c3a887610ee207fc13785e704a21e9c23187a881a706f411d80d3106e207c3e587f310061f8c2e985f91cd1034e0de8083047608840698909129209944da40d3837a08ec110819101a6050443a889d04cb39a47388e5481a7064443588f911622484137807901a62a444e18aa28443225c4d7891b12b6236c4f985d31caa17f42f1416b8016004c15d858b080606f411d816b0eb2088439d87370e5e1cc439981ff04de09442f3874308c61d02110c00b002605ac7be858b080606f411d81b9073608843ae876b0f0214a42058e55099238b42ff42218016100c009858b037a08ec7be816b05761d640dc839b04ca0a840ff826f0bce1dcc256826f03fe094411086990816379c3d042218c9a192c2f48601044239540d2879f14921e82150c74b0e9e102c72a86050d0909961c283170a9e1d243ad81ff04de12b433682a10ec506e63bf875f0ede1e541ce840b1caa181434c416b8a9e002c009858b037a020c15d8403047605ac16a839b037209943f687fb0fb614a413f82c306223b94150882084cb0e6c7be8079057e099434c8de701220b1c55e83770af22a041ca8abe857f0e142a787d5057e379c3fa42d58fbe1ffc3e387f103fe09bc1288de7107105ae7be858b037a08ec08d819105aa05ac097831b1ebe171c2e285f71ada39a436a8946863723dc48382d98daa102c2f7416b823605ac3288ee30daa220a0b5c191023617342e78f5f10ce21a4205816a85ab)) (q (ReplayFast.packedGroup 6 0x8cc283406d80fa061c08c899480730aa4065801f1b9e0822001cebd051602dc0018143001a00e45e08727054a0a7c5e38bd101f601b40f18b7702d60d0c5e583cb03be0a3c04580d91d4a16fa045c2b717923dfc68b82f70a9235f40e6406d816e00e45e0828b00060034393829f17a20cfc5ef403980060a2c05b8a4b098200341a4816b00722f2c0368547052e04ca036c06d02f22f7c1908e2105f20a4a036c4c102f22f7c03683cb16ee050c11f825917920a5c75b809f01b616fc2ed81d517b20a945e34013881a004a01cc28b016e000c0bc8bdf00720032036cb7702120ad415c8bd1064e2f2201cc33d17b20a7c5e8400385161ca401c80b705161c9c001829f17a22f041a18bcb04b2022c00d86e0807302dc145872700060a7c5e882a5178e0a3c6918b7717920adc0ef8bc101de024411f82c503a9000e05b8a9d17820264393828b004e023400e801900de01b46e680c9019a2f4408683af17d2035c0ac8d2316ee03bc0488039149603cc5f2837106e60f2c232845d000603d41be844717c5056614580b7011a00646e68bd100362f0437083430731035e0ec81df03c22f245e3822b179502de14581590e4e3eb405b8491091e056451a8260816f05647688a350e4e02dc14582c9028600340c082a505660b0c05280f102d60f2c06b85bf0bb60664047806f00da09861d08a10833308fc1308199054d0b260ac8a35009602da0acc0b7051604247d8414f8a1a14541f240b7829e10b405b414f8516053c393829f1da202dc273830a829f0a2c0ac8047058e053c00682551da10566164828a816f32fc1458a1104da0b2414782a5053e30fc64f84c117660ad464f81df014a056405b42c9821210ca153c2a717e50b0e5f8813515610ace54a813517050a5e1f88478815714441d180aa826f2acc09b8b4e85170a2c45942939dde0e92145c42d0a490a260ba8fa284ff0874003426f89b208e2136c43504cb04c465a420b86ca28ec1b1420985120aaa0f7c109002d07962da8047077a0a6c09e8ee8807f07bc01f41af80121a5a0d3c3dd0e250696751836282a30e8c0a841918846002a09ccc9302ca2c4205fc51305360eda012c2ef004900862118020817b28b46ea8a3280ef09d41068f62805b02f44d88077131a0644137826512be09fc11a8a05094a0e1429382c307ce37d4348868f0d2a18a42fb859b05260acc0d2839100ea08447b1826d04ea00b43cd8139068902f605e835f073601dc13280bf0efa003436b81411e3618ca05fc0bd06be0e140c88265042202fc326864b0b32185c34981a71bea06bc3dc40bf832202f41c2839b04ca3b8c05f81e5001a1eda0f2c21106be12943a286d71bbe18dc42e81af85f612e46e540bf82361eda05ec2650f0e00341e2882680ef09bc1328077088202f431980bf13661e1c0d3c39b0dad02fe05e862504de01dc220843f108902f605e8265017e35b478a87b6817f340c6b689b30f0e37ec2438f4880ef06bc24380771ada02fc4d98f490f0d02fe03b81af090e11ec0d380bd9a0635b43cd800d1ca62a6203bc1af0412082c23d8265050209bc29386570b8a17d414584450b3a397c1ae83590f361c54006811d107a0a5c14980bf017a07942c880770b2506be0d7839b140506be0d782650cae0a2c72f879b1ed218546fd428b8bea0a044d98d7b0f0d06be1328d031bf61e1c1328d031bf60e14252879b034f0d7c72f828b0cb906464e2843d032206bc13281a71a6a1974252838506be0a2e315838c834f0644132843d035e0a2c3aa419184ca149c0c8879b0f0e1d540d38d350cbe17ec75c4191801a09944e2828b113608d441e8079140a046c0c88dea851700342cb82f10fa509be50189c504ca110c32e863906be0e6c36b87b684cb243448f82650c9a3b8c3b3800d0bc9099648f84a506be0e14733425185b21dca11ac65b038f071c0068798838f1e6411a81c713f2094416383fb04de09940418dc3019a2b0c5ab8393026e2f4a137c9b111ba226426282c8846b071c4fc8411081a20ec0068788838f280c1378589058e0fec3cc8553038e35f46b4850305c20b6c11a842305150b0673584210add08d611a8455001509e677b838906aa0efa139c34b0df605a46d442358e4239f2107c047097d038e12e86aa8083133471e82850692084c2ab84b3016a09d45158235041e010437480e30dca09a212fc523095234ca129ccbf067a327a00ac01504a5008600a802082630054098400b802a002a012c0150049097600a838a8477005412e41f7802a29b2095c01504f104a600a827281a70054313405b802a158a029c01503ed014600a83a8808b005424c4041802a156a01fc0150a41005e02d8015802e01440cb8017002a156435a80450082002421483e2802f005c6d28017002a156435a8051007e0104029800d001208ec209867d149a034a00bc2c1059e1b1a008c32f002100563928017002a04ac12f81290e421c1c35a8051032e0b3c36186bf0d7604741cd8ec31e42193432886b90bd217346b1830d1e4a1ada167c03f008219ea12fc6b5001a0d2412f82da8583010401f818284bf00fc0288053025619f402081830d6a0114020825e82571ad4095865b001904ae16782f906920f7c00b801502560b02167c015010236940298051059e005c35a80c9032e00fc020828b0cf6) (q (ReplayFast.packedGroup 6 0xc3c2f08500805b00b405e40c7801a03ca05dc02105b502be2c7802105fd00ae2c780210f5600ac4dd40a78b1e00846ea409d8be6013a048c4930f310236216810680fb0bdc136407385423aa400a4071801a094202cc2851e8d014669180af1ce6035a020c0a7008101161a482bc80830aec774403980a20f82019c033132604644234033823604744094025836a005a00dc01b04ca009400d828500660234355804101c63d1c01c82aa8083006c1324033803607541428d37020a0bca012cd210e52122200dc42d09ba139c01281d5003612240198e2f007a181c35e80410842321a020c04117163abc63840418686302c75781d8807b36fc11180908067006c273842d0c0e00cc012865b035d006e01980250cb6006c0048697084232c200dc42d09ba13842738033004a075414283491cf60104204801b0562113405d86d306d200f200dc285006639ec0ea804109ba1384273855703e2006c066852f1485010626b84dd0aae01c4210834904f20e8410b85eb047500e60f981ee8067163413282850cb21ca47a340259efa00e4142802505e6155c019813f1d363d82019c03300721604142802505e634dc02c81d5092a01cc0228489055602a40d88041067605f40cf81ad141a119c239404586ce0b3201cc059050a00cc022807d00720aac05d85a303f237a201cc033008a01f4142802505e601646868d3706760c8c2ab80391db6346413481b9002d00e669b833b06460a141a48ea1035209a402981b90b4600e203ec557004a04fc14282f31a6e0c8c19d80f51a1a039c0e380c7017501160198285004a0bcc69b81d5020900ce142802505e634dc0ea855709ae13841d080331d3e05f41f1819f1b82089c23b40338aae009426e84e709ae0a1469b8059073e005c0e38faa804b0094109833b004a01641428e21002e00cc157403d8c0e07c403e4033815200cc0f882ac804b0a1410982110432125c248805903aa01140418021002e023c0dc802503f213a42168c0d19460d046394025850a06e40e980251c42085c10983491f320f2c24482ab1d3a07cc1d784791aee05bc01e809d0dbe0ec455780f7004e1912046c28503722b6a022c491092e0a1402282ab0aae09c40ea80590422084c765808d05d6085c7cc821900161c9c04785330eb1023624b849102ee0f8c1ec8fa4808b125c24880590b460b340fc84e9085a0d2414282eb008a14dc1098211043207541608d1d00161c9c3ac87b71d921a6c2ca87b50ca61d4a02cc08d00b2086410980cf01be042c1758191021e023c0c1419184220642085c0df0426042c24481091e95042e06f810f1e95033e02c8213042202340ea819d037a042c0878ef903da002c77f80ce837b016410982850422023424482ab021206f20cecdf700b30a141798d37011a075402c810582e6005202ccf87050a0bcc046805903aa155c2668e9f0176031c0ce81050202077a082c19d099a0ab408281df9a1a09a40ddc26307c5067626684651a1a139413440c7850a0bcc69b8257033634646148041037502360ea82850692155c26b84e709c21374063810b020a0ac40ce82f3074201c40cf8e9f011a09a40cd8d1900a238c20cfca0d1c46077a0cec10500b2084410b8213033e290c7118d3907c5031e26e84d703aa0a141a4855709120aac08080c704e206720efcdc107c5067626e84e109ce135c02c84f707c6114452181a90046388c1b9401b8046006c0ce8389074107665bf8a3f1715075620d84271969071e0f581e7055506f67658dc4837307d4327419987e21c3a0c8c28505560cac765873905e60a141558ecb09121aac0f98017021237120c3c42d0d55058608f82c7060e0cc408781111c7a0a7c0b086ef0599058608782c7060e044471e82f91be2084c44a8ebb1b0d0566181826c823f047c18a84f082231d6418c83110ee9033e1768e3d050a1d642408f990489013e006804f0c062162027c1c5001a058420184211076208c294838502b206f4067811100160fa4780804e8223020c0884161801a208c2c7802a82b301b440a853f1dc504e608784328223108c2168ad681f70854165820104d5039e2458a9e80731bf401c40dd88520f02066cd5106c5030e09c8b92818304dc5e440a19a3a10c2026c39d063d00de17f800d038e27e40738f9280570bfc0068dd501ba12e42b6856705f614b406681111d7a08b4117802b006e3a6c6908643032e0da408189f901ce2bc45e58bc717c62cf45e88be916ee025c1be80a0806f03ec612402b81ba12e42b68111045e08b475e80cd01f6159c296821b1baa05645a48afb17f200ac5f880c1018600dc04b81dd009a0da460e404d86be0d6c026415981ba12e406685670a5a0bfc0068dd50c863d5a088c0dd097215b417d82ff001a04b445980cd81ba12e42b3852d05fe115406640fb81ba12e42b3852d05fe063407d80cd86ea13ac06640fb81ba12e42b682fb05fe00340968f4e81bb020c06e818d1e7603740c68a1105fe0dd42968f8c81bb1bdc03a8c2501ba0bfc16b83b481bb1bdc06e82ff00f21c846ea8369114a354c0e340dd85fe0372079c12d037103be1908cbe81b7036c04b85d481b72c2c04d8a8281b3035c127871a814303c405040d786963bfa05fc003143d02ae28480aa816f142c05f409982220582010c41b0041022e20d819080fb) (ReplayFast.packedGroup 6 0x3c8a027c0c7089e013c40140d5818e25b44748852814f13bc3a2880710960e5c41140758d12340c685847b0d2a166c3448d030d2218a41848d0b1e4607f4243839100ea04d43798236812303ac2c6821b05a20242038c0710b1a09b4014804280e3029c600807104aa094406a83528237148c0e240938b1a014a03ec29911e601f43ac800d050a024c0a1855710c612ac45e8009001e3b6c2b08e6511d901f63ac800d0126050c08d807d1dde10840be8009052e003a08dcdf1047904660b8812c8157145405541178b1a35e204ac153012903ae07580c6821b0e5413e8c98820f096c27b40399a32066c2a4836f007103366608b2b02c62ed203cc07910ed019e066806681d7216c301884a80ff212c7be858700fd039601484a9104d038e2388016809f19dc3a2400f801e16dc2e5400f81c6291c0278603001e1a6c2ca8542801f039408b89cf12aa177423a847f001d039679c899b11a9038e4fc8e410d12335c4b485dd0986277a06fc0e101be22aa070c8a1148e223a06fc0cd00230a542c68f7d0c16004402640dd9766333c0ad8bec819b03343e78877115614f445084111a8e19fa066c58d012200a60148d7c81770034026c04d019d02762c687b6809b01342ba87b6809b027405d820d0ef6155414a858d19ee3aac18387a30e8a1dcc13a82051b7e1e3c2698415037e01343d540bb81763df405d858d1bce03aa05dc7b70eb21dec10384c516061dca04ec09d0ef61edc3a981e90f1d02361a480b280ff1e8c004808d108201fc42080cd0aaa0a542c68d7d0052263c4b18f4504da358c34a8da1141e039c0218333036e01a2046c08d1432275c0668a471411023604682951afa00a4199408d852a0c1c06680d3131e258c1418e33141101fe20b8a188053155414a857d04720cbc196858d0052005420d85471c2e02ec50882e104d900a614a832f0a8e39d404685450852108c1bb802880f301e403f408d8a8e03742c6808d065a3aac44f8963108237c41898118811b151c47085470b1a037c19785550afa151406e889f096604ec05a8379021a038c1c080e10119038e0728b0881c303842728a13038220040428b2308ae2cb2070c9d50382254a046c58d0a8a151c29b81071a9e26dc23480e10492091c1208a3d1472046c07181c10119046e25485a10cc6258c22c8a1281c329845848c5f18c6297c121824d072a03844ea84a91a3504360e78d151bd1037e2c680dd0a8e144c14c810d01be046c43087c91bc6222a08dc58d0a8e37c408cc2c707f2325a086c10d062e0c4c45c410d8fc20c4440040e59082238404289d681bf00b46e482f481bb15142a380d3136e258c47087a315d2284a069c58d1b09026605b826c80d31334259827100ed01266d481670e0900a60148baf15c22ec2014c02919960f4c662402995c2331a00cc21f1be10016246849b046e039a000c8b3005222cc11280810032007465a8083045e1abc0838ebd000a0eb45f68b6b165230fc04b81dd01323334024800106fa15ec661400196d6333475e80010b3e06947aa4049851e0a4409c8c9e800b22cc11280810032007465a808304623af435780dd00920d941dc80d30c4235840b580e5000901264598225196a020c0a480dd010201a400e8229045e38341b28509034d00a6024802907e20542014c3cb0092020400e8cb5010608bc35781071d7a00041b1802919862dac5948c3f012e077404c8ccd1eaa0df4736409988520892024c04907ee10bc0868564809301240b580830102006404c83f501923bbc0368bec81331ca4217404987e210bc04180990102007400c80c9069237641b2801708e20122016c2131be5004e5d98013197e05dc2174013860e3e0c06f802d02de004c5f6410b89da0b4c5ed402b80562802082c02b07750026015800881ff00ac44a40f980561c6207bc02b1e8503d601582e481e700ac79f40e780560c0a071c02b12c9038601589d8819f00ac3da40cd8056285a063c02b10b1031601587ac817b00ac3c84093805623c2046c02b1429022601588ac80ff00ac4a6406780561f42021c02b060100de2f68cbc802703840ba8117032a32fc5948a77199e010c2da80c9006e0fc40098067012e024c083826f15ad019e0ba8b2900c2050c0338088802710340098f390325019e2d585b501c203241a48a7701560efc1d7806703ca09b2033c6410c3e33341e58cc906f60db41f580ff193e097434383270c31010e65f811700ce05840218071193d019e03f8429085a05d422f8117032a10cc0b5828f069238246668b2916d622cc05180f900ce06940468f55012e092c06285b102b901fe216826c80cf00ac03f822d00ce225205dc12f0e8902de0158304815f000c1e340a780563baa04ec58d012300ac0ac405380560c04136404382223ce408f403781be29dc1838f83006e094c64f810718020d2413680b700a63b6c09e8043150e28ba01bc2c7053e09b2016c307184a157419f85a3193d00ae015808b1e9a0b6a015c0af0056163c2ac8021017614b40168037017614b401080a70b1e0da40488cc2806f00ac05d852d006e08d4057809d015e071201bc0bb0a5a0084057802b0b1e156401680370ef600340968d2d015e013c01540378b1e008405d852d017a00dc3cc40bd8b1e00ac057802101761564296802d0a3a031c3b282810736)))) (q (q (ReplayFast.packedGroup 6 0x440068019002e10b400d827700260344018401986920fc401f8ded02650016214800302120024002800d0032155c055816d003e05dc16f85490375007e004800d05360d240c580d1008210b400940198256039a003c05100190016006829f05360a94084800901560f2c008818d00060d24147814303b600140228549000e039c1688e8500fa006407f830702ee00d40e781d10e26008c00f8365009e032a01ac1db09ea00d455b8b8d188631ac15b88770c3601e201ac035007a08745428247156500f65808247185500d601a801110ee00f4030824700ba30aa030cb0715ce0adc589405d80c2091c1218c4d15662e2452e80f1014a16942df85b90b7a17646c885c10b5a06ac02e81231d12129423782d480330b7c7c081ca800f00341478143043600640e18f63066a0c847c08c3d163a31f40e58097000d00162ab800480cb0fc42a84031866a00c2015c3f10746114a007ca03001e00aa02ac0030305014e1398efe80a33ce4082404d819e1eac0268051004e17840708f950ae61e3a028c0110f6d012e00b827700c9011e0388c86807b037c04440298066033436c8b1f02ca2ea2008c011005200ee096802c8063014c21180310066062c01d8003009900ee01880330316009c07982190426023a018c143005b00b47d1802d011610b406e8032805b00cc01685570aaa0cdc3d7402d806200b4019800b028d00c60168033006210740a34031806600b433d808d008600cc016867b011a009c04c402d806600b46918047005a348c005803b085d00b675e802d0062002c292804c806300c40168043011a014c7be8336805b022c028802d004e00f2016c08b1b7e10bc01683a0807b023401e80b7005a0bca023c8cf083a20ca018c047008600b40188043005a012c01980b105ba042a025ce6300a5011e023804b085e175c01dc03b00a5012e023804a80a320cc019404b869200cc0598832808f108401988cf011a002a01ec50b016500ee26e804a80630bcc05b802780da00ec0068299004e0444018803c804f009c0188d88804f024c01d8299006201b400682c7008e0a24028802702210146018806d007b0b1c038803d192d011e01d829900da003401882c700e2011c028807d022201fc64b4051812600ec14c803100da003416380278d2e014413a84cd004d014600a83f302520152023c09300760a64036800d00620b1c038821102e20bd434b8e810856107c64f403d8842324201dc211012601b403882c7006200f4019803b008e01447828b1080a305a40aa8af6808f0a847c58dfe8077030c0b4816715c500c603682c700e201440238031006601bc394803b028901be018803300da014402382c700e2024c53d8d27021210cc3b28091013a055a018c06d00a2011c163807101260b440a1800d065601f40378073031a05cc08480c9013e00c40068071013a1784333403197aa2c5c5cc80610242170c2dd842919360f3c018407380de0cac03e806d001a0144023830703063b8403f801480df0cac03e806d001a0bf40288307058e01c410d817f02f201d40238bd51732301c05686e9158901460398085065601440c08179012a01b416380ed028601c41088557043611ac03783a1180e01ec562409580da0b1c03880a280df01bc0474051810a0cac03e8051012601cc0368307058e01c4168809b0306029c051809300da0b1c038807f002a301c08689b90129029e03682c700e2029a04dc14302ee028c04d80a7962e108458940a397aa10845e8409b885a01845ac8b99014604842e185bb0cd20f3c2148c9a810b00cc03680510eca024c04287b70123104406282210ee101ce03680f700a201cc195807d00a20c1c136807f80da1d9403ac09d0bc20242039c06d01ee021419d8275064601fa028c06d001a00cc163807100a21084039814b080201d475e815680e700cc03682c700e2024c01d8073162e05945cc405180da00340198307058e01c4049809b162605945ca807500a23a5a04dc06d058e01c475e803b18d1024e0368071058e32742108ca081231314067825f0f090216036855709960a64069858d022e12cc09d80330eb20b1c038876514ce2c5c042876d017a1e2c3c6811b099100ee1708ebd020d009e270806d058e01c4210800d028602d425982110aae109c21682711ec60244506811103ae2aec6248c65192a323c5ff8027013600ec07e40919b8612cc7ba80fb00721a5c64e407f84223d842ab84b304e101b617b801a807b12cc01e406785c2006a029c0e9030a00ca021c0bb025a010c1368067017600cc02980470215019e029804d084229f2029c05300863d0402680bb006601b40338075820610ca036c053009a01b45778ebd00ea0424212843080eb02ec0cb406d809a02ec019815b0866040c0848ae51d7a10da033c15f02ca2dca027c3f11bb20afc1e08349041d00ce019857101d500ce01980c710b60394063807f105d00ce40a80eb00660b440494033814e02440338033096e2c840db874506ae013c1418309018e157c6ed8075023a207a027c745018e1fec72886891ada340c401867701aa202a019c0a7009e031c141830905a21d1401984a300da3772019c2d1018e00cc6ed404f809e031c4b68da10d1235b468180d590061d1408e84ff060e0a52027c0a701aa031c6d086891a060b44027880b0282) (ReplayFast.packedGroup 5 0xc0548e6f0006348c0a680328007000c000802700161c7406b80050066374402440058006009c002800b00021c7477f829d05ce03e42ab8009024a049c009817b00323be44fe805b099a068c1f1846704c50066000817b0012023c2668267064e0fcc1f1801506a20e82009c009004e000438e8eff01f214642d1804b003d002e0018027000a000424480f501f2002c00980d70032002400e851900963b2c00fc0d900f90076004800102f6045419e86cf0e350066001801301ae0004019801900d6012462c80008033014c01940138006009c38e80008017000438e8386800f072c03e4005858e01c405b8c86800700040968001051a000402b800300860d240048e0b0286003c21384e71d360d8c77f871b09060d0c1c38341053a36b403b86e280070004073871d1dfd000600080030016004c777801108420062000c00501160002001c011004200b40ca800b00263bbc00880070006007419a81cd1ee210b40d0401d885a004400580131dde000c6c480ee8033001453e8525003208bc37c80688033001419083350d65002e041800b01ce004405b8285000e03fc00c8005005a050c0048e8502ee05e405c807d0046008403280051dce02fc123801d094e030200ec0051c0e072409b84f4803300140418018801700143858083002600b40028f47032a001c71480090022002c218841f1d0205dc1448d870dea005a009c00d0059002e00283350405001e24e849b0016001c0098005003e02dc07382e30426008c00e802d032a005c236818680471bbc13d401f9bde00140458430803b125c24d8491000a09c400cc08b0a49004e013820500220c82005c0050022004c00c801d04260ba419d800d00b229f4089800a803b00440098005066a085404580a08033127424d802703fd004e16f8335041a039a003c497093612440028007084209c45454007800a022c24b849b092209c44594005811600140038109002600340048083002e0fdc04081b1009e007410580e306c9004e3948007800e00cc69180ae800f001400680090692001c00a84e10106135c26e8271005e143428a85b502020f840d98dd8800f00241f885b500a90016016800d0692000c002872714aa0a6c00380090306034402084e70025001e00680050e4e0a7c14d82a514aa000c1a48009030603442da81010082004c76d8dd909c2082c00b8007069e10ec0fd40058006003414781430212004400483cb000a29ac00c80db15922c64639801f05460b341938c3903a614cc13f401f97b22b2402f8b1901b600340a18c870e2e328c0bb8b9f01e216942de85ad010e08fc00d8334803304242d180050012)) (q (ReplayFast.packedGroup 3 0x2a408480cb0e52002c00082a1052e0022007c01b0009002e002872905320082002c011000610a40008003000a2c94150803b0012015c01540058002000c150804306920014210803b023200240a18173032a0f8c7408e091e8e003c0738d89064200dc1b086e7036e11c438940058002000c1508043007600240b981711d023d1c0738d890642008465f4003802204c40008003015200140048199002a135c26e8013001605ec035808f0e460f8c1a8822280270034000817d00ce053c143400b800a000c00080090332005426e84e109ae00340c485190b6a013c0058057069e0eac00d400b841600941b240058002) (q (ReplayFast.packedGroup 2 0x26000800702e6001469082e101321094023400780020014004810f1a423aec00b804b053200840fa81eb000d0026002842d0012009c000800b0542063c0148005001a065414281f700450026214842d001600041508005002200840c78063004e00a40068127024a003c004807d01ea00e40e5400b8002) (ReplayFast.packedGroup 0 0x13400180050002001c170800b00360022005c0270009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18985 : (runProg 6 (evenMask 217) (s18985,get4 s18985 0) p18985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h60 h64 h78 h91 h96 h104 h109 h111 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18985 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4957 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1030 53),(R (R Z5786 u60 60) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2321,Z7439,Z2321,Z2321⟩,Z3575⟩,⟨⟨(R (R (R Z276 u72 72) u78 78) u102 102),(R (R Z5112 u60 60) u124 124),(R (R (R Z276 u72 72) u78 78) u102 102),(R (R (R Z276 u72 72) u78 78) u102 102)⟩,⟨(R u57 Z1242 57),Z6720,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u53 Z2729 53),(R Z7681 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3854⟩,⟨⟨(R u68 Z574 68),Z5331,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6955 u46 46),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u57 Z2929 57),Z4398⟩,⟨⟨Z748,(R Z5533 u103 103),Z748,Z748⟩,⟨Z1871,Z7193,Z1871,Z1871⟩,Z3259,(R (R Z4840 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4997 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5829 u60 60) u109 109) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z7479 u46 46),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3637⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5169 u60 60) u109 109) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1327,(R Z6778 u64 64),Z1327,Z1327⟩,⟨Z2753,(R (R Z7731 u64 64) u111 111),Z2753,Z2753⟩,Z3885⟩,⟨⟨Z620,(R Z5382 u109 109),Z620,Z620⟩,⟨Z1566,(R Z7015 u64 64),Z1566,Z1566⟩,(R u57 Z2952 57),(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R Z5585 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2102 57),(R (R Z7254 u30 30) u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3352,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5026 u60 60) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1130,(R Z6156 u46 46),Z1130,Z1130⟩,⟨Z2576,Z7567,Z2576,Z2576⟩,Z3727⟩,⟨⟨Z453,(R Z5221 u91 91),Z453,Z453⟩,⟨Z1394,(R Z6835 u46 46),Z1394,Z1394⟩,⟨(R u53 Z2819 53),(R (R Z7795 u64 64) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4088⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5430 u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),(R Z7067 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z3014 57),(R Z4745 u78 78)⟩,⟨⟨Z935,(R Z5700 u102 102),Z935,Z935⟩,⟨Z2184,(R Z7303 u46 46),Z2184,Z2184⟩,Z3443,Z4907⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5064,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,(R Z6447 u64 64),Z1172,Z1172⟩,⟨Z2659,(R (R Z7629 u46 46) u64 64),Z2659,Z2659⟩,Z3786⟩,⟨⟨Z532,(R (R Z5282 u60 60) u124 124),Z532,Z532⟩,⟨Z1476,Z6902,Z1476,Z1476⟩,(R u120 (R u104 Z2902 104) 120),Z4230⟩,⟨⟨Z721,(R (R Z5473 u91 91) u109 109),Z721,Z721⟩,⟨Z1736,(R (R Z7136 u30 30) u64 64),Z1736,Z1736⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z4791 u78 78) u109 109)⟩,⟨⟨(R u4 Z987 4),(R (R Z5730 u103 103) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2236 u111 111),(R Z7367 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3505,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4964 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2413,(R Z7444 u30 30),Z2413,Z2413⟩,Z3586⟩,⟨⟨Z303,(R Z5136 u102 102),Z303,Z303⟩,⟨(R u121 Z1271 121),(R Z6738 u30 30),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u53 Z2736 53),(R (R Z7694 u30 30) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3873⟩,⟨⟨(R u68 Z583 68),(R (R Z5355 u102 102) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1554 32),(R Z6970 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 Z2933 121),(R (R (R Z4502 u60 60) u102 102) u124 124)⟩,⟨⟨(R Z756 u111 111),(R Z5543 u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z7223 u46 46),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,(R u120 Z3292 120),(R (R Z4849 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5002 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,(R Z5837 u109 109),Z1110,Z1110⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7490,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3675⟩,⟨⟨(R u65 Z418 65),(R (R Z5190 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,(R Z6789 u46 46),Z1335,Z1335⟩,⟨(R u53 Z2761 53),(R (R Z7750 u30 30) u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3986 u78 78)⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5394 u60 60) u109 109) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1572,(R (R Z7033 u46 46) u64 64),Z1572,Z1572⟩,(R u57 Z2956 57),(R (R Z4727 u60 60) u124 124)⟩,⟨⟨Z885,(R (R (R (R Z5660 u60 60) u102 102) u103 103) u124 124),Z885,Z885⟩,⟨(R u121 Z2123 121),(R Z7264 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382,(R (R Z4878 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5031 u109 109),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1136,Z6260,Z1136,Z1136⟩,⟨Z2606,Z7579,Z2606,Z2606⟩,Z3735⟩,⟨⟨(R Z487 u78 78),(R (R Z5232 u60 60) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z6844 u30 30) u46 46),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7829 u46 46) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z4122⟩,⟨⟨Z708,(R (R (R Z5446 u91 91) u102 102) u109 109),Z708,Z708⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z7078 u46 46),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u121 Z3039 121),(R Z4752 u78 78)⟩,⟨⟨(R Z964 u91 91),(R Z5708 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2188,(R Z7328 u46 46),Z2188,Z2188⟩,Z3455,Z4912⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5079,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,(R Z6530 u64 64),Z1178,Z1178⟩,⟨Z2666,Z7638,Z2666,Z2666⟩,Z3797⟩,⟨⟨(R Z544 u91 91),(R (R Z5300 u60 60) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1484,(R Z6914 u111 111),Z1484,Z1484⟩,(R u120 Z2907 120),Z4275⟩,⟨⟨Z725,(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),Z725,Z725⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z7167 u46 46) u111 111),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,Z3206,(R (R Z4799 u78 78) u91 91)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5744 u60 60) u103 103) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2242,(R Z7388 u46 46),Z2242,Z2242⟩,Z3531,(R Z4937 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4969,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),Z5806,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2417,(R Z7451 u30 30),Z2417,Z2417⟩,Z3594⟩,⟨⟨(R (R Z332 u72 72) u103 103),(R Z5146 u103 103),(R (R Z332 u72 72) u103 103),(R (R Z332 u72 72) u103 103)⟩,⟨Z1302,Z6749,Z1302,Z1302⟩,⟨(R u117 Z2741 117),(R Z7701 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3877⟩,⟨⟨(R u68 Z590 68),(R (R Z5365 u103 103) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1558 32),Z6983,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u121 Z2937 121),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨(R u32 Z761 32),Z5557,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1949 u46 46),(R Z7238 u30 30),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3317,(R (R Z4857 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5010 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1122,Z5868,Z1122,Z1122⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7503,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3684⟩,⟨⟨(R u65 Z427 65),(R Z5200 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R Z6802 u46 46),Z1339,Z1339⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R (R Z7763 u30 30) u46 46) u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,(R Z4026 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5415 u60 60) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1599,Z7042,Z1599,Z1599⟩,(R u121 Z2980 121),(R Z4735 u78 78)⟩,⟨⟨Z901,(R (R (R Z5669 u60 60) u102 102) u124 124),Z901,Z901⟩,⟨Z2145,(R (R Z7287 u46 46) u111 111),Z2145,Z2145⟩,Z3415,(R (R (R Z4891 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5044 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,Z6316,Z1151,Z1151⟩,⟨Z2610,(R (R Z7593 u30 30) u46 46),Z2610,Z2610⟩,Z3741⟩,⟨⟨Z493,(R Z5258 u103 103),Z493,Z493⟩,⟨Z1447,(R Z6855 u64 64),Z1447,Z1447⟩,⟨(R u117 Z2845 117),(R (R Z7851 u46 46) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4154⟩,⟨⟨Z712,(R (R Z5454 u91 91) u103 103),Z712,Z712⟩,⟨(R u65 Z1698 65),(R Z7114 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨(R Z969 u91 91),(R Z5716 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2198,(R Z7349 u46 46),Z2198,Z2198⟩,Z3469,Z4919⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5091 u91 91) u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1205 u56 56),(R Z6626 u64 64),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2705 120),(R Z7647 u30 30),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3806⟩,⟨⟨(R u4 Z554 4),(R (R Z5310 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R Z6928 u46 46),Z1497,Z1497⟩,(R u57 Z2918 57),(R (R Z4303 u60 60) u124 124)⟩,⟨⟨Z733,(R (R (R Z5507 u60 60) u91 91) u124 124),Z733,Z733⟩,⟨(R (R Z1813 u100 100) u103 103),Z7177,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3211,(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨(R u68 Z1010 68),(R Z5752 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u112 Z2269 112),(R Z7407 u46 46),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3545,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4978,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R (R Z5815 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2421,(R Z7458 u111 111),Z2421,Z2421⟩,Z3614⟩,⟨⟨(R u4 Z345 4),(R (R Z5154 u60 60) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1314 u30 30),(R Z6769 u30 30),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u117 Z2748 117),(R Z7717 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3881⟩,⟨⟨Z602,Z5373,Z602,Z602⟩,⟨(R u32 Z1562 32),(R (R Z6997 u30 30) u46 46),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 Z2944 121),(R (R (R Z4638 u60 60) u109 109) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5565 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2086 57),(R Z7247 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3337,(R (R (R Z4865 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5016,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1126,(R Z6097 u64 64),Z1126,Z1126⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7527 u30 30) u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3713⟩,⟨⟨Z436,(R Z5213 u91 91),Z436,Z436⟩,⟨Z1358,(R Z6829 u30 30),Z1358,Z1358⟩,⟨(R u117 Z2788 117),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4056⟩,⟨⟨Z663,(R Z5422 u91 91),Z663,Z663⟩,⟨(R Z1603 u96 96),Z7057,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u57 Z3010 57),(R (R Z4740 u78 78) u103 103)⟩,⟨⟨Z911,(R Z5679 u102 102),Z911,Z911⟩,⟨Z2176,(R Z7297 u30 30),Z2176,Z2176⟩,Z3424,(R Z4903 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5054 u60 60) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,(R Z6346 u64 64),Z1161,Z1161⟩,⟨Z2635,(R Z7602 u111 111),Z2635,Z2635⟩,Z3778⟩,⟨⟨Z518,(R Z5267 u103 103),Z518,Z518⟩,⟨(R Z1472 u30 30),(R (R Z6882 u64 64) u111 111),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u120 (R u104 Z2895 104) 120),Z4190⟩,⟨⟨Z717,(R Z5464 u91 91),Z717,Z717⟩,⟨Z1718,(R Z7127 u64 64),Z1718,Z1718⟩,Z3158,(R (R (R Z4781 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z5723 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2224,(R (R Z7358 u30 30) u46 46),Z2224,Z2224⟩,Z3495,Z4923⟩⟩,⟨⟨⟨Z248,(R Z5101 u91 91),Z248,Z248⟩,⟨(R u120 Z1221 120),(R (R Z6706 u64 64) u111 111),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u53 Z2724 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3833⟩,⟨⟨(R u4 Z561 4),(R (R Z5319 u91 91) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1533,(R Z6936 u30 30),Z1533,Z1533⟩,(R u57 Z2922 57),(R Z4346 u91 91)⟩,⟨⟨Z739,(R (R Z5524 u102 102) u109 109),Z739,Z739⟩,⟨(R Z1817 u103 103),(R Z7185 u111 111),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z3235 u64 64),(R (R Z4818 u78 78) u109 109)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5765 u60 60) u109 109) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2316 u46 46),(R Z7430 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3568,Z4951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4958 u91 91) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),(R (R Z5787 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u112 Z2386 112),(R Z7440 u46 46),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3577⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u102 102),(R Z5129 u102 102),(R (R (R Z280 u72 72) u78 78) u102 102),(R (R (R Z280 u72 72) u78 78) u102 102)⟩,⟨(R u57 Z1248 57),(R Z6721 u30 30),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u53 Z2731 53),(R (R Z7684 u46 46) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3861⟩,⟨⟨(R u68 Z577 68),(R (R Z5337 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6958 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u121 Z2930 121),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5539 u60 60) u103 103) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u53 Z1874 53),(R Z7198 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z3260 u111 111),(R (R (R Z4841 u78 78) u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4999 u60 60) u102 102) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1100 u30 30),(R Z5830 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R (R Z7483 u46 46) u111 111),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3645⟩,⟨⟨(R u1 Z392 1),(R Z5171 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z6781,Z1328,Z1328⟩,⟨(R u53 Z2758 53),(R (R Z7737 u30 30) u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3886⟩,⟨⟨Z625,(R (R Z5387 u60 60) u124 124),Z625,Z625⟩,⟨Z1568,(R Z7021 u64 64),Z1568,Z1568⟩,(R u57 Z2953 57),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨Z859,Z5586,Z859,Z859⟩,⟨(R u121 Z2112 121),(R (R Z7256 u30 30) u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355,(R (R (R Z4873 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5027,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1132,(R Z6166 u64 64),Z1132,Z1132⟩,⟨Z2581,(R Z7574 u46 46),Z2581,Z2581⟩,Z3729⟩,⟨⟨Z459,(R Z5224 u103 103),Z459,Z459⟩,⟨(R u32 Z1395 32),(R Z6836 u111 111),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u53 Z2820 53),(R (R Z7814 u46 46) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4092 u109 109)⟩,⟨⟨Z705,(R (R (R Z5443 u91 91) u102 102) u103 103),Z705,Z705⟩,⟨(R u32 Z1623 32),Z7068,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u57 Z3015 57),(R Z4746 u78 78)⟩,⟨⟨Z938,(R (R (R Z5705 u60 60) u102 102) u124 124),Z938,Z938⟩,⟨Z2185,(R Z7304 u111 111),Z2185,Z2185⟩,Z3445,(R Z4909 u102 102)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5070 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,(R Z6490 u64 64),Z1174,Z1174⟩,⟨Z2660,(R (R Z7631 u64 64) u111 111),Z2660,Z2660⟩,Z3787⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5289 u60 60) u109 109) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1478,Z6906,Z1478,Z1478⟩,(R u120 Z2903 120),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z722,(R (R (R Z5478 u60 60) u91 91) u124 124),Z722,Z722⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7141 u46 46),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R (R Z3183 u30 30) u46 46),(R Z4794 u78 78)⟩,⟨⟨(R u4 Z989 4),(R (R Z5731 u103 103) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2237 u111 111),(R Z7373 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3527,(R Z4929 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4965 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),(R Z5794 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2414,(R Z7448 u30 30),Z2414,Z2414⟩,Z3589⟩,⟨⟨(R Z328 u72 72),(R Z5139 u103 103),(R Z328 u72 72),(R Z328 u72 72)⟩,⟨(R u121 Z1279 121),(R Z6744 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u117 Z2737 117),(R Z7695 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3874⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5360 u60 60) u102 102) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1555 32),(R Z6972 u30 30),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u121 Z2934 121),(R (R (R Z4542 u60 60) u103 103) u124 124)⟩,⟨⟨(R Z757 u111 111),(R (R Z5548 u60 60) u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1931,(R Z7228 u30 30),Z1931,Z1931⟩,(R u112 Z3293 112),(R (R Z4850 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5004 u103 103) u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R (R Z5860 u60 60) u124 124),Z1113,Z1113⟩,⟨(R u112 Z2499 112),(R Z7497 u46 46),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3677⟩,⟨⟨(R u65 Z421 65),(R (R Z5191 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z6790 u111 111),Z1336,Z1336⟩,⟨(R u53 Z2762 53),(R (R Z7751 u30 30) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3988 u78 78)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5396 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1593,(R (R Z7035 u64 64) u111 111),Z1593,Z1593⟩,(R u121 Z2977 121),Z4729⟩,⟨⟨Z890,(R (R Z5662 u102 102) u103 103),Z890,Z890⟩,⟨(R u121 Z2125 121),(R Z7274 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3385,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z5033 u60 60) u109 109) u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1137,(R Z6280 u46 46),Z1137,Z1137⟩,⟨Z2607,Z7580,Z2607,Z2607⟩,Z3737⟩,⟨⟨(R Z488 u78 78),Z5233,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z6845 u30 30) u111 111),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7843 u46 46) u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z4130 u91 91)⟩,⟨⟨Z709,(R (R (R (R Z5451 u60 60) u91 91) u102 102) u124 124),Z709,Z709⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7079 u111 111),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨Z966,(R (R Z5709 u103 103) u109 109),Z966,Z966⟩,⟨Z2189,(R Z7339 u46 46),Z2189,Z2189⟩,Z3456,(R Z4913 u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5080 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,(R (R Z6556 u30 30) u46 46),Z1179,Z1179⟩,⟨(R Z2690 u60 60),(R Z7639 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3801⟩,⟨⟨(R Z545 u91 91),Z5302,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1487,(R Z6916 u64 64),Z1487,Z1487⟩,(R u57 Z2914 57),(R Z4282 u109 109)⟩,⟨⟨Z728,(R (R Z5487 u91 91) u109 109),Z728,Z728⟩,⟨Z1782,(R (R Z7169 u46 46) u64 64),Z1782,Z1782⟩,Z3207,(R (R (R Z4801 u78 78) u91 91) u102 102)⟩,⟨⟨(R u68 Z1004 68),(R Z5745 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2264 u48 48),(R (R Z7392 u46 46) u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3534,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4973,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),(R (R Z5808 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2418,(R (R Z7452 u30 30) u64 64),Z2418,Z2418⟩,Z3595⟩,⟨⟨(R u4 Z335 4),(R Z5147 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1310 u30 30),(R Z6754 u30 30),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u117 Z2742 117),(R Z7702 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3878⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5370 u60 60) u103 103) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1559 32),(R Z6988 u46 46),(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R u121 Z2938 121),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R Z780 u48 48),(R Z5560 u109 109),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z1950 u40 40) u46 46),Z7239,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,Z3323,(R (R Z4858 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5011 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1123,(R (R Z5872 u60 60) u124 124),Z1123,Z1123⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7508 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3707⟩,⟨⟨(R u65 Z428 65),(R (R Z5205 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R Z6814 u46 46),Z1340,Z1340⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7764 u30 30) u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,(R (R (R Z4038 u60 60) u78 78) u124 124)⟩,⟨⟨Z653,(R (R Z5416 u60 60) u124 124),Z653,Z653⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7043 u30 30),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u121 Z2981 121),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z903,(R Z5671 u102 102),Z903,Z903⟩,⟨Z2151,(R (R Z7289 u46 46) u64 64),Z2151,Z2151⟩,Z3417,(R (R (R Z4895 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5046,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1157,(R Z6334 u46 46),Z1157,Z1157⟩,⟨Z2611,(R (R Z7594 u30 30) u111 111),Z2611,Z2611⟩,Z3756⟩,⟨⟨Z512,(R (R Z5260 u103 103) u109 109),Z512,Z512⟩,⟨(R Z1469 u30 30),(R Z6868 u64 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u117 Z2847 117),Z4166⟩,⟨⟨Z714,(R (R Z5455 u91 91) u103 103),Z714,Z714⟩,⟨(R u65 Z1700 65),(R Z7118 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 (R u117 Z3136 117) 121),(R (R (R Z4765 u60 60) u78 78) u124 124)⟩,⟨⟨Z970,(R (R Z5717 u103 103) u109 109),Z970,Z970⟩,⟨Z2207,(R Z7350 u111 111),Z2207,Z2207⟩,Z3470,Z4920⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5092 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1209,(R (R Z6690 u46 46) u111 111),Z1209,Z1209⟩,⟨(R (R Z2716 u100 100) u124 124),(R (R Z7648 u30 30) u46 46),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3809⟩,⟨⟨(R u4 Z555 4),(R (R Z5311 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R Z6929 u111 111),Z1498,Z1498⟩,(R u57 Z2919 57),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨Z734,(R Z5508 u91 91),Z734,Z734⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7178 u30 30),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R Z3232 u64 64),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124)⟩,⟨⟨(R u68 Z1012 68),(R Z5753 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 Z2275 112),(R Z7419 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3547,(R Z4944 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4991 u102 102) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5816,Z1076,Z1076⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7460 u64 64),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3615⟩,⟨⟨(R u4 Z346 4),Z5156,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,Z6774,Z1320,Z1320⟩,⟨(R u117 Z2750 117),(R Z7726 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3882⟩,⟨⟨Z603,(R Z5374 u109 109),Z603,Z603⟩,⟨(R u32 Z1563 32),(R (R Z6998 u30 30) u111 111),(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u121 Z2945 121),(R (R Z4682 u60 60) u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z5574 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2089 57),(R Z7250 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3339,(R Z4867 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5018 u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1127,(R Z6098 u64 64),Z1127,Z1127⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7528 u30 30) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3719⟩,⟨⟨Z440,(R (R Z5214 u91 91) u109 109),Z440,Z440⟩,⟨Z1363,Z6830,Z1363,Z1363⟩,⟨Z2806,(R Z7772 u46 46),Z2806,Z2806⟩,(R Z4076 u102 102)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5423 u91 91) u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7058 u30 30),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u57 Z3011 57),(R Z4741 u78 78)⟩,⟨⟨Z913,(R (R (R (R Z5684 u60 60) u102 102) u109 109) u124 124),Z913,Z913⟩,⟨Z2180,Z7298,Z2180,Z2180⟩,Z3425,Z4904⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R (R Z5055 u60 60) u124 124),(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨Z1163,(R Z6398 u64 64),Z1163,Z1163⟩,⟨Z2639,(R Z7604 u64 64),Z2639,Z2639⟩,Z3780⟩,⟨⟨Z519,(R Z5269 u109 109),Z519,Z519⟩,⟨Z1473,(R Z6897 u46 46),Z1473,Z1473⟩,(R u120 (R u104 Z2897 104) 120),(R Z4194 u91 91)⟩,⟨⟨Z718,(R (R Z5465 u91 91) u109 109),Z718,Z718⟩,⟨Z1723,(R Z7128 u30 30),Z1723,Z1723⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨(R u4 Z980 4),(R Z5724 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2225,(R (R Z7359 u30 30) u111 111),Z2225,Z2225⟩,Z3498,(R Z4925 u102 102)⟩⟩,⟨⟨⟨Z249,(R Z5104 u103 103),Z249,Z249⟩,⟨(R (R Z1229 u72 72) u96 96),(R Z6710 u64 64),(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u53 Z2725 53),Z7655,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3835⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5324 u60 60) u91 91) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1535,(R Z6942 u46 46),Z1535,Z1535⟩,(R u57 Z2926 57),(R (R (R Z4358 u60 60) u91 91) u124 124)⟩,⟨⟨Z742,(R (R (R Z5529 u60 60) u102 102) u124 124),Z742,Z742⟩,⟨(R u4 Z1827 4),(R Z7187 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3237,(R (R (R Z4823 u60 60) u78 78) u124 124)⟩,⟨⟨Z1018,(R Z5767 u109 109),Z1018,Z1018⟩,⟨(R Z2318 u46 46),(R Z7433 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3570,(R (R Z4954 u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4960 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1033 53),Z5788,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),(R Z7441 u111 111),(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,Z3579⟩,⟨⟨Z301,(R (R Z5130 u102 102) u109 109),Z301,Z301⟩,⟨(R u121 Z1268 121),(R Z6727 u46 46),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u53 Z2732 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3866⟩,⟨⟨(R u68 Z580 68),(R Z5353 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6964,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u121 Z2931 121),(R (R Z4411 u60 60) u124 124)⟩,⟨⟨(R Z754 u111 111),(R Z5540 u103 103),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u53 Z1879 53),(R Z7199 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z3261 u111 111),(R (R (R (R Z4846 u60 60) u78 78) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5000 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5835 u60 60) u109 109) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u112 Z2496 112),(R (R Z7485 u46 46) u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3671⟩,⟨⟨(R u1 Z398 1),(R (R Z5180 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,Z6782,Z1331,Z1331⟩,⟨(R u53 Z2759 53),(R (R Z7745 u30 30) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z3963 u60 60) u124 124)⟩,⟨⟨Z637,Z5388,Z637,Z637⟩,⟨Z1569,(R Z7030 u64 64),Z1569,Z1569⟩,(R u57 Z2954 57),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨Z864,(R (R Z5653 u102 102) u103 103),Z864,Z864⟩,⟨(R u121 Z2117 121),(R Z7261 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357,(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5028,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R Z6230 u64 64),Z1134,Z1134⟩,⟨Z2585,Z7576,Z2585,Z2585⟩,Z3732⟩,⟨⟨Z464,Z5225,Z464,Z464⟩,⟨(R Z1418 u60 60),(R Z6838 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u53 Z2821 53),(R Z7823 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4110 u60 60) u124 124)⟩,⟨⟨Z706,(R (R Z5444 u91 91) u102 102),Z706,Z706⟩,⟨(R u32 (R Z1627 u30 30) 32),Z7071,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,(R u121 Z3036 121),(R (R (R Z4748 u60 60) u78 78) u124 124)⟩,⟨⟨Z944,(R (R (R Z5706 u60 60) u102 102) u124 124),Z944,Z944⟩,⟨Z2186,(R Z7306 u64 64),Z2186,Z2186⟩,Z3451,(R Z4910 u103 103)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5072,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,(R Z6518 u46 46),Z1175,Z1175⟩,⟨Z2661,Z7634,Z2661,Z2661⟩,Z3789⟩,⟨⟨Z541,(R Z5290 u109 109),Z541,Z541⟩,⟨Z1479,(R Z6907 u30 30),Z1479,Z1479⟩,(R u120 (R u104 Z2904 104) 120),(R Z4254 u91 91)⟩,⟨⟨Z723,(R Z5479 u91 91),Z723,Z723⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7144 u64 64),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3200,(R (R (R Z4796 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5740 u60 60) u103 103) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2238 u111 111),(R Z7379 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3528,(R (R Z4934 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4967 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R Z5795 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2415,(R (R Z7449 u30 30) u46 46),Z2415,Z2415⟩,Z3591⟩,⟨⟨(R (R Z329 u72 72) u103 103),(R Z5143 u103 103),(R (R Z329 u72 72) u103 103),(R (R Z329 u72 72) u103 103)⟩,⟨(R u121 Z1280 121),(R Z6745 u111 111),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u117 Z2739 117),(R (R Z7696 u30 30) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3875⟩,⟨⟨(R u68 Z587 68),(R Z5362 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1556 32),(R Z6978 u46 46),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u121 Z2935 121),Z4554⟩,⟨⟨Z758,Z5550,Z758,Z758⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z7234 u46 46),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R u120 (R u112 Z3298 112) 120),(R (R (R Z4851 u78 78) u103 103) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5007 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1116,(R (R Z5861 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u112 (R u104 Z2500 104) 112),Z7501,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3679⟩,⟨⟨(R u65 Z422 65),Z5192,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z6792 u64 64),Z1337,Z1337⟩,⟨(R u53 Z2763 53),(R (R Z7760 u30 30) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4016 u78 78)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5405 u60 60) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1594,(R Z7036 u64 64),Z1594,Z1594⟩,(R u121 Z2978 121),Z4731⟩,⟨⟨Z895,(R Z5663 u102 102),Z895,Z895⟩,⟨(R Z2131 u109 109),(R Z7277 u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3386,(R (R Z4881 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5034 u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1139,(R Z6284 u111 111),Z1139,Z1139⟩,⟨Z2608,(R Z7584 u46 46),Z2608,Z2608⟩,Z3738⟩,⟨⟨(R Z491 u78 78),(R Z5256 u102 102),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z6847 u30 30) u64 64),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7845 u46 46) u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z4134⟩,⟨⟨Z710,(R (R Z5452 u91 91) u102 102),Z710,Z710⟩,⟨(R u65 Z1689 65),(R Z7081 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4758 u78 78)⟩,⟨⟨(R Z967 u91 91),(R Z5711 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2194,(R Z7342 u64 64),Z2194,Z2194⟩,Z3458,Z4916⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5085 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R Z6592 u111 111),Z1182,Z1182⟩,⟨(R u120 Z2693 120),Z7641,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3803⟩,⟨⟨(R u4 Z548 4),(R (R Z5304 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,Z6917,Z1495,Z1495⟩,(R u57 Z2916 57),Z4290⟩,⟨⟨Z729,(R (R (R Z5496 u60 60) u91 91) u124 124),Z729,Z729⟩,⟨Z1790,(R (R Z7171 u64 64) u111 111),Z1790,Z1790⟩,Z3208,(R (R (R Z4802 u78 78) u91 91) u103 103)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5750 u60 60) u103 103) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2266 u60 60),(R (R Z7394 u46 46) u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3538,(R Z4940 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4976 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),Z5809,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2419,Z7456,Z2419,Z2419⟩,Z3596⟩,⟨⟨(R u4 Z339 4),Z5148,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1311 u30 30),(R Z6760 u46 46),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u117 Z2744 117),Z7703,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3879⟩,⟨⟨Z595,(R Z5371 u103 103),Z595,Z595⟩,⟨(R u32 Z1560 32),(R Z6989 u111 111),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u121 Z2940 121),Z4587⟩,⟨⟨(R u112 Z791 112),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1995,(R Z7244 u46 46),Z1995,Z1995⟩,Z3331,(R Z4859 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5012,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,(R Z6016 u46 46),Z1124,Z1124⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7514,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3710⟩,⟨⟨(R u65 Z430 65),(R (R Z5211 u91 91) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,(R Z6819 u30 30),Z1347,Z1347⟩,⟨(R u117 Z2784 117),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R (R Z4040 u60 60) u78 78) u124 124)⟩,⟨⟨Z654,(R (R Z5420 u91 91) u103 103),Z654,Z654⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7049 u46 46),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u121 Z2982 121),(R Z4737 u78 78)⟩,⟨⟨Z905,(R (R Z5672 u102 102) u109 109),Z905,Z905⟩,⟨(R Z2159 u46 46),(R (R Z7291 u64 64) u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3420,(R (R (R Z4901 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5048 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,(R Z6336 u46 46),Z1158,Z1158⟩,⟨Z2613,(R (R Z7596 u30 30) u64 64),Z2613,Z2613⟩,Z3763⟩,⟨⟨Z514,(R (R (R Z5265 u60 60) u103 103) u124 124),Z514,Z514⟩,⟨(R Z1470 u30 30),(R (R Z6878 u46 46) u111 111),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u120 (R u104 Z2891 104) 120),Z4170⟩,⟨⟨Z715,(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124),Z715,Z715⟩,⟨(R u65 Z1703 65),(R Z7124 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4767 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z5720 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2210,(R Z7352 u64 64),Z2210,Z2210⟩,Z3472,Z4921⟩⟩,⟨⟨⟨Z228,(R (R Z5094 u91 91) u109 109),Z228,Z228⟩,⟨(R u120 Z1212 120),(R (R Z6698 u46 46) u64 64),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u53 Z2721 53),(R (R Z7649 u30 30) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3823⟩,⟨⟨(R u4 Z557 4),Z5312,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,Z6934,Z1499,Z1499⟩,(R u57 Z2920 57),(R Z4314 u91 91)⟩,⟨⟨Z736,(R (R Z5521 u102 102) u103 103),Z736,Z736⟩,⟨(R Z1815 u100 100),Z7179,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3233 u64 64),(R (R Z4812 u78 78) u91 91)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5758 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u112 Z2281 112),(R Z7424 u30 30),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3563,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4992 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R (R (R Z5825 u60 60) u109 109) u124 124),Z1088,Z1088⟩,⟨(R u112 Z2492 112),(R Z7464 u46 46),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3619⟩,⟨⟨(R u4 Z351 4),(R Z5157 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,(R Z6775 u46 46),Z1325,Z1325⟩,⟨(R u117 Z2751 117),(R (R Z7727 u46 46) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3883⟩,⟨⟨Z609,(R (R Z5379 u60 60) u124 124),Z609,Z609⟩,⟨Z1564,(R Z7005 u46 46),Z1564,Z1564⟩,Z2946,(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z5578 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2095 57),(R Z7252 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3341,(R (R Z4868 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5020,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1128,(R Z6099 u64 64),Z1128,Z1128⟩,⟨Z2560,(R Z7535 u46 46),Z2560,Z2560⟩,Z3725⟩,⟨⟨Z446,(R (R (R Z5219 u60 60) u91 91) u124 124),Z446,Z446⟩,⟨Z1364,Z6831,Z1364,Z1364⟩,⟨(R u53 Z2817 53),(R Z7787 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4082⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5428 u60 60) u91 91) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1611 32),(R Z7064 u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u57 Z3012 57),(R Z4742 u78 78)⟩,⟨⟨Z914,(R (R Z5686 u102 102) u109 109),Z914,Z914⟩,⟨Z2182,Z7299,Z2182,Z2182⟩,Z3427,Z4905⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5056,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1164,(R Z6433 u46 46),Z1164,Z1164⟩,⟨Z2645,(R Z7609 u111 111),Z2645,Z2645⟩,Z3782⟩,⟨⟨Z523,(R (R Z5274 u60 60) u124 124),Z523,Z523⟩,⟨Z1474,(R Z6900 u64 64),Z1474,Z1474⟩,(R u120 (R u104 Z2899 104) 120),Z4198⟩,⟨⟨Z719,(R (R (R Z5470 u60 60) u91 91) u124 124),Z719,Z719⟩,⟨Z1724,(R (R Z7133 u30 30) u46 46),Z1724,Z1724⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4787 u78 78) u102 102)⟩,⟨⟨(R u4 Z982 4),(R (R Z5726 u103 103) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2230,(R (R Z7361 u30 30) u64 64),Z2230,Z2230⟩,Z3501,(R Z4926 u103 103)⟩⟩,⟨⟨⟨Z251,Z5106,Z251,Z251⟩,⟨Z1235,Z6716,Z1235,Z1235⟩,⟨(R u53 Z2726 53),(R Z7656 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3837⟩,⟨⟨(R u4 Z564 4),(R Z5326 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1544,(R Z6943 u111 111),Z1544,Z1544⟩,(R u57 Z2927 57),(R (R (R Z4359 u60 60) u91 91) u124 124)⟩,⟨⟨Z743,(R Z5531 u102 102),Z743,Z743⟩,⟨(R u4 Z1833 4),Z7191,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3255,(R Z4825 u78 78)⟩,⟨⟨Z1023,(R (R Z5776 u60 60) u124 124),Z1023,Z1023⟩,⟨(R Z2319 u46 46),(R Z7434 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3572,(R (R Z4955 u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4963 u60 60) u91 91) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1038 53),(R Z5790 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2412,(R Z7443 u64 64),Z2412,Z2412⟩,Z3581⟩,⟨⟨Z302,(R (R (R Z5135 u60 60) u102 102) u124 124),Z302,Z302⟩,⟨(R u121 Z1270 121),Z6737,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u53 Z2735 53),(R (R Z7693 u30 30) u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3868⟩,⟨⟨(R u68 Z581 68),(R Z5354 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R Z6967 u46 46),Z1553,Z1553⟩,(R u121 Z2932 121),(R (R Z4412 u60 60) u124 124)⟩,⟨⟨(R Z755 u111 111),Z5542,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u53 Z1885 53),(R Z7201 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z3263 u111 111),(R (R Z4848 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5001 u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1102 u30 30),(R (R (R Z5836 u60 60) u109 109) u124 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R Z7487 u64 64) u111 111),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3674⟩,⟨⟨(R u65 Z415 65),Z5186,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1334,(R Z6783 u30 30),Z1334,Z1334⟩,⟨(R u53 Z2760 53),(R Z7749 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z639,Z5389,Z639,Z639⟩,⟨Z1571,(R (R Z7031 u46 46) u111 111),Z1571,Z1571⟩,(R u57 Z2955 57),(R (R Z4726 u60 60) u124 124)⟩,⟨⟨Z882,(R (R Z5658 u102 102) u103 103),Z882,Z882⟩,⟨(R u121 Z2119 121),(R Z7262 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373,(R (R Z4877 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5030 u109 109),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1135,Z6236,Z1135,Z1135⟩,⟨Z2598,(R Z7577 u64 64),Z2598,Z2598⟩,Z3733⟩,⟨⟨Z482,Z5226,Z482,Z482⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6839 u30 30),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2822 53),(R (R Z7827 u46 46) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z707,(R (R Z5445 u91 91) u102 102),Z707,Z707⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z7072 u30 30),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u121 Z3037 121),(R Z4750 u78 78)⟩,⟨⟨Z947,(R Z5707 u102 102),Z947,Z947⟩,⟨Z2187,(R Z7316 u46 46),Z2187,Z2187⟩,Z3454,Z4911⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5073 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1177,(R Z6529 u64 64),Z1177,Z1177⟩,⟨Z2665,Z7635,Z2665,Z2665⟩,Z3792⟩,⟨⟨(R Z543 u91 91),(R Z5291 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1481,(R Z6913 u46 46),Z1481,Z1481⟩,(R u120 (R u104 Z2905 104) 120),Z4274⟩,⟨⟨Z724,(R (R Z5482 u91 91) u109 109),Z724,Z724⟩,⟨(R Z1762 u100 100),(R Z7151 u64 64),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3205,(R Z4798 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z5742 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2240 u111 111),(R Z7382 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3530,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4968 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R (R Z5804 u60 60) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2416,(R (R Z7450 u30 30) u111 111),Z2416,Z2416⟩,Z3593⟩,⟨⟨(R (R Z330 u72 72) u103 103),(R (R (R Z5145 u60 60) u103 103) u124 124),(R (R Z330 u72 72) u103 103),(R (R Z330 u72 72) u103 103)⟩,⟨Z1288,(R Z6747 u64 64),Z1288,Z1288⟩,⟨(R u117 Z2740 117),Z7700,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3876⟩,⟨⟨(R u68 Z589 68),(R Z5363 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1557 32),(R Z6981 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 Z2936 121),(R Z4558 u109 109)⟩,⟨⟨Z760,(R (R Z5556 u60 60) u124 124),Z760,Z760⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z7237 u64 64),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u120 (R u112 Z3304 112) 120),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5009 u60 60) u103 103) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1119,(R (R Z5867 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7502 u30 30),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3683⟩,⟨⟨(R u65 Z424 65),(R Z5193 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R Z6796 u30 30),Z1338,Z1338⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7762 u30 30) u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R (R Z4018 u78 78) u109 109)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5409 u60 60) u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1595,Z7038,Z1595,Z1595⟩,(R u121 Z2979 121),(R Z4733 u78 78)⟩,⟨⟨Z899,(R (R Z5664 u102 102) u109 109),Z899,Z899⟩,⟨Z2136,(R Z7283 u46 46),Z2136,Z2136⟩,Z3413,(R (R Z4882 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5035 u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1146,(R Z6290 u64 64),Z1146,Z1146⟩,⟨Z2609,Z7586,Z2609,Z2609⟩,Z3739⟩,⟨⟨(R Z492 u78 78),(R Z5257 u102 102),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6852 u46 46),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u117 Z2843 117),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4150⟩,⟨⟨Z711,(R (R Z5453 u91 91) u102 102),Z711,Z711⟩,⟨(R u65 Z1692 65),(R Z7103 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4759 u78 78)⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5714 u60 60) u103 103) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2196,(R Z7343 u30 30),Z2196,Z2196⟩,Z3467,(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5087,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1184 32),(R Z6614 u46 46),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u120 Z2699 120),(R Z7642 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3805⟩,⟨⟨(R u4 Z551 4),Z5305,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,(R Z6922 u30 30),Z1496,Z1496⟩,(R u57 Z2917 57),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z732,(R (R (R Z5506 u60 60) u91 91) u124 124),Z732,Z732⟩,⟨Z1805,Z7173,Z1805,Z1805⟩,Z3209,(R (R Z4803 u78 78) u91 91)⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5751 u60 60) u103 103) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R Z7396 u64 64) u111 111),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3540,(R Z4941 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4977,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R (R Z5814 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2420,(R Z7457 u46 46),Z2420,Z2420⟩,Z3613⟩,⟨⟨(R u4 Z340 4),(R Z5149 u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1313 u30 30),Z6768,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u117 Z2745 117),(R Z7704 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3880⟩,⟨⟨Z599,(R Z5372 u103 103),Z599,Z599⟩,⟨(R u32 Z1561 32),(R Z6991 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u121 Z2942 121),(R (R Z4610 u60 60) u124 124)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),(R Z5564 u109 109),(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨(R Z1998 u40 40),(R Z7245 u111 111),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3333,(R (R Z4860 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5013 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1125,(R Z6026 u64 64),Z1125,Z1125⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7518 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3712⟩,⟨⟨(R u65 Z431 65),(R Z5212 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,(R Z6825 u46 46),Z1349,Z1349⟩,⟨(R u117 Z2786 117),(R (R Z7766 u30 30) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4052⟩,⟨⟨Z657,(R Z5421 u91 91),Z657,Z657⟩,⟨(R (R Z1602 u91 91) u96 96),Z7053,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2999,(R (R Z4739 u78 78) u102 102)⟩,⟨⟨Z908,(R (R (R Z5677 u60 60) u102 102) u124 124),Z908,Z908⟩,⟨(R Z2161 u46 46),Z7296,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3422,(R (R (R Z4902 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5049,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1160,(R Z6340 u111 111),Z1160,Z1160⟩,⟨Z2623,(R Z7601 u46 46),Z2623,Z2623⟩,Z3775⟩,⟨⟨Z515,(R Z5266 u103 103),Z515,Z515⟩,⟨(R Z1471 u30 30),(R (R Z6880 u46 46) u64 64),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u120 (R u104 Z2893 104) 120),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z716,(R (R Z5462 u91 91) u103 103),Z716,Z716⟩,⟨Z1712,(R Z7125 u111 111),Z1712,Z1712⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5722 u60 60) u103 103) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2219,(R Z7353 u30 30),Z2219,Z2219⟩,Z3491,(R Z4922 u91 91)⟩⟩,⟨⟨⟨Z243,(R (R (R Z5099 u60 60) u91 91) u124 124),Z243,Z243⟩,⟨(R u120 Z1215 120),(R (R Z6700 u46 46) u64 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u53 Z2722 53),(R Z7650 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3830⟩,⟨⟨(R u4 Z560 4),(R (R Z5315 u91 91) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1531,Z6935,Z1531,Z1531⟩,(R u57 Z2921 57),(R Z4330 u91 91)⟩,⟨⟨Z737,(R Z5523 u102 102),Z737,Z737⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z7184 u46 46),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R Z3234 u64 64),(R Z4816 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z5763 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7429,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3566,(R (R Z4949 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4994 u102 102) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1097 u30 30),(R Z5827 u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u112 Z2493 112),(R Z7473 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3620⟩,⟨⟨Z387,(R (R Z5162 u60 60) u124 124),Z387,Z387⟩,⟨Z1326,(R Z6776 u111 111),Z1326,Z1326⟩,⟨(R u117 Z2752 117),(R (R Z7729 u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3884⟩,⟨⟨Z615,Z5381,Z615,Z615⟩,⟨Z1565,(R Z7008 u64 64),Z1565,Z1565⟩,(R u57 Z2951 57),(R (R Z4698 u60 60) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z5584 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2100 57),(R (R Z7253 u30 30) u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3351,(R Z4870 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5021 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R Z6100 u64 64),Z1129,Z1129⟩,⟨Z2573,(R (R Z7563 u46 46) u64 64),Z2573,Z2573⟩,Z3726⟩,⟨⟨Z452,(R Z5220 u91 91),Z452,Z452⟩,⟨Z1367,Z6832,Z1367,Z1367⟩,⟨(R u53 Z2818 53),(R (R Z7793 u46 46) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4084⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5429 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1612 32),(R Z7065 u111 111),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u57 Z3013 57),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨Z917,(R Z5697 u102 102),Z917,Z917⟩,⟨Z2183,Z7302,Z2183,Z2183⟩,Z3428,(R Z4906 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5058 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1169,(R Z6445 u64 64),Z1169,Z1169⟩,⟨Z2649,(R Z7617 u64 64),Z2649,Z2649⟩,Z3783⟩,⟨⟨Z526,Z5276,Z526,Z526⟩,⟨Z1475,Z6901,Z1475,Z1475⟩,(R u120 (R u104 Z2901 104) 120),(R Z4222 u109 109)⟩,⟨⟨Z720,(R Z5472 u91 91),Z720,Z720⟩,⟨Z1729,(R (R Z7134 u30 30) u111 111),Z1729,Z1729⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z4789 u78 78)⟩,⟨⟨(R u4 Z984 4),(R (R (R (R Z5729 u60 60) u103 103) u109 109) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2235,(R Z7366 u46 46),Z2235,Z2235⟩,Z3503,Z4927⟩⟩,⟨⟨⟨(R (R Z275 u72 72) u78 78),(R Z5107 u109 109),(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨(R u57 Z1239 57),Z6719,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u53 Z2728 53),(R Z7659 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3841⟩,⟨⟨(R u4 Z566 4),(R Z5329 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6945 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u57 Z2928 57),Z4382⟩,⟨⟨Z745,(R Z5532 u103 103),Z745,Z745⟩,⟨(R u4 Z1838 4),(R Z7192 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z3258 u111 111),(R (R Z4839 u78 78) u102 102)⟩,⟨⟨(R u53 Z1027 53),Z5778,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2320 u46 46),Z7435,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3574,(R Z4956 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18985 ok18985)
