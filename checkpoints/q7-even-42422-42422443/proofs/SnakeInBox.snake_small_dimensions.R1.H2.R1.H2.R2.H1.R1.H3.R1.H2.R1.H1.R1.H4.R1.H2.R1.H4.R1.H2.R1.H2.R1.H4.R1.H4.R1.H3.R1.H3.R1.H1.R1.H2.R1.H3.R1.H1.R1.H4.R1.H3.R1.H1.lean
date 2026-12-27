import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s30115 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 1297054836503805968) (lf 1294460) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685090993) (lf 846758100450377748) (lf 12685090993) (lf 12685090993)) (node (lf 131407143297191) (lf 6125039689778361270292) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384593) (lf 10604306556) (lf 1384593) (lf 1384593)) (node (lf 11879653543) (lf 981880384734838830) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1022424878693253158) (lf 5973352521) (lf 5973352521)) (node (lf 7449731119) (lf 7969786155846221561878) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 1015813) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 119859250413626) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 6789068428839538032652) (lf 14027432137) (lf 14027432137)) (node (lf 3227907) (lf 6936804522011184791584) (lf 3227907) (lf 3227907))) (node (node (lf 10805780631) (lf 119854284357660) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855654) (lf 14362329174) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549287205854937160) (lf 6124985643284297842702) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3424567) (lf 990899681972748336) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 963864884029079596) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 1022431474689376278) (lf 14161584323) (lf 14161584323)) (node (lf 1621357445216010280) (lf 6936723450620822208532) (lf 1621357445216010280) (lf 1621357445216010280))) (node (node (lf 11476787339) (lf 11678031918) (lf 11476787339) (lf 11476787339)) (node (lf 11745452195) (lf 837768495059386420) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1022420481854636088) (lf 6107553867) (lf 6107553867)) (node (lf 2056437) (lf 6493974574551758274586) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 94566456066076) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 117661435084876) (lf 11879702701) (lf 11879702701)) (node (lf 14430134467) (lf 6936669403027247153164) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 7674728328156437577760) (lf 3260685) (lf 3260685))) (node (node (lf 10404368996933625331722) (lf 94568604221484) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 94905178124558541550665754) (lf 15436071014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820241098) (lf 7010483402019495477262) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3547567) (lf 7674728343549600366652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 126452897726469) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 963864886713696300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840344261) (lf 138003474497562) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958091) (lf 7969840197942238478356) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 954865384510095418) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 12080611380) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 124809335242812) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389566565) (lf 7674692296060883664922) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136316053) (lf 102258474139676) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824099) (lf 1035945568885194830) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 7674584201973245181964) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 7674692301558441803812) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 102265185501242) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 846753702403866636) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832836817) (lf 6936768483318561112078) (lf 14832836817) (lf 14832836817)) (lf 3457357))) (node (node (node (lf 204817) (lf 1105948) (lf 204817) (lf 204817)) (node (lf 8486285992611741450374) (lf 95662746550318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 138003474546720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389501005) (lf 7010483406417541988374) (lf 8389501005) (lf 8389501005))) (node (node (lf 783705509597364358) (lf 981902375571374166) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8707709976289488437388) (lf 125351842578486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 5903597691702104670220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577773782) (lf 6494001599448057430048) (lf 16577773782) (lf 16577773782))) (node (node (lf 7895918115861830975622) (lf 13690830876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 981901274516242516) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 990893082486964236) (lf 5839052823) (lf 5839052823)) (node (lf 3326245) (lf 990895283255083046) (lf 3326245) (lf 3326245))) (node (node (lf 87421577519247) (lf 981901277603250260) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 1022418280012775438) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 6493929535256949604372) (lf 1892579) (lf 1892579)) (lf 3359067)))) (node (node (node (node (lf 155655) (lf 3457387) (lf 155655) (lf 155655)) (node (lf 1319057) (lf 6862972516317008347180) (lf 1319057) (lf 1319057)) (node (lf 1548465) (lf 1022431474555158548) (lf 1548465) (lf 1548465)) (node (lf 1108012517094375590) (lf 7010483405318030360596) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1646761) (lf 810742499852582956) (lf 1646761) (lf 1646761)) (node (lf 12416589993) (lf 1035923580129165358) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 124809335062566) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510795824) (lf 7010609507207108591638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 1089662) (lf 14026940557) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 12483166266) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 7674512144379207122956) (lf 5839167571) (lf 5839167571)) (node (lf 3449251) (lf 990893083829141536) (lf 3449251) (lf 3449251))) (node (node (lf 12416393365) (lf 15435874332) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 126458467762266) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549287205854838808) (lf 7010429358823966933006) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3277113) (lf 990906279042613296) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 94566456148012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1022407285701640218) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 6936768486617095995412) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 1035926879402246196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 98963563331636) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 1022435875017654328) (lf 13758980235) (lf 13758980235)) (node (lf 2056439) (lf 7674566195271317061658) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 95665967710236) (lf 12013756563) (lf 12013756563)) (node (lf 11879686313) (lf 981896877275037772) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 990876589812301836) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 7969885240535582031904) (lf 3260687) (lf 3260687))) (node (node (lf 120407194820747) (lf 95668115734574) (lf 120407194820747) (lf 120407194820747)) (node (lf 105016045559963) (lf 138001326563388) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020317460381850) (lf 7969714093854136991758) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227973) (lf 7674728344649111994430) (lf 3227973) (lf 3227973)))) (node (node (node (lf 188423) (lf 95666571690012) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 126455380754476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 1022413883174158368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056395) (lf 7305793440084505690132) (lf 2056395) (lf 2056395))) (node (node (lf 918828891447050372) (lf 13690830853) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 12482723894) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 124809335259198) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443547861) (lf 990899680496353306) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087049461892) (lf 442396) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538930286629) (lf 119854284357710) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206549) (lf 6936723446222775697420) (lf 134705007206549) (lf 134705007206549)) (node (lf 3277083) (lf 990896382632509476) (lf 3277083) (lf 3277083))) (node (node (lf 33537319477269) (lf 954875281792467020) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 1022425976460066828) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832771233) (lf 990893082621181966) (lf 14832771233) (lf 14832771233)) (lf 3211601))) (node (node (node (lf 598041) (lf 10604290102) (lf 598041) (lf 598041)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 846766896543399972) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676909) (lf 990879889018322966) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 119854284357639) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 8322416694) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 6789041407241773760524) (lf 5436465167) (lf 5436465167)) (node (lf 1007675) (lf 7231871362397781671968) (lf 1007675) (lf 1007675))) (node (node (lf 1253401) (lf 125351037091868) (lf 1253401) (lf 1253401)) (node (lf 6936804533563976614036) (lf 116556689178708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 7969840193544191967244) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260711) (lf 7674674293757002055728) (lf 3260711) (lf 3260711))) (node (node (lf 7010483411371519295630) (lf 14362591318) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 1022425976594284558) (lf 12819325103) (lf 12819325103)) (node (lf 6778560549) (lf 990874391325884436) (lf 6778560549) (lf 6778560549)) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 810742496161595436) (lf 11208532131) (lf 11208532131)) (node (lf 1515681) (lf 1022401787874983958) (lf 1515681) (lf 1515681)) (node (lf 6913040425) (lf 7969714097152671875092) (lf 6913040425) (lf 6913040425))) (node (node (lf 1812045835) (lf 11543814188) (lf 1812045835) (lf 1812045835)) (node (lf 3959791659) (lf 95665968349230) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 846773495223779376) (lf 14564335817) (lf 14564335817)) (node (lf 958515) (lf 990895282181341206) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 102265185058844) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 102263038115898) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 6493929530858903093260) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 7969840204539308245024) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 1032220) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 14630764634) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 6124994650483552600078) (lf 14564384969) (lf 14564384969)) (node (lf 3440955) (lf 990895284463042616) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 918828889500385324) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926090784102505085681668) (lf 1022418280818081818) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 990888684977258516) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42333143965709) (lf 102263507337270) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538393350181) (lf 117659824472116) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 1022424880169648188) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 6494001596149522546714) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 954862082686615580) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 6936696424625011425292) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195157) (lf 990910676015448096) (lf 3195157) (lf 3195157))) (node (node (lf 837756402512576650) (lf 12080889908) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 102816351084699) (lf 1022398488668962828) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 7305649321597894688782) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 7969930296323065118788) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 8925921308) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 11543756844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1022420480244023328) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 990910675210141716) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 7516831749) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304812884133) (lf 117653516173366) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 124809335308356) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023543) (lf 6125057710773940551712) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 102259816349724) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025198314593337380) (lf 15301640270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 6789194529629104635916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244321) (lf 7674638259462424887334) (lf 3244321) (lf 3244321))) (node (node (lf 10478020867438799962124) (lf 13691502668) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570745373) (lf 138003474382860) (lf 68723570745373) (lf 68723570745373)) (node (lf 1777825) (lf 990895281644470286) (lf 1777825) (lf 1777825)) (lf 3342673))) (node (node (node (lf 1253511) (lf 116558836850772) (lf 1253511) (lf 1253511)) (node (lf 335911) (lf 11677581358) (lf 335911) (lf 335911)) (node (lf 1646665) (lf 1022425978070679588) (lf 1646665) (lf 1646665)) (node (lf 8523751535) (lf 7231871356900223533078) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 1035953267547095140) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 112162668904506) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 7969633027961332547596) (lf 1712209) (lf 1712209)) (node (lf 14020088513050675347516) (lf 990883188224344096) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893719) (lf 8456355868) (lf 5972893719) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 119861129461846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 990899679556829196) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522861) (lf 7305757426680649449520) (lf 3522861) (lf 3522861))) (node (node (lf 855771900802154638) (lf 119857371643994) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819341489) (lf 1022399588717477908) (lf 12819341489) (lf 12819341489)) (node (lf 1099008066820260036) (lf 6493947549655459119124) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 810742499248603180) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1022418280549646358) (lf 4765294659) (lf 4765294659)) (node (lf 7584129065) (lf 7231862348601457147924) (lf 7584129065) (lf 7584129065))) (node (node (lf 10403029131) (lf 837765197128482862) (lf 10403029131) (lf 10403029131)) (node (lf 11745468587) (lf 837768491972378676) (lf 11745468587) (lf 11745468587)) (node (lf 5167996995) (lf 1022431476434206768) (lf 5167996995) (lf 5167996995)) (node (lf 811059) (lf 7969876227838769135638) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 94563234840604) (lf 3422724115) (lf 3422724115)) (node (lf 91882494582086001678942224) (lf 112158642389068) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698586323) (lf 5903651734897633214476) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 7674701306558673305632) (lf 3326217) (lf 3326217))) (node (node (lf 32437539397643) (lf 94568603828268) (lf 32437539397643) (lf 32437539397643)) (node (lf 34638710399019) (lf 125352782200932) (lf 34638710399019) (lf 34638710399019)) (node (lf 977398781112287384) (lf 6125039686479826386958) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162431) (lf 7969876246530466807864) (lf 3162431) (lf 3162431)))) (node (node (node (lf 303109) (lf 3441023) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 981879282807193644) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289283) (lf 1022425977399590938) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941707) (lf 990893083023835156) (lf 1941707) (lf 1941707))) (node (node (lf 81000834017446539126980612) (lf 119855693643830) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 126455917625396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 1022431477239513148) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859763) (lf 7674638252865355120666) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 1035926877187244060) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840787) (lf 13691240524) (lf 3959840787) (lf 3959840787)) (node (lf 119311307530389) (lf 990879888347234316) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326229) (lf 7969786163542802956324) (lf 3326229) (lf 3326229))) (node (node (lf 981886983751221386) (lf 119857371365430) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 1022407284762116108) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523571279) (lf 7231871352502177021966) (lf 8523571279) (lf 8523571279)) (lf 3293511))) (node (node (node (lf 204807) (lf 125353386082332) (lf 204807) (lf 204807)) (node (lf 127004935774371) (lf 98967723868206) (lf 127004935774371) (lf 127004935774371)) (node (lf 98530627489893313900199942) (lf 1022425977802244128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194605) (lf 6125039690877872898070) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938927759) (lf 638983) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488486564) (lf 1035945568885194806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 1022435876628267088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798679) (lf 7010501426313609642016) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 102263037575196) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996995733) (lf 1015886) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 7969786150348663422988) (lf 1761367) (lf 1761367)) (node (lf 3195173) (lf 990893084231794726) (lf 3195173) (lf 3195173))) (node (node (lf 105014166282395) (lf 1294414) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685058221) (lf 1022405085873045518) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 7969885230639977381902) (lf 843875) (lf 843875)) (lf 3227993))) (node (node (node (lf 1253509) (lf 10604306544) (lf 1253509) (lf 1253509)) (node (lf 3825606697) (lf 963865986091106350) (lf 3825606697) (lf 3825606697)) (node (lf 598087) (lf 1022413883576811558) (lf 598087) (lf 598087)) (node (lf 7449927759) (lf 990883187553255446) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 15435874309) (lf 5436088337) (lf 5436088337)) (node (lf 97318524477583) (lf 954865383100809274) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 5903624713299868942348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711436585663037500) (lf 7231916398394055458848) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825475609) (lf 1026938369496236060) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 126458199326806) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108004270018969750) (lf 7969930265536739541004) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260721) (lf 7674701315354766327856) (lf 3260721) (lf 3260721))) (node (node (lf 1297054836503805968) (lf 125354929782884) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819308705) (lf 1022407285298987028) (lf 12819308705) (lf 12819308705)) (node (lf 9003074083391570215076) (lf 7674539170375017906196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 1294462) (lf 10805829785) (lf 10805829785)) (node (lf 12685090977) (lf 1022420479438716948) (lf 12685090977) (lf 12685090977)) (node (lf 135805189808295) (lf 6493974571253223391252) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646737) (lf 10604290174) (lf 1646737) (lf 1646737)) (node (lf 12416524455) (lf 8486529190285791756334) (lf 12416524455) (lf 12416524455)) (node (lf 663625) (lf 1022425978204897318) (lf 663625) (lf 663625)) (node (lf 16040911023) (lf 6936804516513626652694) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 1089660) (lf 14026940559) (lf 14026940559)) (node (lf 131404458745999) (lf 1026922977138868282) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 6936642381429482881036) (lf 14027432081) (lf 14027432081)) (node (lf 3260675) (lf 7010591498306157215776) (lf 3260675) (lf 3260675))) (node (node (lf 12416393367) (lf 14630469660) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 117656200904790) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691760790363645214744) (lf 6493920524759159963662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178809) (lf 7674737344151785357360) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 981879282806997036) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1022435872735952918) (lf 13624729795) (lf 13624729795)) (node (lf 909421) (lf 7010510426915794632724) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 98964972421172) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 837768495193604148) (lf 12550791339) (lf 12550791339)) (node (lf 5302214667) (lf 1022424879901212728) (lf 5302214667) (lf 5302214667)) (node (lf 2007267) (lf 6789122479731647971354) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 95661135872028) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526737) (lf 963882478765523020) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 7010456379322219577356) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 7969876233336327274528) (lf 3162383) (lf 3162383))) (node (node (lf 102815008776339) (lf 95668115456046) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550600218) (lf 1015920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867820241050) (lf 7231844330904412749838) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3359043) (lf 7969885255928744820796) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1613957) (lf 9060614149) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 981879285088993324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 1022407286104293408) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958059) (lf 990895282047123476) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 963872583899070522) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 12080627764) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 138003474776124) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566549) (lf 7969840201240773361690) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 117653515976732) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824083) (lf 117655261069390) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771093) (lf 7969732107153134878732) (lf 134704738771093) (lf 134704738771093)) (node (lf 3293463) (lf 7969840206738331500580) (lf 3293463) (lf 3293463))) (node (node (lf 33537051025429) (lf 12483543098) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 1022420478901846028) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810649) (lf 7305703364793423233038) (lf 1810649) (lf 1810649)) (lf 3490125))) (node (node (node (lf 335889) (lf 94568604295212) (lf 335889) (lf 335889)) (node (lf 1035920284480454790) (lf 963865983540707374) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118210990497987) (lf 1022408385884373028) (lf 118210990497987) (lf 118210990497987)) (node (lf 8389500973) (lf 7231844335302459260950) (lf 8389500973) (lf 8389500973))) (node (node (lf 783713206245908614) (lf 14362001413) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1433647) (lf 15301640246) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 6051171644292049518604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1024123) (lf 6789149504627947126816) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 112158642372636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025317) (lf 125358553464916) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 7010609501709550452748) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162407) (lf 7674701309857208188966) (lf 3162407) (lf 3162407))) (node (node (lf 105014032031895) (lf 14228373588) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705583) (lf 846754801915494414) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 6789077440436839301140) (lf 1859779) (lf 1859779)) (lf 3391835)))) (node (node (node (node (lf 286727) (lf 3506539) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 95669054717996) (lf 1335331) (lf 1335331)) (node (lf 1548449) (lf 1022435872601735188) (lf 1548449) (lf 1548449)) (node (lf 9076870067985174806694) (lf 7231844334202947633172) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379454317793767374980) (lf 94566925910060) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 828759099802173604) (lf 11677859886) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14564270279) (lf 1022418282294476848) (lf 14564270279) (lf 14564270279)) (node (lf 974965) (lf 7305757412386998288406) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 1032199) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 102262903799866) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107603027) (lf 7969660049559096819724) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 7010609512704666730528) (lf 3514795) (lf 3514795))) (node (node (lf 14563877013) (lf 917532) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 14630649946) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549287205720621080) (lf 7231790287708884205582) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3309881) (lf 7010609525898806263864) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 102266124582956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 55530505150531) (lf 1022408385213284378) (lf 55530505150531) (lf 55530505150531)) (node (lf 909355) (lf 7010555462912068419604) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 12080021509) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 12080234548) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 124809335210040) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 7969714100451206758426) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 98959670804508) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 981896877409255500) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 6125039685380314759180) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293455) (lf 990900780410650656) (lf 3293455) (lf 3293455))) (node (node (lf 120409073901723) (lf 11678236718) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648923) (lf 124807724097604) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 990879888481452046) (lf 14832853205) (lf 14832853205)) (node (lf 3260741) (lf 7969876249829001691198) (lf 3260741) (lf 3260741)))) (node (node (node (lf 319495) (lf 98964972404764) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 11543642156) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1130500274231050272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056363) (lf 7969876226739257507860) (lf 2056363) (lf 2056363))) (node (node (lf 918828891648401540) (lf 13691297868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577765) (lf 102262903357494) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1022425980218163268) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547829) (lf 990900780007997466) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087250813060) (lf 8321941532) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538930286613) (lf 14630469710) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470204565) (lf 7010510422517748121612) (lf 134704470204565) (lf 134704470204565)) (node (lf 3490077) (lf 990906278237306916) (lf 3490077) (lf 3490077))) (node (node (lf 33537319477261) (lf 963882481047224396) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 1022431474018287628) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810593) (lf 7305757407988951777294) (lf 1810593) (lf 1810593)) (lf 3244369))) (node (node (node (lf 598057) (lf 10604306486) (lf 598057) (lf 598057)) (node (lf 2751782949) (lf 837765196524503086) (lf 2751782949) (lf 2751782949)) (node (lf 1035937878814244998) (lf 1022420480512458788) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906480301) (lf 6125057705276382412822) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 14630469637) (lf 2214731791) (lf 2214731791)) (node (lf 61026184060967) (lf 1015862) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302214727) (lf 6936615359831718608908) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 7305658338692754096160) (lf 2056411) (lf 2056411))) (node (node (lf 1677910037) (lf 126450682937372) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 14228095060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 990895281510252556) (lf 135804250415255) (lf 135804250415255)) (node (lf 3309863) (lf 990893084902883376) (lf 3309863) (lf 3309863))) (node (node (lf 720663361889681550) (lf 117658348388438) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819325087) (lf 1022431474152505358) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076771388835266596) (lf 5903651739295679725588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 3506545) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 7896017206044386557996) (lf 11476967587) (lf 11476967587)) (node (lf 1450145) (lf 1022405086409916438) (lf 1450145) (lf 1450145)) (node (lf 7584145481) (lf 990879888884105236) (lf 7584145481) (lf 7584145481))) (node (node (lf 2885787659) (lf 810743599364210734) (lf 2885787659) (lf 2885787659)) (node (lf 3959808043) (lf 837768490630168628) (lf 3959808043) (lf 3959808043)) (node (lf 972891882211819716) (lf 1130506872374657072) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974899) (lf 7674701301061115166742) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 117658348077084) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 963882476215320652) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151171) (lf 6936651388628737638412) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 990895282852429856) (lf 3227913) (lf 3227913))) (node (node (lf 7969822190145161576596) (lf 8456732700) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 119855224160346) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 6936651389728249266190) (lf 14564384921) (lf 14564384921)) (node (lf 3473723) (lf 7674701319752812838968) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 112161729380396) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 846761398985261082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 6936804515414115024916) (lf 1958125) (lf 1958125))) (node (node (lf 42334217805837) (lf 112159112134710) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 963869284625989684) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 891816086956720188) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 7010510430214329516058) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 963869282075574300) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 13691125836) (lf 3959873587) (lf 3959873587)) (node (lf 12544308434414017740820) (lf 7010483400919983849484) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227925) (lf 6789194542823244169252) (lf 3227925) (lf 3227925))) (node (node (lf 981871590588432522) (lf 98966650716212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9224227824150620029098) (lf 1022399588180606988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510666338508) (lf 6494001589552452780046) (lf 121510666338508) (lf 121510666338508)) (node (lf 3211591) (lf 990906280384790596) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 102263507337244) (lf 1368199) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 94566456721452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151028807) (lf 1022421579755667488) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194661) (lf 6125012669280108625942) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593089371192508422) (lf 7516831751) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 639030) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1022431477910601798) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 6493992592248802672672) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 981886979388424220) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 15435874382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 6936768482219049484300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277089) (lf 990888686185218086) (lf 3277089) (lf 3277089))) (node (node (lf 10478020865789331144716) (lf 112160790249548) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685107381) (lf 1022398488803180558) (lf 12685107381) (lf 12685107381)) (node (lf 1712289) (lf 990896381156114446) (lf 1712289) (lf 1712289)) (lf 3424597))) (node (node (node (lf 1384583) (lf 117658348478550) (lf 1384583) (lf 1384583)) (node (lf 3288670245) (lf 95665967972398) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 1022431475628900388) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 7305658333195195957270) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 15301640197) (lf 3288473613) (lf 3288473613)) (node (lf 97318524510375) (lf 963872580610670650) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523156041) (lf 990869992742436876) (lf 44535523156041) (lf 44535523156041)) (node (lf 1711436586065756220) (lf 6789194540624220913696) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2214797333) (lf 116555749425180) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 981902374833176662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 7674737324360576057356) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3457327) (lf 7674692308155511570480) (lf 3457327) (lf 3457327))) (node (node (lf 855771350710796430) (lf 119857371660378) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819341473) (lf 1022401787740766228) (lf 12819341473) (lf 12819341473)) (node (lf 1099008066820260004) (lf 6789095454835348815892) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 810742499382820908) (lf 12013887651) (lf 12013887651)) (node (lf 97322144410151951708749891) (lf 846759199962005526) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13282160192310947151912) (lf 7674584206371291693076) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 11476770955) (lf 918829990421299246) (lf 11476770955) (lf 11476770955)) (node (lf 11611234467) (lf 8043618184630142189620) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 1022435874480783408) (lf 6107537483) (lf 6107537483)) (node (lf 679987) (lf 7969930271034297679894) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 1035922479140667420) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 116561923440716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14295916739) (lf 6125012663782550487052) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 7969849211738563002400) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 963864888861179948) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399003) (lf 15301836900) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 6493974567954688507918) (lf 1794139) (lf 1794139)) (node (lf 3244351) (lf 990906279579484216) (lf 3244351) (lf 3244351)))) (node (node (node (lf 565253) (lf 3473791) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 116559775957036) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311491) (lf 1022431474957811738) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941675) (lf 7010609506107596963860) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017453136398098436) (lf 125353251864630) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421238059478307651596) (lf 12080513076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 972880880249536572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 990888685379911706) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237060) (lf 98963563118620) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550840499) (lf 963886874261880910) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237829) (lf 6789140486433576091660) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162391) (lf 990888686051000356) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 10604118070) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227823600260169882) (lf 1022408384273760268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523538511) (lf 7305658328797149446158) (lf 8523538511) (lf 8523538511)) (lf 3342663))) (node (node (node (lf 598023) (lf 126452897726492) (lf 598023) (lf 598023)) (node (lf 127005338443943) (lf 810743598760230958) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1022431475360464928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 6493974572352735019030) (lf 8389501029) (lf 8389501029))) (node (node (lf 96217938911371) (lf 1026937272199315540) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707655931444491223180) (lf 14362001462) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 124809335406672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986798647) (lf 7674584212968361459744) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171548823) (lf 112155421147164) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 1032270) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401671) (lf 990888684440387596) (lf 5973401671) (lf 5973401671)) (node (lf 3227941) (lf 7010609516003201613862) (lf 3227941) (lf 3227941))) (node (node (lf 88521357582479) (lf 10604216398) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916332548268) (lf 1022407284896333838) (lf 103916332548268) (lf 103916332548268)) (node (lf 811075) (lf 990900779202691086) (lf 811075) (lf 811075)) (lf 3277145))) (node (node (node (lf 1384581) (lf 1294341) (lf 1384581) (lf 1384581)) (node (lf 401449) (lf 963865986225324078) (lf 401449) (lf 401449)) (node (lf 5436416069) (lf 1022418281623388198) (lf 5436416069) (lf 5436416069)) (node (lf 7449927727) (lf 6936768487716607623190) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 15435874311) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155279) (lf 116560715481146) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553901283135817486237712) (lf 6051198665889813790732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 14093884496544902529086) (lf 7674638256163890004000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972959257) (lf 1035945568885194780) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 14362214486) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 990906276626694156) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309873) (lf 990896383437815856) (lf 3309873) (lf 3309873))) (node (node (lf 158331889221656) (lf 15436333158) (lf 158331889221656) (lf 158331889221656)) (node (lf 1564857) (lf 1022408384810631188) (lf 1564857) (lf 1564857)) (node (lf 1892455) (lf 7969687075554907602964) (lf 1892455) (lf 1892455)) (lf 3178857))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 548869) (lf 548869)) (node (lf 10805829777) (lf 10604232828) (lf 10805829777) (lf 10805829777)) (node (lf 1548473) (lf 1022424877485293588) (lf 1548473) (lf 1548473)) (node (lf 1108016365720846534) (lf 6789122476433113088020) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1384601) (lf 10604306558) (lf 1384601) (lf 1384601)) (node (lf 11879653541) (lf 125356003328046) (lf 11879653541) (lf 11879653541)) (node (lf 729161) (lf 1022431475763118118) (lf 729161) (lf 729161)) (node (lf 16040902830) (lf 7674674279463350894614) (lf 16040902830) (lf 16040902830))) (node (node (lf 10805715085) (lf 1015815) (lf 10805715085) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 125356808634426) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912656949392) (lf 7010429357724455305228) (lf 114912656949392) (lf 114912656949392)) (node (lf 3326211) (lf 7674674284960909033504) (lf 3326211) (lf 3326211))) (node (node (lf 14563877015) (lf 119855223881756) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 8486529214475047567450) (lf 1515577) (lf 1515577)) (node (lf 1549287205854937112) (lf 6789068429939049660430) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3211577) (lf 990900781484392496) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 11543167020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 124809334931478) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 990883187419037716) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 98965106835508) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 1022425979412856888) (lf 13758980291) (lf 13758980291)) (node (lf 2007251) (lf 6936696432321592819738) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 95665028186140) (lf 10403111059) (lf 10403111059)) (node (lf 11879702697) (lf 963882478899740748) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 7674539165976971395084) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 990899680899006496) (lf 3211535) (lf 3211535))) (node (node (lf 120407194820755) (lf 963865988372807726) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178115550791936065562) (lf 1032304) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020867820175514) (lf 7305631307199385174030) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3178821) (lf 990906279847919676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 94566925828124) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 981879285223211052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 1130493677161185312) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859787) (lf 7674701299961603538964) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 12482723845) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059277) (lf 98964503232564) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 1022424880303865918) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566517) (lf 990895282449776666) (lf 8389566517) (lf 8389566517))) (node (node (lf 954846693886673028) (lf 119852807667740) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 837768498751226002) (lf 14362001486) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134705007206597) (lf 990882087370522636) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326231) (lf 990895283120865316) (lf 3326231) (lf 3326231))) (node (node (lf 33537051025421) (lf 102265185599546) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 1022421578413490188) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832836769) (lf 7674638246268285353998) (lf 14832836769) (lf 14832836769)) (lf 3457359))) (node (node (node (lf 598033) (lf 95668115922990) (lf 598033) (lf 598033)) (node (lf 1035923583082487942) (lf 11677384750) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 1022413883442593828) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315497005) (lf 7674566193072293806102) (lf 7315497005) (lf 7315497005))) (node (node (lf 783713206178758790) (lf 14362386518) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189349415) (lf 15435874358) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465223) (lf 6124958620587021942796) (lf 5436465223) (lf 5436465223)) (node (lf 1040507) (lf 6936723457217891975200) (lf 1040507) (lf 1040507))) (node (node (lf 963857191877664902) (lf 117653516173340) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 134702591025301) (lf 126458065109076) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 7231970430594467725324) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211559) (lf 990896382766727206) (lf 3211559) (lf 3211559))) (node (node (lf 105014032031887) (lf 981902377114878038) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672815) (lf 1022420479036063758) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 6936651393026784149524) (lf 1859747) (lf 1859747)) (lf 3473755)))) (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 783720901618548780) (lf 2617548835) (lf 2617548835)) (node (lf 12416589985) (lf 124809334915092) (lf 12416589985) (lf 12416589985)) (node (lf 7584145509) (lf 7305631310497920057364) (lf 7584145509) (lf 7584145509))) (node (node (lf 1138699) (lf 954857687928700972) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 11677958190) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 846773493613166640) (lf 14027399365) (lf 14027399365)) (node (lf 958563) (lf 7674692293861860409366) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 1106046) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 12483264570) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933443) (lf 990873291277369356) (lf 5704933443) (lf 5704933443)) (node (lf 3383707) (lf 7231970441589584003104) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 8456634396) (lf 12416458905) (lf 12416458905)) (node (lf 1405154423445192728) (lf 119855224062042) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14564384981) (lf 7969660050658608447502) (lf 14564384981) (lf 14564384981)) (node (lf 3359035) (lf 7674692312553558081592) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 837764097012875308) (lf 95119098552483) (lf 95119098552483)) (node (lf 46734412161093) (lf 1022413882771505178) (lf 46734412161093) (lf 46734412161093)) (node (lf 811051) (lf 7305703368091958116372) (lf 811051) (lf 811051))) (node (node (lf 42333143932939) (lf 12080685108) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055131685) (lf 8412670159695316156468) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504331) (lf 855787289937690684) (lf 14698504331) (lf 14698504331)) (node (lf 2023635) (lf 990879889286758426) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 918833285130780700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 1026932872743518284) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972254741) (lf 6493974566855176880140) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 7969930276531855818784) (lf 3326223) (lf 3326223))) (node (node (lf 120409073868947) (lf 837768497341087796) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 1022395190134030348) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 6125057700878335901710) (lf 14832853197) (lf 14832853197)) (node (lf 3293509) (lf 7674737355146901635140) (lf 3293509) (lf 3293509)))) (node (node (node (lf 581639) (lf 98959536390151) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 94566456623148) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 1022418281220735008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1663147) (lf 990900779605344276) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 13691314252) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 102263037575222) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301325) (lf 1022431477776384068) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443416757) (lf 990906277566218266) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 8456159260) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 119855089664078) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 7674593209172499939340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178785) (lf 6789194543922755797030) (lf 3178785) (lf 3178785))) (node (node (lf 33537050976269) (lf 981896879556739148) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 1022435872064864268) (lf 68723570810925) (lf 68723570810925)) (node (lf 1777873) (lf 7674692289463813898254) (lf 1777873) (lf 1777873)) (lf 3260753))) (node (node (node (lf 79791760605869320014184452) (lf 102265185689658) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288670247) (lf 963865983540903982) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 1022421580024102948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307430383788) (lf 6494001593950499291158) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3288473615) (lf 14630821978) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994319) (lf 1032246) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302181903) (lf 7010402336126691033100) (lf 5302181903) (lf 5302181903)) (node (lf 2056379) (lf 7674593220167616217120) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 7516831772) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 14228111444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 7674701295563557027852) (lf 118211661586583) (lf 118211661586583)) (node (lf 3440941) (lf 7010609521500759752752) (lf 3440941) (lf 3440941))) (node (node (lf 855771900802187414) (lf 117658348404822) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819226783) (lf 1022435872199081998) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 6051225691885624573972) (lf 134706081079461) (lf 134706081079461)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 8043591158634331406380) (lf 12013838499) (lf 12013838499)) (node (lf 855787295642878112) (lf 1022407285433204758) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 7584145449) (lf 6789140490831622602772) (lf 7584145449) (lf 7584145449))) (node (node (lf 1812062219) (lf 95661135872005) (lf 1812062219) (lf 1812062219)) (node (lf 3959775267) (lf 12080037940) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 1022424879364341808) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 990896381692985366) (lf 1007667) (lf 1007667))) (node (node (lf 1543675923) (lf 1294364) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688721) (lf 981896874993238092) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839151123) (lf 7010438364923710062604) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 7231979448788838760480) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 810742501530304556) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 126459138850916) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368585) (lf 6936669404126758780942) (lf 14564368585) (lf 14564368585)) (node (lf 3506491) (lf 990896383974686776) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 125905692565667) (lf 918828890305691692) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115941660810297348) (lf 1022420479841370138) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941731) (lf 7674674278363839266836) (lf 1941731) (lf 1941731))) (node (node (lf 80999653353768227677749252) (lf 8926117942) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 119858847760436) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 1022425979681292348) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 990883187821690906) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 981883680853491740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405347) (lf 112158642667596) (lf 3691405347) (lf 3691405347)) (node (lf 12544308436063486509076) (lf 7674566187574735667212) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277077) (lf 6936768495413189017636) (lf 3277077) (lf 3277077))) (node (node (lf 981886983952621714) (lf 112160789856310) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 1022401787203895308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107619407) (lf 6789149494732342476814) (lf 6107619407) (lf 6107619407)) (node (lf 3227975) (lf 990906280519008326) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 116557158711324) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 6862999539014284247086) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687899719) (lf 1022424878290599968) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389533805) (lf 7010456384819777716246) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 638981) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130304812884109) (lf 14227767350) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 1022435875957178438) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800663) (lf 6789140497428692369440) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044238889312262) (lf 102262098051100) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101716973740197) (lf 126452293746766) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 7010555458514021908492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326241) (lf 6936804525309719674918) (lf 3326241) (lf 3326241))) (node (node (lf 88521357615255) (lf 112160790265932) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107373) (lf 1022399588314824718) (lf 12685107373) (lf 12685107373)) (node (lf 120960776274080) (lf 7305793436785970806798) (lf 120960776274080) (lf 120960776274080)) (lf 3178841))) (node (node (node (lf 1646727) (lf 119857371734106) (lf 1646727) (lf 1646727)) (node (lf 3825541157) (lf 116559910174766) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1022435873675477028) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 7674593214670058078230) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 15301910628) (lf 5435957261) (lf 5435957261)) (node (lf 97318524510351) (lf 12482887738) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 5534689831825006821388) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711436586065690684) (lf 6936768493214165762080) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3825410069) (lf 14227767324) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796951) (lf 8486529212276024311894) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004270019068054) (lf 7969885229540465754124) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178801) (lf 7969840213335401267248) (lf 3178801) (lf 3178801))) (node (node (lf 1318945) (lf 1035953269224816740) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 720657310883774484) (lf 1564861) (lf 1564861)) (node (lf 1062975421309026468) (lf 6936669407425293664276) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457381)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 837764092583657516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1022424877619511318) (lf 13356277955) (lf 13356277955)) (node (lf 1621351947657871400) (lf 990882087907393556) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 13624254603) (lf 954858787440328750) (lf 13624254603) (lf 13624254603)) (node (lf 12550774955) (lf 837768494254080052) (lf 12550774955) (lf 12550774955)) (node (lf 5167996939) (lf 124809335144496) (lf 5167996939) (lf 5167996939)) (node (lf 111830139851395718072385586) (lf 990906277297782806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 94565516541980) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 8043744298613848326220) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14295916691) (lf 6493947545257412608012) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 990896382364074016) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 11544018988) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576115755) (lf 15301853284) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696388194831515674) (lf 6789122473134578204686) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277119) (lf 7674701321951836094524) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 125906229469349) (lf 8043744281021662281772) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182403) (lf 1022435873004388378) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958115) (lf 7231970434992514236436) (lf 1958115) (lf 1958115))) (node (node (lf 95117487743115) (lf 442373) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 98964368916532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082885) (lf 1022435875286089788) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056518695862450) (lf 6936804518712649908250) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190675) (lf 12080021532) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 981902372551442510) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237781) (lf 6936714439023520940044) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211543) (lf 7674674287159932289060) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 1294390) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548349) (lf 1022413881831981068) (lf 1548349) (lf 1548349)) (node (lf 192420575363150) (lf 7969741115451901263886) (lf 192420575363150) (lf 192420575363150)) (lf 3375437))) (node (node (node (lf 204805) (lf 1089564) (lf 204805) (lf 204805)) (node (lf 127005338427555) (lf 810743598894448686) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 1022435873407041568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 6789122477532624715798) (lf 7315693645) (lf 7315693645))) (node (node (lf 6420178585566483398790) (lf 14227767301) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486540) (lf 14630469686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 124809335472216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986667575) (lf 7969732118148251156512) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 963882476215304220) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447589) (lf 8456732750) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401623) (lf 6936804511016068513804) (lf 5973401623) (lf 5973401623)) (node (lf 3260709) (lf 7674692302657953431590) (lf 3260709) (lf 3260709))) (node (node (lf 105014166282391) (lf 10604232782) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564735) (lf 1022408384407977998) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 990906276760911886) (lf 811043) (lf 811043)) (lf 3293529))) (node (node (node (lf 1646725) (lf 1294469) (lf 1646725) (lf 1646725)) (node (lf 466985) (lf 119858445107246) (lf 466985) (lf 466985)) (node (lf 5973286981) (lf 846767996055027750) (lf 5973286981) (lf 5973286981)) (node (lf 8523735119) (lf 7231916392896497319958) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 1089648) (lf 9731956877) (lf 9731956877)) (node (lf 96218744414351) (lf 8043744288718243676218) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226540187664) (lf 6124985642184786214924) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3162371) (lf 7969786161343779700768) (lf 3162371) (lf 3162371))) (node (node (lf 5973155865) (lf 14362001436) (lf 5973155865) (lf 5973155865)) (node (lf 65424767508503) (lf 117656200806486) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 990910674673270796) (lf 1777753) (lf 1777753)) (node (lf 3424565) (lf 7674728336952530599984) (lf 3424565) (lf 3424565))) (node (node (lf 158331889221648) (lf 1294448) (lf 158331889221648) (lf 158331889221648)) (node (lf 1564849) (lf 1130500273425743892) (lf 1564849) (lf 1564849)) (node (lf 6912794663) (lf 990876590349172756) (lf 6912794663) (lf 6912794663)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3391851) (lf 90119) (lf 90119)) (node (lf 1319071) (lf 783720896786710572) (lf 1319071) (lf 1319071)) (node (lf 12685025441) (lf 1022425976996937748) (lf 12685025441) (lf 12685025441)) (node (lf 1108016365720846502) (lf 6936696429023057936404) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1646745) (lf 783720902088310828) (lf 1646745) (lf 1646745)) (node (lf 12416524453) (lf 126455514972206) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 1022435873809694758) (lf 13490512069) (lf 13490512069)) (node (lf 7583965233) (lf 990893083158052886) (lf 7583965233) (lf 7583965233))) (node (node (lf 11879456909) (lf 1032197) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (node (lf 3416479) (lf 7969822190140798730272) (lf 3416479) (lf 3416479))) (node (node (lf 10805780629) (lf 15301640220) (lf 10805780629) (lf 10805780629)) (node (lf 31339772813353) (lf 125358956118106) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 6936642382528994508814) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227961) (lf 7969930285327948841008) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 94566321930284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 1022405086678351898) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 6789194534027151147028) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 954862085975212084) (lf 13624369291) (lf 13624369291)) (node (lf 12550758563) (lf 1035926877187457076) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 1022431476971077688) (lf 14698520779) (lf 14698520779)) (node (lf 2007219) (lf 7010483408616565243930) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 11677319196) (lf 12013723795) (lf 12013723795)) (node (lf 11879702673) (lf 119860458373196) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 7969687071156861091852) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 7674737335355692335136) (lf 3244303) (lf 3244303))) (node (node (lf 102815008776331) (lf 981880386882322478) (lf 102815008776331) (lf 102815008776331)) (node (lf 94905178124557991190806554) (lf 1032316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224362949183415074970) (lf 7674566188674247294990) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195205) (lf 990910677894496316) (lf 3195205) (lf 3195205)))) (node (node (node (lf 122887) (lf 95666437472284) (lf 122887) (lf 122887)) (node (lf 8412526040113556504708) (lf 125355869110316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 1022408385615937568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859755) (lf 990896381558767636) (lf 1859755) (lf 1859755))) (node (node (lf 7527046280383705464964) (lf 12483338298) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 963872580610506806) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301381) (lf 1022431477373730878) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564565) (lf 990896381961420826) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230218758660702340) (lf 126450682740764) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 117656066375758) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 6789149493632830849036) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162395) (lf 7674701308757696561188) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 112160789872716) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 1022424876948422668) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810641) (lf 990888684574605326) (lf 1810641) (lf 1810641)) (lf 3178833))) (node (node (node (lf 335897) (lf 10603642885) (lf 335897) (lf 335897)) (node (lf 1035923583015338118) (lf 95665833558062) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 1022418281489170468) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676941) (lf 7969714098252183502870) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 917558) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 6493893502061884063756) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007707) (lf 7010510433512864399392) (lf 1007707) (lf 1007707))) (node (node (lf 963857191810515078) (lf 119852807864348) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103915996881045) (lf 14227996756) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 7674692288364302270476) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227943) (lf 6936804530807277813808) (lf 3227943) (lf 3227943))) (node (node (lf 105014031999119) (lf 1026938373388664918) (lf 105014031999119) (lf 105014031999119)) (node (lf 1432179320012849198) (lf 1022424877082640398) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1876069) (lf 7674521155976508391444) (lf 1876069) (lf 1876069)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 3422855203) (lf 6862999537914772619308) (lf 3422855203) (lf 3422855203)) (node (lf 1515697) (lf 138003474448404) (lf 1515697) (lf 1515697)) (node (lf 6913040457) (lf 7674566191972782178324) (lf 6913040457) (lf 6913040457))) (node (node (lf 1006739467) (lf 94565516541959) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 11677974574) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 1022420481317765168) (lf 14564270277) (lf 14564270277)) (node (lf 958547) (lf 7969840199041750106134) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 98966650126364) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 12483280954) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933395) (lf 6124994649384040972300) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 7674692299359418548256) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 1015836) (lf 14563942553) (lf 14563942553)) (node (lf 1405154423310975000) (lf 14630748250) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 119311441764505) (lf 990873291411587086) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391803) (lf 7969840217733447778360) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 837764097147093036) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042086981) (lf 1130500273828397082) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 7674638249566820237332) (lf 614443) (lf 614443))) (node (node (lf 42334217674763) (lf 12080701492) (lf 42334217674763) (lf 42334217674763)) (node (lf 26941055131661) (lf 116560312827956) (lf 26941055131661) (lf 26941055131661)) (node (lf 981896882577490058) (lf 882808887701962812) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 990882088310046746) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 98961281417244) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 125358016593996) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 6789122472035066576908) (lf 64327403610133) (lf 64327403610133)) (node (lf 3178773) (lf 990906277968871456) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868939) (lf 98966650617908) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 666609717308719116) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733455565) (lf 6936714440123032567822) (lf 121510733455565) (lf 121510733455565)) (node (lf 3342661) (lf 990900782826569796) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 98965106622492) (lf 1171591) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 11543740460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167501956) (lf 846764697520144416) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9224444023323630321834) (lf 990906277163565076) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 43433863553039) (lf 117656804573262) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915460010125) (lf 13690830902) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1022435875822960708) (lf 130306155323533) (lf 130306155323533)) (node (lf 134705476960436) (lf 990910675612794906) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10256632912558071889926) (lf 918836583665713180) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33538661720085) (lf 119855223881806) (lf 33538661720085) (lf 33538661720085)) (node (lf 8117540287063797563540) (lf 990883186882166796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3211553) (lf 6936768496512700645414) (lf 3211553) (lf 3211553))) (node (node (lf 10478020867438799962132) (lf 112160790151244) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570810909) (lf 124809334849548) (lf 68723570810909) (lf 68723570810909)) (node (lf 14564335777) (lf 7969840194643703595022) (lf 14564335777) (lf 14564335777)) (lf 3293521))) (node (node (node (lf 1187975) (lf 10604306510) (lf 1187975) (lf 1187975)) (node (lf 3825541159) (lf 981880382318821422) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575395639430) (lf 1022424878559035428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 6936723451720333836310) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 14630469639) (lf 5435957263) (lf 5435957263)) (node (lf 34637770711055) (lf 8456732726) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364581849158054887438) (lf 7674485122781442850828) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1711436586065756268) (lf 7969741125347505913888) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410071) (lf 639004) (lf 3825410071) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 981902374027870294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 990896381021896716) (lf 135804116066455) (lf 135804116066455)) (node (lf 3457325) (lf 7231970450385677025328) (lf 3457325) (lf 3457325))) (node (node (lf 855771900802187406) (lf 14631026778) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 105015911243935) (lf 124809334865934) (lf 105015911243935) (lf 105015911243935)) (node (lf 134705543946405) (lf 6125012668180596998164) (lf 134705543946405) (lf 134705543946405)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 98967589650476) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1022408384944848918) (lf 1597507) (lf 1597507)) (node (lf 7584129097) (lf 6936714443421567451156) (lf 7584129097) (lf 7584129097))) (node (node (lf 9597722763) (lf 95666437537838) (lf 9597722763) (lf 9597722763)) (node (lf 3959775243) (lf 98964502659124) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 1022425978875985968) (lf 5302231115) (lf 5302231115)) (node (lf 811091) (lf 7674728322658879438870) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 810742494416699420) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 13690847308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 990874390789013516) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 7305766425083811184672) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397651) (lf 837764099294576684) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 1035953266943115364) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 6051252710184853962766) (lf 14564368537) (lf 14564368537)) (node (lf 3522875) (lf 7674728341350577111096) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3408255) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 963864884029276204) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 1022424877887946778) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056429) (lf 7969822183543728963604) (lf 2056429) (lf 2056429))) (node (node (lf 81000833945388945089052676) (lf 116557158711350) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538124849165) (lf 125356405981236) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 936852083230507068) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859795) (lf 6936768489915630878746) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 1026919677798285340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 13691224140) (lf 3959840803) (lf 3959840803)) (node (lf 119311307530437) (lf 7969714092754625363980) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293461) (lf 7674638258362913259556) (lf 3293461) (lf 3293461))) (node (node (lf 981886983952621706) (lf 117658348077110) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227824150619963546) (lf 1022405085738827788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523571287) (lf 6936723447322287325198) (lf 8523571287) (lf 8523571287)) (node (lf 3260743) (lf 990910679236673616) (lf 3260743) (lf 3260743)))) (node (node (node (lf 139271) (lf 117656804573212) (lf 139271) (lf 139271)) (node (lf 96218610196643) (lf 8412526041208705155118) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687948871) (lf 1130511269347491872) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 990876590483390486) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593105863934074886) (lf 1089614) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 6936768500368374268044) (lf 981902372551442486) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 124809335324742) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523800631) (lf 6936714450018637217824) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044238822162438) (lf 12482723868) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101716973740181) (lf 917582) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 7674638245168773726220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178789) (lf 7674674288259443916838) (lf 3178789) (lf 3178789))) (node (node (lf 88521357615247) (lf 117658348077134) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399665325) (lf 1022401787338113038) (lf 103916399665325) (lf 103916399665325)) (node (lf 827491) (lf 7674728318260832927758) (lf 827491) (lf 827491)) (lf 3211609))) (node (node (node (lf 1187973) (lf 10604118023) (lf 1187973) (lf 1187973)) (node (lf 335909) (lf 8043744282121173909550) (lf 335909) (lf 335909)) (node (lf 5973286983) (lf 124809335046180) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 7969741119849947774998) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155303) (lf 8412670162993851039802) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418129) (lf 5682263784414951669772) (lf 62127843418129) (lf 62127843418129)) (node (lf 14020088513050675347516) (lf 7010555469509138186272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893717) (lf 981902372551442460) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 125358687682646) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 990900779068473356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244337) (lf 990895283926171696) (lf 3244337) (lf 3244337))) (node (node (lf 1297054836503805968) (lf 15302115428) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819308721) (lf 1022405086275698708) (lf 12819308721) (lf 12819308721)) (node (lf 1099004218327990436) (lf 7010456383720266088468) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 94563234922540) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1022425977131155478) (lf 13624713411) (lf 13624713411)) (node (lf 1621357445350228008) (lf 6494001592850987663380) (lf 1621357445350228008) (lf 1621357445350228008))) (node (node (lf 10403045515) (lf 1026916381478387758) (lf 10403045515) (lf 10403045515)) (node (lf 11611234443) (lf 102266661453876) (lf 11611234443) (lf 11611234443)) (node (lf 5302214723) (lf 846777891659677752) (lf 5302214723) (lf 5302214723)) (node (lf 2023669) (lf 6125039693076896153626) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 11543085084) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 8486466156383682871372) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 6789095450437302304780) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 7305793446681575456800) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707979) (lf 94568604205100) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665770) (lf 15436054630) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 6936696425724523053070) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 990896384243122236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 9060335621) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 963864886579478572) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 124809334964250) (lf 117111747322053) (lf 117111747322053)) (node (lf 2056431) (lf 7674692292762348781588) (lf 2056431) (lf 2056431))) (node (node (lf 112711552835723) (lf 1089590) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292645) (lf 98964503134260) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 120958896332860) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 990893083426488346) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 98964502642716) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 1026938369496236110) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 7231862344203410636812) (lf 134704738771141) (lf 134704738771141)) (node (lf 3227927) (lf 990893084097576996) (lf 3227927) (lf 3227927))) (node (node (lf 33537319477275) (lf 963872585442574394) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 1022418279878557708) (lf 33539064504365) (lf 33539064504365)) (node (lf 192422991315030) (lf 990883187016384526) (lf 192422991315030) (lf 192422991315030)) (lf 3440973))) (node (node (node (lf 598021) (lf 229383) (lf 598021) (lf 598021)) (node (lf 783718705347707014) (lf 918829986595913774) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768226848774) (lf 124809335013408) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 6936696430122569564182) (lf 7315693613) (lf 7315693613))) (node (node (lf 711647915559436422) (lf 14228168788) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 1035953265466703926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 5460875833932270125068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781975) (lf 990882088712699936) (lf 16577781975) (lf 16577781975))) (node (node (lf 711652314142883974) (lf 981896874993221660) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916265447573) (lf 117661971955796) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 7969822179145682452492) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309861) (lf 7969840207837843128358) (lf 3309861) (lf 3309861))) (node (node (lf 105014166282383) (lf 963886879093735508) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148527) (lf 1022413881966198798) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 5903633724897170210836) (lf 1876195) (lf 1876195)) (lf 3342681))) (node (node (node (lf 1253521) (lf 1294343) (lf 1253521) (lf 1253521)) (node (lf 11342766245) (lf 981880384600621102) (lf 11342766245) (lf 11342766245)) (node (lf 598085) (lf 1022420480646676518) (lf 598085) (lf 598085)) (node (lf 8523735087) (lf 7674638250666331865110) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 1106032) (lf 10805715087) (lf 10805715087)) (node (lf 105015105872015) (lf 117660227125306) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226405969936) (lf 6493920523659648335884) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 3195139) (lf 990888685782564896) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 117656200593436) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 14362312790) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 5903624714399380570126) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522869) (lf 7969876242132420296752) (lf 3522869) (lf 3522869))) (node (node (lf 158331889188880) (lf 10604232816) (lf 158331889188880) (lf 158331889188880)) (node (lf 1564833) (lf 1022418280415428628) (lf 1564833) (lf 1564833)) (node (lf 108203214782563297027211302) (lf 6051252713483388846100) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p30115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x428628b85529c8f35bc72381c71e39427e0dd81c71a5138367078d7f09ce383278bcf171b42139c78c509d804600940d9478d8dc61e32812c6e32049426e360865b0de31b8c378476f90221dba84cc1c1184d3f1e7508e03038234b2379c6e30de53a7e1498fc69a573a7c69581c11c01409637886fba04a1bea3e2c8110f8934863c88d3103823a923c8c1bb038e34823c6c7910f19158e2b186bca12f0d1435e50958dd20a4c1ef839ea10f421c036509385ea0bec1dd40bb80da421c05d47f590221fd2389c81d0e2601b23aac7d103f21e7c3aa509189fa2ac6558806ca07701b481d8224a11f060c04542f785ee0982846c56903e141fe0ff907f0b1120a63ea873b90421cea40cc82910321a72845c1f920fb41f439f50898fae1cc64118730a10f1c7438850858ea20802841c77b0fda1caa840c11502a12bbe0c2815e94d70f945354a679596299c57746db8da61b6c5774781903e1e0240dc81f10361a723ecc81d0fb11c8e4108722a0ff1f6483ec81d0ea141ee1ef8aeea0f31f2438ec8230e3941de0c7810b011541d61f08a6787c6299a839c10d011541c62db85b9167d40ee3ac8710a073162c38ac06d0e2a1f6a819c06d09fe2ac65588712a05f1f64558c81d0f951d6e40e875a8aaf040c04541b78322022a0dac1b7004e06d22a7c54f0d4a155a552c425083a153250bc291052a0892419c10f01151e5e3d087968ff320443fc47c18dd20f848174579958615e481946efa0722a7a2bccac30af22a7c32886390c6e2b04377882d10221f044198a170cd219ac55b8abb154a19c48388ab10a3e16842d5893d155e0f2421790730c5e12dc27a8aaa90672b0c2bc8a9f0dde209441a83c7052240ec81c86fb90661e3437286fb0d260e7a81dd03b158541ce41288350f1a2b0c2bc8a9f0dca18e431b9071156241cc34983a5032a3f0a839c833158615e454f86e520721bea838cac30b762aaa837cfd5104941b618883068ddf1ba432886ef0dea1b041e38ab70cd2285a835d04f0c9d41a608080dea0cf1a9c1a0854d087200ca7dece4703923c727ddc6ed1f760ee47de83410686415a3a3c8210e8d41963a990638e2a01b27ddc6ed0c9a0a9c1548fba8f0f20743c3504d8fba1e2e3f6878a901316348264631901218c2829c6ed0d760d041a190530b51209e3618aae8e0f1c1c413506189ea1a2282fc6ed05460fa41db504d8a2e15d2822c6a70d7615423f0c8350fc1407e036901f071d40f609281b282cf04940b3503b8cfa2aaa28ec51b0a3a00ca457c6ed209915e62bc8ac30c9a40f22bcc57915851bde376903a8af31bb482286f7115e0eea2b9c5790d5a15ca82ec67f0dca1b5c1f286fa8def0d0481e86f7206540f6376903d155540c61268f64915f2aac2dc8ab5035626c2386c6e50da619dc37d45ff8bb217fa37cc6c30df11bde2538aa5155612ac256864d0dda22bc456905500660d0c29383bb0772168c1ee83bd0b562b0455786e30cc21b0c37b88250e1a20cc561867d2061416e13f85f2a0b317842f28260900b1c3440286308fcf18c4412883510091c2e38587e68fc720a43f15057895a414a82ac0a7035a414e2558032a0a312a42528032a09f178c2f28032a09b0fac1dd504b905a412640887c0a08f196427a8497016612e2818d0310df541161f589b09fef19ac7fb50438ce2410637286faa07f0a8c185503d936216e42dd8ab5156240ee0d58fc2a0730f8454a5037a04a20ca81ac28f06260bc2819cab50b722aaa818c6d715291f9631887e510222022817c333073d40b632a902b8dc61bba814c833106a1ef2813c7e1204b20d4412477390221dca811c25f0d06098a810c05304be1a0c7f0501f8f121c564068714a03b10742354373808209fc108824486d30da43538372a037014c14082f704bd030e01e82cd018540660b98117026a07ec80bc73110461d3a80ac51f0b45404e07881f68243048c09086bca0230cec1d9500f89121412806c6af0d7615c2805d0051e5211d4796500984f609f47795007890a120c796500588ee12047935003807e062404546018bc2180432750018422090a7ffc28104fe0b6278fcf1f08ea11cc7904f1f9e4e11ec78f4ffd98b211d462d4ffb88f211fc78f4ff9890e122426c4ff78dda0a743274ff584f609dc7694ff380a60a0c0454ff1823e050a7f7c27907113fb608f818902853fae1678fe49fd3047c1b081429fcf3f94062866b05b13f9601e80c28eb3208c3ac4fe184fe3f827f1c3f9081a100c7b64fe180a608441314fdf80a60a041324fdd8026001c000806d08b21c3c3d8c8210f613f6e280808a8f231c3441286f6857b088c1e582bc8c4b189437b88250e1a1e3440b839f0c5a1a72312c6250c521a741cf881b103e1e423b6c1ab0e130fac7e842bd885e1b1c05985d70bd61fcc384876d0f7e0af431784ba90171f0c318870b10153f660d281a900653f5e28f86eb0b5212ac2354fd5906a1e327e9c6e506661b5c1d38fc90df53ee67dc85a89fa31bb414e83d5076d0af633282bc9f9f0cec1b845f18bbe17c27e6c43b00653f2e3628663079a1bc27e4c8370f1f20a43c742bd81660af27e3c331073d3f1616c83f706d51f1e39188210f8d3f0e28f85a8900f18c441b8829100d3f0619983a49f7f20d44194fbd8b4e1aec1dc4fbb8b4e3ee629285270065) (ReplayFast.packedGroup 6 0xe470c4d8b806e00ec6c551558f461f3a8a9ccd50bfa321a3cfc79f0e8945462918574942f121c50b514f841a08928a6c2c90485452e33186f4a293062c0a55147830205928a2c0ff01c5450e09a91418e621cf289fc27720c542d636190b48bd719742f5513d8e421cd289dc2a3077544e624d84baa15742ac1d9507981ea13fc83c80b8a26f198437a51358d9a1af2899c13303a544c6099898ca25f0f0c401512d87aa43c2895c29905b944a614c830aa24f0a643274a318cc228c22f5c42f0bd5449619d90ab2021448e1d586bca16f1b2c85b51218dbe1af288fc6cb0be1447604b8032a2270fa488950d38d8a434a7e2c23f1f8a0eca88dc6d7174944660bf815ea22f08fc2f94a318cc628c288ac2a9076d444e15190e2a2230f3c36286f2a21f1b0c5b3510d8d3a209234bc6970c61419683281f6a2171c4c3935109883a154a883c64d05b92c2e19983a0957b06140b24a9d953a2af41e08b0a953b0f3c1e48a9ca20b0a0c132506b835e06b41d7906aa207020c22451018aa2153c3648448a1ff145c2a850fd8872153287dc33b06d943e6168864ea1ef06040af50f5847e19a42fc50f38c4e40aa298c5090a6143c614e83b2a1df0cec35e44fb956213ea876c65b21d71b0481550e9853a438a873c09b1fc9439611982d89fd3129c7f450e387a64042870c421088d437e1f490bea1bb00a41a250db906e1c1c81550d98a32153281bd0370de1435e20e8468a1ab145c2a650d3879e1bc2868c6c32101433e21887af00d9433604f80dca1970494864c18302bd431e017846aa18b0c2c18682a104c5430e3bd8710a18306240a150bf85460eca85ec09f01c942ee0908142a1731c443bd831aa16f08fc1b550b58cc61bc2859c6ff0e4942c639d8704888b16c422285170b1a1b242a650af813e037a849c327064a022a2d7c5af0a321682840c6612055419e33386c9088a17c281ad06f0745406608180e29fd316b42d04fe786560ca40454fd7824a057a7e9c7110ef60c727e0c51f0b413ee62ef85f10bea1a8436582850c9e0afc1204e9f8202038a50bc41d08d920d629d859890471bf438248218686419a05dc035017518963718624903f06ec80c481d8dd63ee240bc03d1fcd204602a8fd6901f0f847e9480d8dda424a3c8c1c90f21200e3748e9e9003012484042f780a60bda3ffc039142d1fce33a90348fe306247f443a38dd20e8a09ac037026908ae01c822a844f00e41134229807208a2112c039044910ce01d8432886300ec2184435807610d205cc035017102d601a80b4816f00d405b41538092054a0a8c04902a1055e024815682ab01240aa414f8092053a09cc0370271034602380d081ab011c06a40d3808e034a06bc04701ad0946025825084a7012c129424f8096093a09dc037027510de01d843684ab012c12a4137806e04da3f7c6e91f81116e026845a88bb013422e4459809a1162230c04d08c1117e026845e8d3b20d434e441b906a106a381c80d0e051eae40687aa8ed320343b4475d901a1d72390c80d0e411de640687788e53203439447cd901a1f323dbc80d0f6d1c0640e87008f6b20743ff47a9903a1ea23b3c81d0ecd1cfe40e873e8e67207439947a1903a1ed23bfc7a10efd1dc63d087708f871fc43e1474b8fe21d2a318c8110c611fb6408880e8efb207c3be47d3903e1f4a3f4c81f0fe51e7e3cf87ee8f5f1e7c3d747df8f3e200a3e8c79f0fbd1eee3cf87d08f4f1e7c3dd47a38fda20023bdc7ed0ef51dae3f6876a8ebf1fb43af46ff90461bfa3ccc8230f4d1bf641086fc8ec720843f4471990421e6238bc8210ec51a7640b869c88371e8c20d406d8e3201b2388c71700d91c3e388806c8e0b1c3c036401b8e0a006a381c70300351c06380801a8dff1bfc00d50ad885e197436384bb01560b7c10f85ea873f1ba41cf43a78dd20e9a1d0c6e907410e9637483a48deb1b8c37a459d8dce16722f5c5d70bd50af633282bca14b0154852465f809e197a577c05115dd41a60279068a04309fc810502380a6408a061c1070185416e2ef905aa03b015480e416780a2059a7e1c6eb1f8540563759014a0231bb4808500184fe40027f6c03f1fd93fc601f8ff084bf014c12f426180a60982131c05304c5099e029826688db0154236446f80aa11ba235c05508d511a602a846884cb014c13242438082090a2d2c6eb0b49168e37585a287771bb41dd45a98dd616a22d0c6eb0b41169e37585a6819300f406440c5807a031210ec5e50439109e2f18426829300fc0a44145807e05120a1c03f0285038602780e081cb013c072460b8bc2182a0b0c05102c1058e028816282cb01440b240e3809e038a06ec04f01b9037e02780de818f00f406340cb807a032a0a3c03f028d057e028815e829700fc0a545f38bbe17ca2fbc5df0bed18262f086088c0f178430346058bc21812120c041048109260208248848b010412242478082091a224c0430891111e0218446889b010c226444b8086112a227c043089d0ece37683b2876b1bb41da43b78dda0eda1dcc6ed07713f2e3718fca8beb177c2fa45f98bbe17e282cc05320b11bf637e801a884b11b42f184250d7942ae32382a9054e1af4291c5210a4600ca854c6470c8a02a482750a79e9e3d9c1bd8e7aa14b108c235465f8146037a15cc65f04460ae2851c0550ae5)) (q (ReplayFast.packedGroup 6 0x4b7615980b8a57309bc95c52db80961c443c58388a27f00e40b88049090a44fa844c1372112160a96cc27506f20e2296bc02b01c145b60c5916ca5ab09ac1068228a5a70a1c2f952d18f6e418c0028458a59f03dc92642f581420bd4070501783f2405c09b50d7890e435a966c03b08fa418a965c48d098e151c2234cf7812a03423c8c79119ee06fc68152afa55e072c0df8bb4a593027c82752c58c8e4b12601cc0318ce32841a78bfea58f03ac5f552c585be458c16e52c38d0e316a960c53d25454afe5fb817718b92a9e2fe8aa6a57b05ac95dc115029d4ae61bb83889663183459852b7802a089295ac34f229d4ace0bd817318154ac68318735026d4abe61a81bd17854aae0e58bc7179a2eb4242827d25554ab665081cb177d4aae01d804701d6407a954cca1037e30c2953c0f1254b024405a51638bbe17948b151a181f603b45f54b778bbe17845bd91a116ed4a8e0bf811d02892ae62ef85e11571300e9518c0306922fe2951c34b069a31aa950c0850472052a94fc4cd01894a7613b827118c54a6e01d803918dd4a66241847f199940ee106903aa52f4a5c0e481bf17e54a5e60181bb18694a5607880f91795460e3989182a527151c269844ca50f4a1c5e181c718054a1e0e49286a5231a1c7e9528f804601bc0624b3b8d561adc2b88bf718b6316462e926116754a361b09244a517012c0238bdca513025c0704fff9ffe098a943c1cb17614a16343884a98f309ec1388c78a50731540dd8c36a503316c0dd8c3a8f2718c43c983a4a4ff1a1c64e527d82da05cc611923318152cee272855b167549ee0c3814a96cb2d8c3068b64a4f30544414c8290b0549de08f814895732ae455b860d157549d63ed858aa46705fc91952738e460342922c5df0bca4912938c027018949be6188c29069a2fca936c5e918a949ae0b68150a4d301340248c1ea4cf03140138142a4cb1aac35b85e10bc611ac2bb52638bc21794131526198aa14b462e484f8bbe178c29d844a90970ba418c48499096213c0454847908e2124045525f898e49762468448a4b70dec6095241807e490292cc5df0bc2495e4c3898b0c1a2622921c189029524c69218930a4ab1e3c1d05253979e071c606525198be2f3c0e381bd181a484c61f524f84c60c1a926c7132445492e8618316a4930dcc1835247835206948275245850e09128d8c17304e246c2921cc4d18860d345fb5241823e026482751178d96445a38ac7150b0548fe319863b061548f623b84190a5a117491dc5870f6e1f6a91cc219068948de1b9921d246b19a42f85181830a4602919c11d028548c60c2856909161662917c5e911ed48b620e844a80b3003402c805b2457160c21a92298f561f6a913c60304c548962b6856f0d79488e3a881fea4430a0c131521f823a05fc0b1521d8422090290dc1071fc9295e36286c114ad48661a082a70765485e333843b0bf1485633582dea427062c7f841f380a2013c0f9521187d648360d590532419483e25385ad0b4948360d5920b0775414e35d9052a417193415382a91039482636b9040a40f1b7c89252058bc21b7c89ac5172269480e0c08160a403409c2ce51ff805a097a8fec07f02bd414e2d484ad20a547ee28f8570a3f319a416e51f78dee06ac32683baa3eb02641db51f383560ed28f8c797107a41021cfd0410c560e7a8f7c6df0c0947b68708447083a15c28f5c291073d43ae16c82df065603127e2c65521d63f148f283c914d1479632a86f49f8b19548f28fc4a3cf0cec7e7836b031205127e2c6550dea40ac1e886bf1f8a479a8f4c23f0cd20b627e2c33b14162a1414e86691f89479e3628a58a3cb0ef437a48158ee220528f1c2e105ba08cc14f8032a3c30f2437a51df8d8a0f0c37851178cd2445a892c6ed22494776361902a82b300b4013815922a1476e1a68224a3b311648ebc7a70e59475612e91d38d060c1a8e8c53d2385473e8da8704a39b14b48e5c11502714726319864109b9138e271863909b5471e26b84c50c9d1d5607c875509f147161a082a70771470e0c38144a38311f41a691a9044a46fe3af87aca37b0c0489351bb8bfa09428dcc6690be5421607c9084a36f060c1418394a36b1cec0a751b3806a03d438251b181e200d402481150e1e1cc48d7c1c7026d46b608b81bb026d46ae3d38744a35314b420c8430a34f01fc06243198e221dec18c5191a3221d5a8d2c14f002a093a2d7c4a70b5d468e34f86ad0aa1449e3359126a34318345bc519f824a2bba8cec4790e25466e31c864d05b146661c88414899f133c282519782ee04542af81528a7f0184031838a8a6f14dc29f86bca32b04a404c83ab0371464e19f8394a3231c5c128518f8e661c9a8c6c1290d79462e0178468a313045409b5187842a09128c2c27f04bd460e09a800f016946062b48162a2ff047c0a2517d822e070409b517b813203128bcc0a5036545de12987170ead45d63af8736a2e70dec1068252a2e31c74392516fa27a02da8a0c13522820542152c07100f2021414c82a504820cfc01940d5811e03528b6c53d028945ae04b80fd01bd45a682091679f920e7a8b2c09b021203128b1c285048945861438242802f418c03687410f4e054c00b8458a2bf046c0a7515d81da03ac77d515b812a034a8acc0f901de366a7bfc48108f63dfa8abc0370076) (ReplayFast.packedGroup 6 0x37040758047005e009c714935d091604847bb935f08fe3dbc29d9350a6bf00dc8325359a6b217347b9535d838e354c7bb935b82124a7a9acc121265638a401b87c91dea03e48ce9222a65738a40ba8f6702e64caa9abc74d03f14d560c0818d214d4d4e2348f70870f0e1c2cc5231870e48c29a8c4c7088d459608484cd22ca205a9a7c52d263e134c7b7534d81ce03e48bd84cd1ee50b862e28f7485af0b5c31d82e0a68f00940928eb70376070477a8d5303024b929a2c0370242009c0928eb70382354c97780c51b8212c407790cea65b14b4994c7c91ee94c362968f750b823dda971cf75234f15a423451938b2611a28b7c07f0729419e07a8f728c0705ac089802d083214b430191cd068e09142f38435265a1e92301c113265a1cba220c4cd1eed0d568d5845c8243048413e8f66824309dc79a802d04d20d5412082450cd209c47a7825f05320b740909067004e408c364933b0886469c98280fd07f644a21aac269005a09c47a7826304ee3cd4012801f004e048428e852900ce044c6478c93068e04fc1aa8e290c0604e47b887390fa211041c38f7488834ca473d806b00ce157c2c14121a5c60d1c0908f71265239ec134802d005e464c13b82711e6a3d3c1b0826304be408c71485fb0dbe1104121930d1eea4d1c335916f26894d1e9948e7b02423dc49718347005a464c13b8f3504d209c47a7825f20460d8471482630bf61b7c2208243261a3dd414c82dd265239ec0338113005e323c64992e10e7a3ddc39891c7239a4d162268f6ea67b0fe4894932783ae45aa986c29900d6019c03181910b32123c7b78419261a0b7499381ff1dea0fe4103916b22514c9e3a687b10ac21172986c2ab00ce018c1698d530f923bd491ec1c70402460c3a747c98b8a3dda220c02d0242464c13482711e9e098c36f85fb25c60cfc99486ad04ee3cd41b0812d1c521a7c7b88e7b00d6018c01385e7047e11047b785f10832199c8b78f750322166424880831ee6031c99e8d530f3212d43e49300a2df019c2af923c888309dc79a92e3047e0d8471483470226009c8b780830882031c6a9932b00ce018c0e39326a2df00b4090919304d209c47a7826304ee3cd4971823f261a1b7c2fd83611c520d1c7b893291cf601ac0338063022600bc2cc84471eea12c42088ef522de4c2e6a984d31eed45be2af930b038e117409a801322dd4c36016812104d209c47a782630bf64b8c99482771e6a0d8471483471ee239ec035806700c6044c017808700fe06440c684471eea3bd4258855f268a354c0e381350e5e1cd43d88721261a11729a2c0271fc94b8e09092e2a45348a42c152e3a65239ec7b8826925c63dd4033806302260e540c68ef503fe1d34996c73b25c14c2e3d3874525c14b8e0c88394a44f11749718434a32709a41388f4f04c6408c30242a58ab211a2090d347024238a4152932a824309a40168c8f1926062409083952616489c7a742a5a68e4d147ba8269004e009400f802d005e323c649934d0a464cb41388f4f04c6097c36f86bd04ee464c19f8f350482091499d82a50cd2111c16e84c30c014cb6134846526594d369948e7b00ce018c13481ff0e9e1cc48c58087090e0e547b7834723994d262448468a68f4d141349347072a021c9a4918aa697097c7a753498d4a1a7c9948574a68f1a9434f8c8f19260d5413b8f34a68b4ca473d806700c609a40898025003e0644245808b0b3208242ac8ef524d64d0e83e81fea683134c6a9933f83824c6299ec433096212d48bd8d52a677090491a8244a67307046a98105266f134c0625333a666354a994c26904fa3d9c0c19328a66b009400f848d20e54cce2589331820a0312994d32907294cbe07f80dea6530d1c08e8e29024a3adc089827d26523d9a996c27126414ca6994932b88223bd2994c06700c606ec993c1350e6214f2992c4b1096a4c8e0628d52a643098c7a7531f8a5214b42238f6ea63b10742438446a63703d425a80b6a633024405b531788ea1162845c16d21160542987c78b0e8520d607480d28a7b1d3c1004387a61e174477a85950b1a165c2948f770a7a170441a85ab0b6238a47b98f6f01f211ec98b8d53070e39ec95d8eb70376045c80b52bb824a058a1c3cef5022a405c0dd8eb722f6045402480371dea020498c8139068e07fc3a687510e761c4c95d8387072a3d9a98cc7310e9e07fa98ac09726294c5e23d84b5038e257c3aa85b512b94c5607e80c4a627158422c5311823a079c0b0530f8ba23bd42c6859702e605b47148e7b023a058a442c5190b45220e442888301154c3600980b6a61709bc1358f6706c23cd2984c099102d4c1e08f916ca33b01348ce5305803e00940455303842a0d1200ec01d0046022a1b1c12102890d561b183550d794c0623a84e509f1460e38e9182a5ff01248324819883e11223fbc8190fee17fa867c04d0832433a97ec3550489051e0a3835706ca1af28d6c17323594bee1af8feca5f3026c04e864ea5ef00dc100874f0ea21cc43898009026d41362c5904d071d4bd627480d2a5e70bbc068521d84fe4872978c4e701a54ac601b92b0a5df076c8b552ed883217f422d52eb83ca4332974c08f096a02e2973c0fd1fc94b9601e810501154b8e3cc87b28843108422651a988e2020c3d291a909620312970c55f02a14b7e08b834d0269))) (q (q (ReplayFast.packedGroup 6 0x1406a848302723bd407c811f1d6e00b46e0853d1ee20b8427387270f424c8422d453d8a5600ec7b780d5005e121c29e84470a8e3dda29ec52b00763dbc09080d5023e3adc08e8e7b02723bd42418221261514ae06a848302723bd407c811d1cf605b4024812124990dd6245808a85c302549784221837a00d407c816d25fd04e606a8025030e4dac7b98139260a4b946a98483023e3adc08e8e7b01fe3704048803501ce012409082211ee24bc43938f770e2605c41704221823a39ec01a80490242044c01787c91eea05c49b04139a65211c406a811d1cf6157408e8e7b02e2044c0a887450fa2162206ac1210226009c012801f1c5200dc99591931eea121406a81251d6e0dd4295818102723dcc086933501163dbc244852d1ee2013486792b109620704991413981aa14ac0c091931eea38a409c852d1ede088402680471ee2370424380ff260908860138e2901aa049475b852b23263dd409c852d1ede3ddc99c8375090a4cac01b8121005e1c3c38e82210106041498f8d5309624c62110ce290226009c06a81251d6e14ac8c98f75027214b47b78f7726724cac242812106ea00dc8318735026a0d1c387871d0e0a1c5c3918181004a007c016808b266e121c6a98f71012202d415582411e6a0d341108f6725e237040ed80dd05c646ec8db8f4e827314ac1ba80d5024a3adc8c98f75090a4cac71480370242044c013802d0a7a4d1c0e080831aa63ddc99892ef266e12c46e08f6f008e418c38787350f324d6409c453d81aa14ac0c0837523263dd4242932b1c5204840898027004a007c9588137009a011c003800d0e6a3dc46e087210f5603fc04584871ede4c6c99984308a570dd406a81251d6e464c7ba8485265638a40908ef5037614ac7b7852d25ed14ae0928eb70376044c80b81251d6e06ec2428037024214ac2438f71009a4192295cf77024a3adc0dd802f263e4d3c2588d53012202dc38e853c86eb03548c98f751c5200bc1ba852d1ede3ddc2958ef501f203c47b98d53091a4d3a295c0e7004e060499a93370a7d0dd62958f7101aa464c7ba8485265638a40898375268e156c844437581aa0dd42958f7101aa464c7ba84851c52009c016848d1ede10643108d5323521ec4648932108b932468c98f750a561fde2ad8f708c43039c07880e91dea37040ed80de86eb3dcc07c80f501de0dd477a452ba3263dd4714802f0a56180e294852d1ede3ddc243931d269e131c29fd0671aa514ae06a81251d6e4cac71481130a5604dc8d6917d268e3bd46a992ef09124d42297c0ef1ee514ae8c98f75090a4cac39c87d10b150dd66a992ef1b8103568c98f75265638a40898e7b01aa0dd47b7852d0aba04dc39c87d1090a160a1bac0d51cf6464c7ba932b1c52044c29583751dea14bc09b918b0e5d14be242853f0a560124297453f809200dc090848d1ee603e4832452f9eee121401b8121005e4d3c6a980f126a914ae01785590abe3dc4243846886eb009c1ba8d53020a4d921bac6031ee2121c06a8e7b0092464c7ba8485265638a401b8121022600bc1ba8f67031a4c1407380ff0e1e4ac46e0871d0a7d0dd67b88487090a00dc0908113005e324464690890a5214bc295931f0896179c1ba8f7306fb131c7bb4375809203d48d987110e761e8c0a9861d0c420dd41bd837d0cde1fda301c0d51cf601248c98f75090a4cac71481210226009c0178603214e465c39e873b0e6204dc7bb93371aa646cc7b9848d098e4c7a853ce292656464c7ba8e7b009203543018485006e048401693212696354c8538dc1267a3dcc27380ef08be4d8e3d3806ca67b009c9b450a79cf6429c714932b23263dd473d804901aa180c2288027005a408c131825f05fe18147b686af0d5a0de40968f67267a3f929a5c02d1cf6464c7ba932b1c524d2c12f936301ea03a47b98dc1266a0bfc0c68f6d06f23d9a9b1c049090a00dc090934da3161c129a5ce7b214f3d3c853837f1fc54c862fd85fd2641180e24280370242044c017808301ce041407f919d2562354c6e0871f0a7f4c7c04784b1016d035673d804923263dd4242932b1c5200dc090802d0a7e3dc42af934d1dea180c7b7936301ce041407f810d233a1c146a98dc11ee61c9c3d884e701aa117c17185fd2695180e8c98f750abe12149958e290a5a10643018f350bd248aa9b1d36326db3dcc9b5c5c91eed4da626580c4a6c7464c7ba932b26c638a29b3cd5326cb4cdc7bb53638092121401b8121004e3ddc99b8d5301ea4d5683187db0b114d367ba8485004e071c9ae934d1aa63ddc2498083266d14fe73d91931eea12149958e290a7e121c7b7852d0aba4d529acc437068e179c2f482451e694d562c187d523171cec400453f9cf601248c98f75090a4cac71480370242009c012801f005a462c2ac934d1dea454436f826326b21d0c3a087450f16418c3e880e7011606349aa8f670a7e04cc2c35359a6562004714534d806e048401781bb038e3adc6a98f77269a4d3c38a53519ee603bc6e05193a65638a401b8121022600bc3e48ef526b23dc424591931ee603e42419351268e39ec02493618e0a1cec9afc2a502a14d468c98f7309061f2477a93591ee2122c9958e29006e0484017846901f215a497f8e7aa3274d647b8848b004a007c01793510206464c04553518f924d647b8932b1dea) (ReplayFast.packedGroup 6 0x35a845c4e909f1422613e907382fa1c4a833c55b0b113f8e0be858a886300ec3d48713001a10c27b8c10702ad3dbe074808f09d24bd47b3c7c709f13d3e08484cd22f53cd6319864305b139ee3bc87529927040c0704c91814e02943274aaf898e14ec98e49ed82124da23fbd05b04c51f2619e80328f5708448c247a18cc2126c25b4745830241ca399d22908611c8637690ee8c43125c25b46038bc6178435b86ab0ae2161e244846a861b27b44ee85b513e50c161868643060914fe14c8321247e0b7229ec8370f1e2c2a26dc4db09be199c91645378bc6177c225452f81fe42ba1b2c69f0d5e0db20b2c187028a45fc09185a682af02647f241218526203a00fc47b08321394989401982d64622002c0050112021400c85590a7e00643fb80190ab214f200cc0191ee20d940ab801f1cf604747148037024a3adc00280890242044c01781651eea14bc7b785370b0e09fc7a7804b2112180c98f870f09623ddc38e93408b0f14bc7b7853702ca3dd400c8f7106ca055c00f8e7b023a38a401b81251d6e00140448121005e3cd42c38603263e12c47bb84d31aa64cfc38f87330e264b7c0258f6705063d3a2c3c52f1ede14dc0b28f7500323dc41b28157003e39ec08e8e290226422229bc01f1cf6047471481251d6e0014040802703824d9a297c587003e39ec29b815d02ca3dd408e8e290a5a00647b8836502ae00dc0928eb7000a0484089827f0a5d161e00f8e7b192600647b88127191e14dc91281651eea0474714852d000a3cd42f4858705063d9c1b4834d156e1b245574587803e39ec29b815d02ca3dd408e8e290a5a00647b8836502ae00dc0928eb70242044c297cf4f009642242c381bb0e421f6c77a8dc120c64dac2974537805e0014044801926a5059600c81651ee10e1e01791a686cb007c73d8005011200bc24292e282cb007c9188e7a803311e40ab801f1cf6047471481251d6e001404080270c423d3c13f80190376070477a8f771aa64ce48b28f6f1ee64cb49a24019803e39ec08e8e29000a18847a782831ece09fc79a834d009a055c01b81251d6e049c0428089024200bc6478c9325be1cbc39a87390f621d7483187d10e8a116400c841904523dbc2f383870896370429483650b0e05947ba856b0a6d1d1602680050102009c27687448c4301340028081004e18843a2cdc106ca037a390c01f1cf6047471481251d6e07048b58d5286cb055c00f8e7b023a38a401b81251d6e04840ed8ef503763ddc8328ef5000a020401380f901e20d947b9462189da007c73d804d02ae047471480370242188400c84590f621c1407580ef26da3bd2310c6210bfa117a1c3c0050102009c07780e9070d188600f8e7b024a3adc04a804d02ae04747148037000a02040908113004e1ecc3d886ff0e0a106407780e91ede0e1e7b993691aa5055e00f8e7b023a38a40928eb7000a02140408089004e01a4030817702ea3dd47b3828324623d3c7b885fd070e15640ae80df1b82025427680d323ae117a00fc01f000a02242ac808502ae14fe1c38f748a7b0014017808908d114ae095918c82af007c2ac8005011200bc2af93528273023c0ab401f8272007c2e98ef486cb4a7c6a9415781d202da09cc01f1dea00140898f73027201a40b5816f02e238a47b38f7505063d3c1b28fe306fe055a1b2c005050e3cd41418f4f01020224013802f0e861cf43af879906ca3dbc2f49325086e4b54294834724f50d962a0927b088e112c1b284418cce17ca09cc049000a02040908113004e120c09c81510e821cec06a91b326ce3dba1bec2c30c9d04e6241800501020484089802701ea03bc6a98dc11fca4c5415584b102a21d0c39e875f0f3204e47a7827f1e6a3ddc99b8f6f0bd210cc12ac019044d04e608980ef1b8203d46a9801f1dea45ac0a887430ed6077c7b6837f000a02040448121005e4a2417182550bf611ac09c413789ca4c5a00fc049024205b400f8eb7023e38a401b81371ee603e4241934c826f007c75b811f1c5205b4089802726ba49ac39e8731026e14a49868f6f000a0224017837d088d007e0b68049022649ac3a0873b0e9a007c0b681fa854b083412741398bfa3dc206ac03b08f6418a00fc0050102048401381bd1aa63ddc9b280c51ede133401d8f7301f2120c83140058242044c01780d5023a39ec02481391dea05b40028f7308823704075853d1eea007c0848d53006a0a947b8856124d61d0483184730a563dba152c1391dea035408f8eb7000a3dcc29e8f75003e04246a981bd0a7e11046e0811d1cf6044c01782a501d6422a29ec53f02723bd42208dc101d600147b980d5023a39ec0b680490242044c017853d1ee23ddc9658f6f259a1d049af453d82723bd42208dc101d6035408e8e7b02da0124090811325c21d04966853d1edd14fe09c8ef50882370407580051ee6035408e8e7b02da01240908113091212442468f711eea3dbc97092cd0e8111060028f73020614fc6a98441262914fe06a811d1cf604e477a816d023e3adc07881bd0a7e07e200fc025003e062c248808a8a7f14f47b7803b01aa047473d81391dea05b402481210ea21d4c38992cd08e23dd40c593048a7b00147b980d5005e14ae9658f76800b04e477a80d5023a39ec08f8eb70242009c24182211aa614ac01d8f6f000a03f49b240058a56)) (q (ReplayFast.packedGroup 6 0x1c1c876460ba646182a9e1c07f06594d462079350a783175c88690eca77f014402781e883a30c840e853bda54615ca9ddc33d0b4a119c7ec51218a3e4482985c32126154c36148918ca3d3056c10193b083fb00b40d841fb83f601840fe50f3879243cc9dc5053879218920c1c18302c5324633890da83a30a648f4413181660aec0e981d101ee04c40ff46998356414c8fb4681992206e2275c3c50522196434c44a381324cc224fc4a10d010ce632182dc866f19dc2ec83e30ff20e7419c83370c62128c24f84eb0dfe40d43b28271049d43ce4128fbf1faa0e7a81ac6770bfd1f8e3f1870721e64c32379d0350de54ee61e486f2a3bf0cc488691de8cf7176433d53a785020cb27e6c6a30bbe40041b544219f9a10842d4479f8f3e16fa99ad3a726694e8628f86eb0aea078c9d08fc2a76f06ec7205361808200fc1b8416182fe0582403c677100d42b682487f50bae19749b090aca76b0ce419b86fd0eae08929d9c67f20814ec60f881ed013e03829d7c6a50af5450e08a816b22854eb68588150a6db32449b64d19839a34629d5d3230c094ea623585729017202c31053a7808601042fc5335a66a17ca9d2cd311e1e12d4786477f8efe20c29d1c0550a46489409652f9a5f20322225c4df089613829d0c5a5273f191435e462586661b0c312539d890a4d529cdc1ab241d1a6634c83a48b4b0cf42d25399833616729cbc7c90d794d9e36186e30a124d9a312c5090c494e5612e91c4a72717a42195391838234e29c7c1ab076d4e3624b86308d031a0431846258dba18929aec19b26b94e2e32682da8ed3093c3b4874084c302241305389a22e2c123f9c24d0fe54e1e33485f4a70b125c2775143a286053a9c1c037007614ca9c0c7cb0f5210ca9bfc6670be94d9e2ec9366a6fb066c5c88195241d425e0178031212d4dee27a8620a6f314b4798537781b2044233cc5d90cf218c29bac51f0d794dce36f91928c5f167431783a2a6e318bc1d244af814612ba75bc0050376071c75b8d5326df02640dc4e3d9e1a071c71e4815902a1a229b6c52b03714dae0dd8ebea6d33afc93b8e38a6170a64988930b20420b629b3c6d910354d963b982f10496181a9b0c28d0c614d7e2478446a10b1c4c842535d8a1612842ce5359808200f416b444b8a02112a34cc6990c6119968f881ee857702cc33282baa6a7125c25d40c7820e031a9a8c36906da0a143658242a69f390c6b581c71e254d360e68f12a69706248bf520b853a0cec1eb83b8a0c319cc83045f1a416414c1dc44d58d9617c2261c4c309aa193a9a3c50b26814d1675f8f09037a35829a0c49b0b394cf697c80c4a67343ac04c82de9f9b107c22645f18cce17c47e685f2a66b08dc019532ba6563bd2999c41f088d4cb675081c51a594cae6a981bd1d6d4ca603687bb09f14c9677f8e3103763aea991c05508ce00ca3f2c7e50b394c860848156a63f020c070531b810611aa98bc0a70132137a988c2dd262a0c12986c50b0b394c2e16e931522514bfe028804f03e14bf698e85f0a26344c455f52f797222d6c2da8b80a5eb0c1c834830e95df4034577857aa5e3022412085f2a5db482c82983ba9f9b08dc7e643ef85460fbc1dd52e9813203228f3c33b23ce047c7e7916106d9479e19d91e704860214143814506d9439614d90e4a38b1a0c3034161823a058282bc6d715a9169635d833f20ae16a2293c5a30b4a149c25680328a4b149425585a09fb7129c7fb4b618a063f6a57cc1b3238919ee149867b0f271ba43c9497395f225cc0cd8b60a5cf147c7f441b3805200b40d951f580520a6c875409b8192026c8fa52e5879a0a3c1898fcb05721dc63b88830a06f40dc820512fa3be41bc89751eb86620efc8f552e382e64bda826c17d2099470613a91c0802f012400b50ab8dda42aa835c6ed20d5208635d8820900f1b9440350db8caa436a399c47d0e65405e0b99016828f06240a352d1809a4b42212c0550849463636b918c8c531b2c31452e182fa0e32845c481211542262429088a0cf11dc83345318d8614c296cc16d25b1056603c8158a233047488c481f806e207a904c671241145960b8916488b311dc22c4fe3890a3f8a3a2c0510e894b7e0ba92de85c303bc17052dd81e64b72965c0ef25e14b1607792f4a56b11fc97652a782e24b8294fc0ef25d14a2613592b4a4fb05ec93e51af82e646ba8e6c171239946ee13891baa3b709d48ed44cf8212133a20dc5db083516160c28584a49b0a1c97e523b82fe4c428a7c26b229d48c631a92c4a45b06f4953514d850a45328aec0ef22b9456607d915894631954518480182d6200217bc28105ed1fc601f87f0a45303b418d92730ee947c604b92e6a37f061c8bf42f582020bd28d4c4872459465e07e9288909f123c42750f58d9643d28c9c489214940861089020a03b121c80e5001808240028c6c3e123e21f02403c5d9100e1c3286dd0db24111f2619f87c8a2d3071c7194629847e43d426992148c47188c3149168836f0a240db518b850a09022c2c56b02c511062238441089516062c080690b09462624080fb0e09461636485f6886f11fc2f480c51fca12c41558437237e433a8b2c55f0236054a88fc55b247611662ad84e508b1182636f8608802f005c96880030e82054a877c241223e090a867c2710bd2083411350a789d2) (ReplayFast.packedGroup 6 0xebe1d7920a8c530acc18b46198b5a129c30c84e10a06055a30fc08101b9186625385ad09b117ae1e983b8875f0ebc874457f8d4a1a7c2c9815b0ae914be0eb852e8a6738f46b24531840e07b225dc5bb14dd12de1f29036893f0f94818449d93c216dc4ef44998d4a1a7c2b8441b878a289a1ceca6507c229a2156c92720ba2522107c3c907c21e32049c49f0d9a024c5b38671041e415c36686cb16d64f14820420f893e1b340498ad507ca0f845cd8a748127024c9f3849f041e29f415683e515b90ab69f38093055a2b749f38b8b20d6127a107d3e701262e2c156849f0d7e083c6488adc841f083c8898b00841f0f8456e40938d4a3fa404941318c1a27ea049c61f055a127c35f86a7012604c410783dd13b247dc57a83e115a5083e33890db15a504c630f8b5682330f4c8f940938c3e2d5c30f8629168a0ab486888251f7e127c049905d0739024e35286cb0bae127c37282ad0cb6187c338842f21a220b441287f50c32185c2f580390a1220ac3e985310afe156c36a86bf2782083c2998119012616a40ca8fbf208220bc3a58347083621fc48a81312819106e36585d7093e1b94156865b0c3e19c421790d1105a20943fa86190c2e17ac01c850910561f4c298857f0ab61b5435f93c1041e14cc08c80931f7e41041ce83e10931024e82484950c6212dc25d841b11b2024c9e444998d4a16a40d58af4873b187c56941318ede1b941e4839d0c62127424c820f00721bf49da874d026118a658b861f855a127c36586a50b76187c5bd8fe90fc62c8230fc49f0b7619f436582ad0cb61b942eb83470d7e1a9432990ed105a1fd482487f90f7e27f47f486f71666262c584842f092e19742f586210c520f2414a827709061ffc27287570ec21c5c3ef861f0da617fc315824e8f7f1a9436587e31fd21afc3df4653893e16ec15686bf094e194c59987bf919623344e88acf19220f741f0920d281d194e24a8639093e19f436582ad0cb61b9421790d10fc620b482484bb131602cc8568a4a855b4f9c24f86e50d96175c3528ba3171e194c3388fe9166e10bc5ac84f50b7628045bf937b10161efc3e187e9102617ac830860d043e0c441568b9f149e4fbc1ec919aa7df240c2d486f7034a06a45868293151a47149f791ee8fc7194c21787e321a1503e57f92e715e150364e1911313554f9e24f93e7281a16e424f86bf16ae4f84569540da7ce1b2c24f85b915ea444c8768a71104a3efc82e8ad2a7cf127c879c5b916b12e6e8898afa96c7043c28247e3a0964dea24fca03174e1f8c5c886cd16da1b2c876882d093e2c3c41287e116b64d744c8449f8d96196c37185d70d4e444c1e983eb07662a3c146849f16b51f8e3668b6d174a1b2c32d86bf0d4a3fa459c93e7085e20b4824937b16b51b2e3658ae30d961f8c582833317361afc5ce86d707c243cc4c347e38d961a9c1e987e3170e47cc4fb47e38d96444c54283d30d9a2d8c5cd86bf0d4e50341da81950fc620dc82e8b9ca81b0fac4fb53478dae18aa835c6bf192141561f28c90a04f065481343af875e41ac99c823320a9409e9a3902721a11bee33f829307c60f2437d9392a06b01340259034960740ac32a8b028a6b00dc01d8534a3e70fac8f9540b87a60ed204ec09d0b512e6e3658b9a94e719cc33a8a72a81318345cd5407891611b2a02c5190b561682856c3d92159500e36485f285e700a401681b8842f0a0410b82f304bd40ee135903aa34b1cfc3b391a4a803023c06853ff859a3dc29fec2c724394fee2478043009e04040db4885835622129fcc5ab110a17549fbc1871fe14fd606492e905520ee29f9c02700fe050a88fc477223d027604e80c8a7e3421c91653b9822a4ac28c8c26b23213f3635c8fcca7271b0c9dc534d88fe4e4a970c1c72699422e077908aa14f03bc853512184fa4b820acc07102b107461ec81d08d8f1bac89045eb8d8e17aa81ac6d32069493610a924ca39f012c8e752ab82f24aaa96dc03925b54fbe12e9322a7bf0c849ef478d8f1a2c2a9f6d3b1020207c29f4c08727d108fe1ec823e815b19cc05653eba5d203242568fc29017125c40553e980fe141252ec3df14b942561999094a7cf40ac8408b358caa2cd28a0c1152281418632b9060a7cb10742244a358cae28d29f0c3e1192149e60b89278a78f1b342a68551087e4f829c6c5190b56168a969c1c91bd11976330938c8c53175c32e8628a42f4b4c1ca469d8c821382314c6e90cfe0a4c318423f8c5208fc9e3829f242e103c34e53e39e3a072c6b753e18282022a9efc29905b14f7636f901ca7b7145c2c685730aea1a7c36f901d0aa54646106919104514d060cd93408f830fb40f6462b86660f8431186f10c561f029ecc2990611471636f91c4a2df02048b753d78dbe11942b842bf857e0b2c32753d583d607b41f69196a16f1ddc18b469d8f9242da090c67f02410cd62ee83350d394f363339051279a00ca8fcc29d23f14f4e95185748eeb1b7c2ba40ad892e13d48239061097209ec05880ad23de0c5c228877524e749cc27753d18dbe147c29284670b8615c29ddc51f0dd61b7c89093bb0ae14f3e3218606a3d301fc8f453cd887613629e5c28f06260aea99ac6cb26694f2637e91b28f83188c81b462b904a18ac7ea87c0a243178489053c7847e43d426982d6a3df1a0c8f753c5906e)))) (q (q (q (ReplayFast.packedGroup 6 0x103c64a826d009600dca05918f0e1e03dc885518f82e6442e2088c54912b15642f085e30aba1584667940719951cae02582710e1d11565f384552802463c09a40a9980a4ddc64086b90bc21a8c1c280a922c60934637836f069a24e2054c0a902f24f12054c0a90e563072054c05127e200fc08e904f01524b0c137804b22324f9c44a910b17ce03ac9e2c41318a9442e04b81db178e03c462a4895a232014401f811d209e0234137804b22162e6404b80db03b630dc5e3889518aa06f4832510b998a092c025863d0c8e2f9c18793c5112a442a9f3c0510bbe17940f381dd03c62f9c8548c55186e03ac8a6940e81534b0c9f8803f04de012c32286470bbe17941bd8377183a3314028811d2232413c9f381e703c602a462a8be7186e45340bc940d281f33dc94d910aa5874a642e692c2a81b03ac0788be7178e079c17d809701ce03729f8c38522c64fc41bb83fd1989502e23892c308f24fe62368ccaa2c71ae435182c706da458a9f8cc0502ea09bc637820d069a093c9f7c7170f060e229f3c37b06ee3074662818103ba057a9e4c2cf23e120d604b921a8e571cac1bd826f07191cfe04b80c28e570dec3c1873b0e2e1cac00a814e8c530b1c8f98cb10556072c05a445597ce03a405580470bc2179400a93c927de078c0ec8c1d18aa04540b68c050e7e1c9c3b384551902099c17186288e7f023c2f085e3258a20d466684ed0b0e332a22ac0350eb611549f38ca288ab1cfc35586b90d621784351826f06f6094c389815508e2156422a842519954fbe0898c37022e046c6028c1d007e014485453e7a5f632c43f88fed18de0d1c15b914e8e5709bc1bd824e8c532f9c07494010e561dec2f085e504c63f849bb826918de18a464a53c98c7a191c9e4830f26ee0c2a9e4cbe7198a4ed404780e9278a1c9c3b380150bc217941338c812792307408d811506fe30dc602824f04de09ac65187f118dd4f265f38cc5276a023c07493c50e461d343938767022602ac02893c9186e42a408b803f18094f2666281d518aa17842f28267190200549e48377124e328c0e5840519614f26127806703fd4ed62f085e505c60bbc9da53c58bc2179406892f305c64ed61338c80a73f03ac07b8bdea72f18341504fcd8c7a191c35c86a31f9a0dac8f98306a6ef17842f2828104c5496e92d8c4c973300fc2f285e3013e047c019465b8caa196c5cc4f4583ce04b2366c6b90bbe179435186cd06d60db48a68f44a6eb4dd41e783c116214dd64c983c312b14ab660b85fd183d496e92d8c469943328462681c9255a49045ff5361a66a334a964d2c918b1409681282a0a67312142418cd8a4bf177c2f1925ea66b17f464252c98bfa311a961c47f090a333a936c5e10bca4882930c5e10bc611aa908d26117ed481e1af9242a3ef068c0d3904e94bb29745514a53a3ee294c49083c9145d47de8fb8b1107a225628fbc3c7078a264a84cd09923eb071c0de8bf2a3e7177c2f28e3ca35f31cc5dc84b518dd466e5e18cb1096a32e28c2cbb718920acc621517785d2311a8b3cc29185a0acc5da5131988631341a48c50a13342645fb4c6584ea09e463251258852154a88dc27901ee0c72869c4cb089111b62f085e30ad211b2859cc630bd23202856c5412061426e2d88448a0df49b4621506b87b2090a5aac66f0ce62d5282bccd3199612d45e4503b81fa022a1a8c33107860d42812c5e1204940c62478536a04b40943068ba0a04b177c5ce4f45823a42a2163c5df0bca0b1c71ec285048535969618c48974b31dc2f48cd09737191435b85df0c6a178c351848d091e137c2a8844c971731545e38c3701e205cc9f84b7b801e46ba5b4c12525912d5e1a5834d1e892cce8988b6896132644561813316d92bbe04993612249155e248855695cf081c9d84849879a0f444244205840a4dda293c5251fb2149a3bfc3cf10150d4e1e791110efe0d4a1c3c48b070e460208cc33b02312aee334823523e92a2e02880550af527f63578aee903314649c685ab280a16344fe85510a9e1b2440c4a75a166034a525c32105b527f62c692e724663fc49fc857300fe403a40cc58d202a4b9c28f8819010e121c7f884990aa10d5e1ab920486eb01541ba498ba2de105247fc9bd07ca26aa47ec33b28151e3e0f1919e8cff19fc34542a1974a0a845c585b916ad19f633183d10de10a8647f88fd13fa48441508ba30b56443c4c58b0907922e949a38ae6854327f45d282a1202a2dec2dd8b568543149447f88fd03563f645848ae7131606545d2911b054250145b3867d0f2e20c49c98ba28cfb0ccc1f083a107922e8a150c19502422a2c150833307c2262c31c84a716ae19f44079041052220dc525878f07420ef41e0933904662aea537c1c71ac5205632b86750626205415d4a27891211b24fdc0930dd61914256939693c31bac9cf85a893bf12b499a48cd862641823f3c5d70cb61f9c84d487f904a1bd2345d0250d161a448b3468ba0821a2c812481387c24822405c6550de10e7e36b839e8fff10f412091848feb024c3d5825f05060daa153c341054e0eea3f4c4ab084d1f0e33090d28f7f026401943af87ae0eba3c6c6eb26e90e961d286f08dcb07b404f81f08d9b024c020803f06dd1b2e049833b26c2481a1d7c09306764d841d743a5a0de0e92329c20d22ee453a318c04b2075) (ReplayFast.packedGroup 6 0x54c666818d194605d4097803700a20fcc1fc87890e6a24dc0048be7008e1c3c3ac860f18de0d3496f8135186e044c00a82250f7e2f1c1598c9501520e2a3dfc5e50bc600f43df460f82a6333449b803707e60634651817500122f9c023870f0e3a0fe439a8051025e18f432385df0bca178c0209163192a183c1a381350226003c08b8033186e02645e380b50556400464083090d0e0ba4492460f831a04bc8b18c95008e328c0ba80370bbe17941b9824719020aac942400982a6333449b83f90e6a0fcc028818d194605d401b85df0bca24e464a800918de01045b48c37022e04d41a3834b06e6091c6588c8105560b3c3958bc70e3a183a004c3f90e6a24e464a8153199a24dc1f98051031a328c0ba8037069a4b7c09a8c37001200545b4870f007a1d645e382b3044924e6028818d194605d4097916318de0d3496f8135186e044c9758b68926f03ec07c93c519290fe60a98ccd0eba0fe441ac0fb01de20d464a8be71902245e140884d85f241621fcc03702a633341f9818d194605d41fc90628e6f4c545e343f9809632040c68ca30bbe0fe41b98c6f069a21321fcc12f0d7217843518fe106dd0fce238848108ea4fe4667415382a630dc08b818d194605d41fc8347026a1cdc3c5812f0d721a8c1b7836d0bc23f8464092b9198a245c1f98c54922f054c61b8117031a328c1fc8347025e1ae4351836f02ea04d4398874f22c607dc64a43f982a630dc08b818d194605d41fc81350e6e1e2c13e818d194605d41c7460f812203cc05a43f982a630dc0c68ca304fa05d409780370bbe17842f285e3069a0d2c6378cb122c6091412382cf192a02241558bc701e64a948b0871e82a7063465183f918aa054c1a58455881632c20a9c18d025e1ae4351815306de2e2c6518455015224aa22acc6f178e191c31a8c9505b60acc48b415387f231545c58bc725860634651827d02ea00dc2ef85e10bca054c1238373055632048c1804b0e1e24e4307893682a70fe462a8b8b178e4b0c0c68ca302ea054c5f3910b03b233149da8454a217063435c812f0d460db41fc8c55194619149018c1d2216450a901c12524060f4c2e48fc10369054e0c686b9025e1a8c1b6804107f231546518175009e027c0eb8b69209e30740898895026a1cbc39d910b02a54b0e079841319290fe60c68ca302ea04bc1fc80f701e203ac64a8bc717ce458c01e93ff009e2da46018c1d112a45021fcc18d194605d41fc8200a217177c2f085e51fc232041bd8c1d024a057c042906a87f30634651875107f231bc961834722154b0e0c68ca3025e458c64a827902ea00dc2ef85e10bca178c122808922c34674961510b831a328c09783f918de458c64a82790ea21d3c3988175006e04d400481150e26502c60e43f98ea21e1c0ba8275069a0e3a0c6c3f9192a104462a8173031a07dc885875083ef03dc0fb510b87f2325413d841118aa03dc0b98f45006e4f9c389462984f646721fcc3f9221606360c68629038e2f1c5c5cf4f19a10fe60c683f90e62177c2f28b8b178e00f404c914d27fe31bc658834f081a31540b9813502260454827805118392e2e1fc871d22c22e2c5f3808f016a0aac8f98c6f056e50325c5cb8b031a0fe4398804f013e103462a8173026a044c08a904f183a4bae03c81e102bd4586078910a97170d1c9228c6f069e5032200c2fb25d506362008c5507f21c7461b818d178e07045c5840d19292e2e07991612549100661b818d178e0fe438e8173245a501c8b084011961063661b81171e8a0fe4398818d18aa4a0c0b98135068e491463793e704ee2e2a7a2c04b1e8906362068c95031a4fc4a03c11707f21cc40e18135068e0d3c9228c6e831b06343148109007a0fe43ac817702d6333c60e84911fe61d14640828718de100c65882b125112e2e61b811707f21cc462a928302e604d41a3924518de0d3c6588b8b0803100464a4f45a4da32025c5c03718aa05cc07b87130ea24a0c0fb462987f21d6409780370d6e1ae42f285e3199a4a649368c81009620d43148c9504da104462a8173280e3314a0782e305d22f9c0279411171600f407e809700663d1406e4b8ba82210449368c810c523254136804b253200dc5e39161171550463148c9524da320401b804b07f21d6441a826d082231540b98ccd2532501c662940f05d22f9c17181e52179503e6668687253242e2a03c26d00960b9c34390b8a7e3100c65851618bbe179415582b322c231ba314d10b27e22f9ca038bc7011e0fe43ac926d190220d402592990e3a00dc0b98629038e31bc1359064a80f10042f285df229a31bc9368c8107f21d643988cb1069e4a24155921b013230dc08b81c3026a05cc88553f187f21d649368c81106a1cc4027940718de103462a817327e200f404b904f02261cfc658834f039204d29f8d26d19020fe43ac8835280e31bc5e393f1281b10046585407809e0a241fc871d0bbe17940209245048645341ae834705562f1c65881cd23064a940b58c3716d230729f8c2b7251120d666685df0bca03ec07780f5192a2f9c5e3873f229a20d46588c6f05564a221fcd26d07f1442e2068c5487f332048858c1d02d609c401b804b0e7a4f9c3878895022a05ac0a9837f198a0fdc1fc8c94a7cf17842f1847108f24b0e2358ccaa31f009c0af43f981ee0fe462a510b9902)) (q (ReplayFast.packedGroup 6 0x4746098171239e0dfc1bd8c5307f63132447cc470096316c2418c4304ee00e42ef85e3119e1c443b5840f189a223c0558c4704ee19142ef863509be151c8d492a3259245cc60948cfa15a31740be8171189a304c1449003119e10fc95148cf8bbe178c447c44d0a8e317a394cc5b09062fdc3948bb701ea223c467817502ee31349fd8c5c919f06446218917188e012c13b80390086177c2f1870f0e3a1cc44678c27267e23848be48cf922e311c080804f0bca178c04f8b690066304c08991cf06fe1004629488f98b61ca45db80f517ee120c0c88c4304ee00e402780430c8e18d46248d65230a0b6c44788cf16d2304c0b58fd291c314a4258844c919f2edc84c891c909b314c6218917188e044c5fb86b70c8e1ae43518c13025a0dfc9ff91b518a20dc41d9872f0eae0d3c9448135078a2a4a394c7292629064662f8191189a09f41128c5b0906177c2f285e3109e31740be835d22c6453416391f30a8e0bac5db8c51055611348d48c2701ea12c462c81c5009a02ea1aecd65054106461128c5b0bbe17941439245251a090c1a3835d17ee064462e817718be21342699314909b00dc62882ab0906191c31a8bb705ba03d40e691830e5621346234191809e010c32285df0c6a178c247884f0322112481d84de918717942f1804f012e00cc35b86b903b6075c09647c7890e426c8d440b5801202d43e385e1001240742e980a8912b0f8481247c78bc240742768c588e53134c62f45eb82d64ee22c0c47720e502d605a85e112d6177c4b4860d12d90b362a391be82a71adc2ef85e30d461134224848f0aa102d600480b50b02309c0a98c5f03b2316c07780470bbe178c427929309a631745fb8449090a05dc01b81c30106314406582ab059e0b346248ff51aca3f4a0a9cc27008e177c2f18bb7006a426407481c5215a317c6288c5d24be06342a39207200a316c62c844d189a139c258817d02a5160605a80090b02172c06680430bc240742f58075091e2e6c8548113023a0224209926318f21ca22f5c6450bbe18d42f1844909be173c29b85e1203a1adc06680430d4615442f5807304d242a4089811d0e511efe0b8855f0e291ca60238cd7179e3374612803501d211dc0b890b1254d17ae35b85370c6a19142ef85e30892137c08687370bc240742d380430e8a1ca40459265187e335c66e8c250abe17ac470819b11851cde02186b70bbe178c043808500e201fc0c785370e6e11222c0c0090bc2407405a85808e6f4f1c394c6b70d4610fc2a88187260a050a2f5c6470d7217aa2c0c00903b21ca42ef85e30f7e42b49498c3f0e6e12c466b8cdb0012177c2f1844d0a520b8439387d919ba156c2c04737912a334c66a87370f8e422a44accdb05c21cb43dd908b19b91efe2e58c3f181a070c2058cc08e6f03bc8ad472983b2177c2f187291876102c65c81c318124a4c66d47298bc240742738c390bbe178c394929319ad1ca660381c3081632d20ecc5df0bc6123486940b58012178405a87370f7e02644f6901d01521aac3df83f30d6e1784004809913da40742bd84fb0086076466b8561184907664678c0d19b6309440089d70e8207648fb872919922bcc853883587c640923dfc0090c8a1adc2ef86350bc61a8c2e58b9b0a6e11242a885cf09bd1e263c4855b0aba307a3c4ccd50ac2308a39bc0b5008e002435586b70bbe17845fb8037044a316c80e80ef09d231647fe8c5f109e31742b881770ab62cfc5a0860d0c22424227dc5df0bc602642699103266d0fce02881250f7d089692f8c5e831b121c93041538bbe17845a98b510c1a184427d40b58012047c0a9854718be174c08f81530a8e178480e80a90169054e29b8087028902d685686b70d56178480e8571023e010c2ef86350bca178c66e8cd70ab62d04467904f262e112404485fd04c63222054c4e909da334a00ad1710169002666881530012171c66640098012005461b4009831a002460285c3199e089495185b10b8e01440048c05007e0474827808d254614a466680a907e603e42c187d50fb21c8c3a892c503f22f9c0de8736844b063460e82250e761d342e38ccd01f207fa0c6c009031a3012307c6ab0d6e014402a85768967013c88e445588de124a1fcd13f24e90e3e176922887170474827431987360dfc4a042eb809e2e62172c5e10bc6289a112c11b112a05420c6c16d02f630749608cce815317842f185590ab611bc665401581f20024602811f260e333c0bd848103fe1d443c387d901520d1c00a8ca31e8a4a34637929b04ee1c4a054c009180a48cc0a48c1d0a5222542c1401582f617842f2838f04d209bc1318c80801300541728c550152325407b818d194600245e3822502ea07fc3a88787071d0b962e58cd08013005400481c718aa073422a41538b963152054c015001202a45e381c7278902a620980150012315494181c927fe32c200ac18d194604bc13c8275192a458c637400982a633340c68ca302ea002460e811501522f1c11281350e6a00543ae8834844b063465185df0bca0d1c1a6834b18de32c416782468153002460e81150092054c666818d194605d409780371756177c2f280f5002a04d41a3834d069631bc8b18373048e3254640929905560dec34380bb15c20c6457484b305d60b943f34015809206346518175006e1cd494c90628013) (ReplayFast.packedGroup 6 0x117e0bd85830faa1ec430780f901ee1ca46698c9908be245c99a460f8b061f6c4b592d119a5064600480bb0e6e064405a888f24be4ce42ef85e30f8e14a42a3860f1952329c5df8bff01f2134c01b8449090e329402687150e1e157c3988c19235a0fcc618460f801202ec92f87c70c1e1cdc0c880b5111e4ce442c885690b7045c9584857817600242a3852924be02d442b80f90e5216c498a8bca8c1f177c2f0860e90b3177c2f088f7272e23ea42bc0bb016a0024387806d0e621f447f18c0b179a46b427d8c3c8f8f002405d8737032202d4447925f2672177c2f1844d235212c42698bc9179a2f2c02680f90b5a1f1c9518bb1006e215a3e3cbc9009a2f3435586b70aee2ecc2af88e326a91cde32385df0c6a17842f2826904f609f413b82711916319c63d8243058e3ffa0c8c0b501e200d444780090176497c99c85df0bc61cdc0c88c0b0a8e14dc22691a9010e12c466a917f233a30f438f81bd144d064605a80f1006a00242ef85e3032206f43e388590a52151c81c804d180d216692f85df0bc614dc2268087096216b441f8857009a49a49518c0690af177c2f0806d26aa1eec27f84f910ae16d45c448578c1a16d45c3483f981245fc61d4191832202d239bc0b501e200d444780090176497c99c81c70323217c83240bb81761adc3518009107e123429b85510a5202d40c8803501e206f40e58cdd187e33040bd82eb25f62fbc6558047090a184613e9038832306445e7460f91f24e5c479415f88ee1c5205dc83f032217842f2815f0102043c13180ba82bf02d448d817b0bbe178c004883f091a112425886b70d4614dc2a881910bc2179430789390c22098c1348bcf193a057c9328a17124a49a459f82eb15c1057e05a8191107e177c2f18009091a112448d86a30c222f3c2f08fe10e6e17941318269010a099c307893902f612c435b85370aa2010c08e838b02be023406d80b715d224da308c60f032202ee5e78c79016a064449c891b02f6177c2f18009107e123422484b10d6e1a8c29b8551008617842f2803516a6499450b8925119e1c3c05d871d055602dc09c808d01221844827813f023e091c8b34611809e2fba307c91b0322177c2f093771682014402a860f10b6216442b92ad0abe18445c58bc896834ddc004883f091a14dc2ef85e3089206440218b41179e2e2e9bb80b5123605ec2ef85e3001220fc246844909621adc35185370aa2178401a80f116a6499450b8925119e1c3c38e80b7027202445f782eb187d2d4e05a80f1006a05ec00480430716023405b871d191212143954937926e421a5a0c6b70bbe1794134929d278e091259fc0350bbe02ec38982ab05661c7c800931918512ba62f0804d008e40745f44ae1806a177c38980bb0e3e0aac159813920022f6a49bc0090bc24074492491b8d6e1a8c004883f091a14dc2a885df0bc611242588191179a02d40788a270e3a25ec01a8937124a454c643891b0e55289e05b813901222fb41758c3c92372f3432386350bc249f4447835f251a0b7c65e8c75056e246a49bc83f03222f344bd892519aa013405a80f1006a177c2f18009091a112425886b70d4614dc2a8804300a62b845f6810305d6245c61e8c9b012209ec05b89370e3e48cc51393c695c303c401a85e10bca04e438f8263144f09a4141888f233925ee0c68008907f337405a8cdb01f200242ef85e30c6a064432284df0892121c238844d0a52054c0bd883f0b061f6c3ec875111c22f3c66b8035037a072c0268c3f1982418c97d827d1955238607c8200907f00242ef85e30c6a064432284df0892121c41f484397724a345df483f8ab6335a0c8c0b5001207640c883f981f2336a0c8c5df00121adc35183f90aa246a466b8cdd0ab602d400481d926720fe495981910bbe1adc35185512352335c0268c0d006e337435585710bbe17844bd883f12f1064600483f903b202d40c88841987e06ec606483f8c224d520c8ccdb181a072466093ff03210fe6513800903b202d457082eb22fe4904294928f096201541f9891d26720fe43dd87d10b1633645f68cd509ce13e21fcc05500a601141f9891d267217841fc8c7900da20fc421884111c24d821fcc3f3123a177c2f2914d07f10e2e028838a95c3496405a800903b230fc0df8cdb198210240c84a278012076499c80430d6e177c2f285e30d46021c042807100fe05a429b8449278e14a42a89233048a0fe666e8c7707f230924b5c48109f240bc2c149699cf60c5a49cc0f701e22ef249bc91d0e1e1c7405b8bce924b11e42428cd4923b05ec0b68c2291c31a1c5ef84e7192d233e026804b1905223e0bd875582f232a239bc039006a2ee2394c0f9258d0b362738754844b00dc01c8bf8832349fc15040b58012064405a82250ba2102c39b80ff059a0ffc2e9841308221914323863522d6038c06f84df05ba3f34013814302a50b3620586ab0c8a1adc2f085a103be076c0eb8575142e1e2435c8647076625f45b88aff033630fa112c5cb032102d60c880b5001208945e986b90d46102c2088be506da2f841a58ab8844b2fbc2ef85e325260b345d68bd724b207142058be4832302d40048bd9044a0d743948c5b0bbe178c0c880f5176e4a4c62f41918322310c48b8c4702021ca48568c5d18b6120c13b8039009e010c2f285e3111e2edc04b80330226))) (q (q (ReplayFast.packedGroup 6 0x41a4027803d209e245c35586b70d72177c2f086a3071605744f082e5204a030c0a98bfb031a301a0a9c0970d56409435c86a30d6e278400485e9009e00f48278113122e177c2f08153069e1cfc63f8cb5031b41c42fe8b848187030c94b415380c2018c2ef81350e5e1cd43a3875d25aa08a4615801120e2068209cc1e705f6037205dc0090076177c2f0820d0bd21bfc0cf8b84816f011404b804f007a413c2f285df229a044c9ad8045122e018403180e718ee322410680e105c60bec664837f016b1da40a7404581ee03e49cf89391932025c9ad8c9c801302d42268173006e011400480bb109e42b40a984b1206214a409c81d91272494c4bd818d0e9e1d4405b8bbd0c522f220c6c0b5001202ec856884f0272076492980451272113409dc173040102de38e873116f602da09cc13b008a063409c827d04f6322a0c6c48308ad04e60c68139001202ec22690310a524b8c05a418d827218d400480bb109e42b40a9864509be02d42268173006e0114258819119b60fcc2418c9d24fe309413d84ff00922ac209dc0450272002405d884f215a054c05a844d02e600dc25890310bc2115c09d84830b1a285c93f8737206504ee02285e10bca09a41318c788273011405a80f901ee3262022c045001202ec42790ad02a612c48188529016a11345e780f112f6335c09c813b187d04e605a80090176213c0228bcf01e242b40a9844d02e600dc11084b108f206345f781390e3e1c748ce872b04fa32249368caa831b002405d884f008a2f3c22690310a5202d4021804f122e2da464491b1184904ee8d6913d10ad011600481d90176213c05a83f9008a4ffc00481d9044202ec42790ad02a612c405a813b18122fcc1128bd3059a1cb439187bb0e9a07e403484f9031a139c60342cd801202ec85685e105c2407460342258bca177c8a68009017642b409d8bf903b2302402293ff044a088424780b500861adc35c804f012e245c9fd904f17f62ffc096804b04d605e42368c0708ea421209dc009044202ec8188529016a010c09d804f012e413c0899016827701149ff81070bca177c8a6800903b2088405d90310a52123c05a8043027606dc16685370bd630442f285df229a002405d90ad020e010c24781b7008a4ffc93781d918761ae4351836f0bc20614236808b050230ac61c84e7154d17ae08b90168a6f02d40b98009017640c4294848f17c22f5c5f58bdb17aa09d42368be9009a11d43e342cd801202ec8188529059a02d209dc0b502e6002405d90310a52014402a845702760b3608a90168277002405d884f215a054c25880b5183e2f5423a82cc808b041c2f285df229a00240ec82210176123c021844d02764fec02281b688af002429b80ba808b0154029804500a202d43948173001202ec85686a30d720dc442785e119ae17ac6398cb918420d3c8a088a908ae22922f5c009017640c4294884f08ea31dc6128c8904d617aa2c5c47520c514de4278cda83f711e4831413b801202ec8188529089a088405a81730bca177c8a690ad180604ec398874f03f5113600480bb215a213c6064221801202ec42790ad016a494c0c893ff181a002405d884f016a07246604191801202ec42790ad108202d205dc0bb0322088422644fb8bbe179463c914d2539113605d8271089a064405a806700c609a42ef85e524da2fec5dd929d248a090c1a382ab2479117e0808400844308842ef85e5229a49b463c444d817606449468221a4da4a7205dc191001202ec92f9339016a177c2f1845f19b211342a3929303122f348bf8c3d04424a8c611444d88be25ec66a80b5001202ec92f8cd901f2177c2f192b3181600dc8ce875109f614a422684d310b22f3227dc45f181602d4959819112f61cdc00480bb24be336407c93390f8e30f429b84fb179914de22f80b5001202ec92f92b31816336407c897b006e33548ce87510a6d117e0c880090176497c99c897b0e6e02d40bd83850bbe178c22f84b1089a14a42a3860f0b16210c38a87db0ab6301a3edc73702f614a41c288430e2a49640e3855b1791162e05d800924be4ce40c8897b0bc6177c22f84b1089a14a42a3860f0fb611240418737016a05ec27d9315018a02342c580370f8e1c4c61c8bd70e4e4b2a2c5c17b180e2fcc5e982e10b161c9a3edc737016a05ec004925f0fb6302401b87148c1f002492f80b50e524c5494a445f801202ec92f80b50c1e02ec004925f267206444bd845f0e6e02d40bd838510be223c421885b0e1e01b438e87bb10ae20fc6038c390a8e4d2a41fd25f119e151c0c4883f22fe13fc343840f1859233e2728c0890b71cdc05a817b070a210c03687bb10b5223e004925f0bbe178c94984d31812301c273931517a5217e05d800924be4ce40c8897b0e6e02d40bd85df0bc600dc03687130f761d4442c885b09a61134294903890b7002492f8bcb09fe1a1c2078bbc90b302d429bc1c70401117e39b80b502f60e14004925f0086177c2f1845f0a5214dc2268075010e134c94a88430e1e01b438e87bb09f2334c5e58857107e30ec0e380b702723f745f5855f16d2308242bc1bd2631210e01b8039006a210c5d84737a4da233a22fc0b502f6002492f845f0e6e1f6c27c87cb0b171f642c547db8012497c2ad8cd28f8f06ec42d47378012497c05a860f81ce1ca494a8097266d) (ReplayFast.packedGroup 6 0xf341e388ad2226231a2aac30b20460c122a1c03f0086145c2c685528a7300fc02185190b56155229bc5190b56169a259c909096616ac26fc45711d911b623688e489670bec472890908db16ec46b44578b72235a226c5b9116910de34f8552881b384469b81c11d55101e13192f488070f5418c44019daa0d3c78043f99db617a479043f79c264e4475643f19e4a4de4709439b9a06381c0de8df486c705e471b4015811e03a400a940086ab418c3ce431986424d62187c5d11d9d0bee01f80430b1a153a17bc053009e1934320830e859b21cc2dd886e858f21bc2dc8874802703cc15990cf0ec21d6c3d7871f269a004c05c42558bd209549a6426182024e9a112c103201d08864b481fe83b3121c9f241d781c200ac01480a101461804130846a8343040c24492d708d5067e8ed917525bd06461748316819f1a1c24190b8818b408c894825e81874524049836280cb14e42a186bc80af13b42748fac8037011400d8c1300ca002421486450c6a174c61080ef17aa064498a401b8036174c02b84130035015e02b801b00ca00f406188c322d5015e032801b00ae033c07380270c6a19140048429018a06462e584d8819f061c35c85df0bca1a8c09c814301864534203836a80af006c032805702721034061d1a117be03bc64c4057a51a006c03280e70c8e009c201840d102d006e032804501ce002435b86470d72177c2f28191033e309c08d801b18b603bc07d8bd91892025c48b813923e2453439f8c47025a0aac62183b90186015c9218529086d015e628913124b62a4c1e4892a803701140cf8c27023601940d08045184e01942ef85e502722f64076809518924534621937702a600240228c590832015c031803b188e4b24106801b0dfe1e9c3b292b5019e09420cfc04500ca075c0cf8c5a83af0194022806101ce177c2f281d883230194022806101ce177c2f2819103ae316c0ecc0ef01f62f64624813905d64534200884c83af01940c88045033f3d3c62f419180ca011400484290bbe17940c881d702722f640768c49229a41bc0a9819e83af064402280650343009c9ad8c5e8323011461380650c8e1ae462d80ef01f62f6462489170e7e311c62883b90322314c1bf839b1595030e0228c43122e311c35c86a3068e0dac8a7875701860fdc629419f8bbe17842f289f9172e07a417b92c8827300f42f285e3096502de35586b7027215da032c0b7008a01940cf85cf0b82317a0cfc0f5008a174462d40658d561adc2ba80b7008a06840cf81d703b2019460985c91849076662e85c919b9075e00484290c8a18d42e384e080cb03cc074804500c2019400485df0bc2174c5ec8c4918b2245c20c855f2592117458f8b750f6210bc3ea8582833f068405b80f301d203d402280090852191431a84dd18b630846698beb1932336448b855f033e321432286b70c8e1ae40ef81d7198e0eec61d85a906fe2b1c4a1819b15ad067e03280e7033e42bc61d41a18bc2178c237419f8aba00242ef811b24f2279c21789ca8273122493240b7816e2f2c07d8bbd008a104c5db40b7808a2edc2e48bce808b019400480f101d6011405b9295175a245c5dd8153179210642fe81391766067c5da811b034211748d5926a8343054c2b08bc8833f00240a98bc908320bac5d88561031b0d54400413981e202dc022929501d62eb448b8bbb02a62f242fe818d009e2da409c418d8012177c2f08041033e23c209cc0b701e201140758bad122e2eec94a8153179217f402780090d561adc32386b90bbe17845da8139007e05fc0c68bc307722c1c1cd8bc503ce48ec2b88557050a27d40cfc5e91771063609c803f071602dc078804501d62eb448b8bbb252a054c5e485fd00120b1c5dc85e907e2191c35c85df0bc22f141dd8b0713ea036c41a8a82827303c405b8bb5008a03ac5d6891717764a540a98bc90bfa039c00486470d72177c2f0818d058e2ee42f4819f02722f141dd8b07112a2b7a0cfc0b701e201140758bad122e2eec5dc820d00124a545d881170376054c5e485fd0832015c032803b011a006c38187a70e924ad422e85b5034106365da8bb10376245c5dd86470d721a8c5e183b9031a009c0cf8bc503ce43248b1836b1806243a0cfc5e107362c1c2fe81531791063648b8bbb009e178409c8bc50736214c5838911209e17f40ae82e5179102de02280f90bbe179401e914d016e1ca439f8c73009e025c48b8cb9190a06340ec8c3b033e0e2c604834f103d07662f285df229a31cc9208c0925120aac7b8419f81f202dc61080450e52245c642873f1972191c35c8c3b077206fc0c88319198d064617d9196831b03e405b85e5008a177c8a68c730e52245c642804f007a025c82781130e7e01843ab875d0e6a063461091b501860dec66383f7194d063665c803d07e60e2c94b8c09069e04d2061c06106fe46d205bc04526ee03ac05b815317d2002402285e50bbe45345ed85e917ba17f42ef85e1172902ee03280630f46187205bc0b7008a025c07380e106423dc205bc04f007a025c8278045122e17942ef914d00ae039c35c85e1016e038417182fb101a054c05d80c318c630a46388c6d0bfa2c1c1cd840918d502ee08980090c8a1adc2f08c11182a305c60f92ad26b6083420c91bb160e169c05d876482a717842f18586818700242f48097008a)) (q (ReplayFast.packedGroup 6 0xf4c3ca40b584f6033a007c26d234a1c9c068800f002202d23e9c37902a91ef6142836a874f0ccc0cd83a68d371a6c1d046f383361bca33bc49b240242022cec43d027e00ca252c4a5084d14d601a8039007600dc70e8cfb09a63862261c48d02121412224c48d0a090e669f485d480bb225c47c88f311360174483405f87d6217202ec8e31202176433b805d11ba1114464866111321ef48248fbf105a1c3402f88eb10f622f43ed83e11189017e1ee87e10cc21b8c24d9081100a1bd434786c50732167445588c5032a23f202ec9010d861f4c36188e300ba017c26188eb25ce232433090810a6a20b42c490490faa11243b185bc913723542dd89068fa71f4c415902d0541226622488d4912f4e5c47c44c38a164e0a224c03500764d4a109c0310426130c224489582de0de4413930f1fdd0e2e1328267011200c4235402180420e2a2abc0210aad224e0108b68912300848fb488f804227ea1bac02106e9223601092ec8a4f0084293488b80424f1a444c0212755182e010860a910f00849dd488580424f322f8c0210be108fe010823e90fb00847ec469980421a6243ac021274121a601093a290bf008499144d58042135242ec0212419216e0108b608b4b00842d2474580421d123e4c0210f9106de01081b690b3008492348578042478a42ac02122a1214e01090aa8a47008429148518042424a427c0211fcd2136010907690430084410484980423eea423c02120a11476010851c908b0084827481d80422072421c0211fe500ce01080328117008404548419ab63e2425a8f80907f0ad41588ce2906b0ad41588d40873b0e741f283e3159120ce01084911065209e0b7814e903f10249a847e783923ada2c5c04d0b15095613b82548187062c0614581809a16023cac33b15dd1dfe37187e68d771aec4fe4631807218c21a8c6c10f290c9e3628350840b0c9c10246538d8a1dfa135c26b0ca504d60b5813484c30be413042a584d60a92406c67114e51f6e2d588848e4303a4a0046e9812643ea367c0930e410dae049836a86e3024c1b8436d81260db234ac0930d9d0cde34a833689d71ba427547c785324c423d3c09323cd1e7613992da8f2b1b8c9e0465d8dc619723b4c65726f51d961b393fc8ebb09e49674135822a04d23abc2c91ee1162e07c858a8c3312d430c46f387921bca0c8c26d218606423a4cd391e5e12d47924747824a47f4866436f81260dba39fc1bb25bd1cde39b8d7908ee35ca39bc475090235d239ac097266101960c5806501851cbe247841d234d1ca62f4852d15591c2e13982e705491c0e20c847308691bc625a92dc8d7f00d407a87108d1727b49ad854e8cff1bb419d92048c571b1441346298b762792313d20f2629186607888568c1f00dc01a8cf8871b0e342fed30f02a917ae17682e91ec9169e6e38dbf05ce374a2afc32122520c148108f348a8700ac01781b88a7319ac14f80bf05b5137e0f190ca896705c40a844578f2a1e5c38588310b3a189c37a444d87f644b2201c02100a2423a1a9c0ef09ce035a18cc37925790bee67381c71b050af676985e91df10ae632684dc80430084484422387be44ba03ec34d1da501ee0e381bb1a39015e02b8dd709ca375203cce2b1aaa071c77b40218042240a03bc34f069a3572021c0931f9d01062cf81b8807b0f0c15d4021807a0bec010804105420af4021889927c2225a021c03d0a71010635f86c30d82115c46d403d804200f415e84df00f2010444983cd0572199c03b4041804200f426f80790082010c03d937f089901ee010803d09be100c03cc2fb0542195433882bd110e222c44688890dae0f943618319206d01de17d82bd00f201dc03d807d089a227444b8a571126211c44f832f0266088c1a9444d85f60a8422690b5104a3efc82e88a325ca22ea226c8a725ca236a15cc2fb057a113444e888d114e1b1415c444d85420af4361880b104a3efc22688a105730a8440588251f7e20b43b7804100864174147831311460ae42fa88ba889b0af42598886807b00f4020829d07aa4852010c2fb089a150c2af83dd07ca22dc45988690042222c3b68fd1204e22e2010d0d1105a1dbc26f88a3079a00822afc8bf05f6157c64882a08abf1b0c46f4543857a2282226c2fb05420af429c889b113a226486888251f7e113229cc2fb054214e446088b10d86415229cc2a10caa0f8c15d83c905f6215415086710d86436c428446d8d86324215dc3e305751136409889685f70a8417d844d0d7e40b2226c539089a16dc476444d8a86239217dc44d11da16ac17d846c889b11344128fbf057a417445044b3a0ba222a15dc2930cfd00fe1e3868a80430af444b828f00f6008412f803f007a214425980b305760b9c67e44df807e010404983d31f9d12ce42881331145115e02080430cce17e2201c07900ee01ec03e884886330f3c42242bd920612cc48488df0d860af4448831908060a841de88c7101620947df8813117d0af648184b311be1b0c48480410086157c45f86d70c56231c88988ad09be1a9c35d845711da169c2d4885d0c72129c2fc88cb057a23d22d3c1ab10f9115e22b890889bf22fc48184b311be1b0c48486d70abe18ac4639113115a0cbc1f482a30cc61bc4417874b0556010c1dd819510ba04cc1a981d3044602cc47a88cb0cce186426f455f9206) (ReplayFast.packedGroup 6 0xae6185923f057130c619d93f4972f30c45cb8d6b037a3b125cbc1bf186d1e465cb8791168108667f0821906dd30e662f8efe80f730e403d81bd19fd318e0dd81c71a492fce5f98d8e98bf356c0e38e3089b318d432284d8924b48641da892498b322547bb4c5585de3d4a096c6b90d6e04b2629c1c31d591f263e4836c988f4864019400f86f6003a56cc5e1189a31646098c47259215841bd8ad89887062c8bf4c3d9aae071c7174bbb811e2eea61dc27d04f609dc7994909a13e37f40de8d0c8f23073469a439b8f220e6c4848d191bd530e603d8df0976b347c0e38df2972f07240e58d0895c72e5c5714bb1a1322edc8fa8bb103762ed25fdc06506b22fea61bc1cb1a5130c67898d39038a3ab2615cd17038e37a2614ceff0d0e3cba612c5eb0b4d30863898777062e0b9c1768d98983f071c6bb4c1d8c6a191c16f4c198c6a191c16e4c159c7e06ec7604c119dea1a1c7874c0b8c72441a19cc63306712fe66058bf91c25302e9a781cb039234325fcd2e11a712b1e7978bf91d992a5e54b8ac6980b0b0487c4bff838234d25fdc18b21752fe60dd8e4e97e7071c6794b558ce22d525f7c6c923712fa67418f8b06fe3d521bec2d306f92f9e31c938a932f265c1e1899e97bf11fc23c8fac967f05cc0bc8b3e97bb05cc0bc8e349777034417482ed1ec510062008dff1c0a0d24703434b86962eec71f834d1e812f560c292ba97970d347cd4bbf977e383a03ece0300fa3bca5e4cda709da3c9a1a5cbbb06960d2470d4bc79c5e3da41a68f36946b195432c8a34978b50245cf4bbf9e0a0d3476d4bbd8d8a202a5ddcf3d1c6a0d3c7c64bb9809a012c0238dba973700dc01d80351a0d2d8699d918716c1004e0098ce094df29bc5cd4bb384f209cc70a4ac7958e377c0b78e04975b09a413289e69757012c0248e5894df03dc5374b9b94de03ec0798d34973300dc01c803519f52e5e3068ae4972b0c849f64a47a0de46145234b8b8d0e3c624fbc287072904c609889f68c2f185c3098b9495c309f45704b87970e3e4c749837b1ec52e1e5c38e8506ee39d25c3c37906fe3d5a5c2c37906fe3d625bdc27904da3b8a096c12d10892dd62f1909695d301245744aef80922bba541c0f715052d065a08e0e94bb29745414a9782e62a5a5b4c27304f23b5252ec0fb14b92ab62418aac96c3179435e4b5384d248dc4f34b418d0e380a59fc6871c4d2c7e3438ef295df01340258e7295d3012c0238d9095c309dc79f48b5916a3b6256fc0530502022a200c40106960d3476b4acd84fa09dc70a4ac99cfa12d473f4a2784fa289a1b1c8e306c52b1e0ba817302d63972463c04f118d2ab623f8f7c86d308e41c88368954f0a14144836894df29bc07880f91aad29be69680f51df503a65378d9b01d234b2075c0eb154e03d40778ce0954f34d40748da681d703c407c80eb19dd08be117836e83f707ec7c14a9782f205b46f14a93809e03f40454a83a2ba45646e24a739b0613b47164a6f81e203ac673433f867a0cfc3e4885f084d29760768da694af0154243808a8887110c0454a5584323f841b84a2f81da03cc670401585da00523dfc0490f7d07ee02681fa944f121480f4a1785ce0bb46c0489582362252506c6350c8a1372504c1dd2231281e2a092a286b7024c1ad86bc93fb17bc2a2844e818f0b2406349fb8096011c6cc49f9809a012c77549f593ea3dac1398f3e93eb09d413c8f3a93cf09ec13e82711e9925ee108901a92d70be44b4c28104bd24e613a837925b21e0c3c2873b0eb24adc0a7493782d60de418c892ba61e0e22492d11500651aee1a186ba92371a143274917922a02cc4ce47918736072c3c84911816644e2487d21907d62be2484c1c3038a33e21cdcd210735003e174800e8027366c6cb8d990026368a481c813129123ee0ad819291ef0f6498547e983721fa401948f58532177c334864e807f0a4401f439f9faa3efc19983e1073d1dfe25086730efd23ce33888f185220f1c8c64557809e155a476c48504fa4d52475c4752625239613e803702ea4672471c17702f605f470242e189ce0b848eb845a91bf134c8bd48dd88f64e0427c48db822a49aa46bc6e323bd235604293c2916337dc75381c71a4522b645688b08433086413148cf87be2532465cda71dda0ba477d48c986620ccc54b48b1916228ba101c1c1037a38220c9c2030325231e080808a918b1b940dc48bba092411a3aec1790eb914ae29586bd21ba06e241ac835117522ae2db85b912c922864508d331e16073470448a19156072445048c387ca249a460c98512a60f844a248bf856e17a452348bd8106022419648bb9e820acc6b348b9856635a241fc83f1b5e0acc67548b194120f9450e48ad915a22c245bc03b007200d469f43818dae0e0245ac5e91e2922ce7818ed9069a382200ec01d260a06e23e0c1eb0f820382197cacd065e2a8a458ca2907be2832456c3e307c2281a455ca6f1c7522a607280e30052020412f43a385260f8c1d148a78956223a452c6bd0a9a10a4004453d8a7a204a1dac34303460ed2451cd4703963b8a450ce090396341244fce01039633f23f2c6e70fc920561478814913b416c12f489b86be48ca44cca5d07c20f9452a489785120a1c16b487b86d60cf412f47db8996111a3eac04922ca11dc858479586f207fc83e8826819f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2437186dd120e242c1508b5b1586195436282230ca616d4547882d105620945c890490fda206c7ea890d16da2c242848bb5066a18b43f781950332065c9be81ed03de1bf459c921f262a1c6c8238bf5245a2eba486c683121a16aca0285af0a4e19346c48b389b1f16ec57a887f8dba0ccc1e4839f07c2188e311887e9b130974836906095ef2bdc5764d7b8b8e2ffa6bcc5bb15e92bde2dd8ad28d831b0c3608af695330f3c1e48a9895370f3c1e48a9a8d373f845f3462f8d3618ba40dc5db0a26206a1d1c3e3074535de8239049105a47926bac51b21f907ce1f581f290bb03bc7b3915a85ef12b425582f7006507ce0d581f310b935ce1f590e8896f1b1425b48a58d5622926b6c39f1049359641b87070792479246bc6c511ad2ed637186c30a1244349c94a17976a285a6acc9771e55355e1f588fc97973cbc5e58ecc9a674a5c6284d0584b6474a37cc3c90caa1be2458c79710624792101c8b1040634cc0dd8d049a5f1adc3558d56942f381469781c11d450e8e9d98fc907450ba617481c7142d355e35c885913c1003e076800e84af095c1824d5587760f6a253c6eb0c721904253933c9aa71a8c35b91250011338e13d8ce2941b00242148a0c9aa33c24709834d1dbd340e01b80351a05229635186b90d6e229258fc1d9163e295a6a3c287048101de68180771a7923d647a8299249126b62469332877f0efc4d64d438a9e123488048bf9e8e3e746b688bf1f510b26173826d2495031e06382c90052462a4cbc04d008e36921e6c379104d0efe4cb83bf079a27126a0c51d21fa00ca69fc6ed07d20c8486f841505ae302c19c88f5249934ee96887528bf319a42fc4d3787920aea44bc415112e0e5245cc17102fa3972158c2b11e8622e47ba4d3585da0b9c6de4ac58d5a1532551c6d50dae250a15ac2b513fd27069f18f9e93774dd455183c915890ade084917a856b26ec1f089c085630ac46ac82b71e710ac615a82b11a85289e0be8a269a5b12342448426941f0f445074d25878e247a424c1ab109133b61598ed699cb0a6c019422f872208ba19fc0930a3e0cfa588c07b16d209e45da48af8c8e1ae444888ae95232a4483d8b108c9319248e4936c867b31840de8bd0845f0cf41174c2b985639a25f9cbf31b55325e6a78e25038e3bc2639d11b01ee325a50bca1705ce0bb46724a1798e633b2174ca171c460ba46c44d2387d607b260fc47f183d348633182910749347e23a847b1f5d346668c8eff01e634e268cc0f701e2356a683cae1243a279a67fce0105ce3822679c64510b23f0a653cca71ded33be0f883a903d507f601481fc895312a40704ce789d213946d2418d88ea0632170c47505c10cfe19f86c68c9318dc32484dc88331064239845c95932b246884ce384ee09f44f383731e65317e69a8c5f1df53216176872080cb01945eec6a717b923268828c848683068c1a0436382e60d8a197c8c9065d010605380408fa705b43e946298b7218a263fc16b23952f7e0828c7e9127120c5ef436987b20da23edc48d0fb51d1e0f087468d27013c44940ad8cae02b219bc693066d335633a936490d300b4434419180960642525c299149502d607d80b48d9b01443664c0f8dbe222211fc093047d21d604988748c171b7c30548878126221a5f7cc0f17de3182669d16f02ad33460f892ff024a00ca667cef302ea380a666c04d008e376a665d19703dd332607b80f91f11331e870931d0af5331634f93ae911f01542b3888e81af0bb407680d7196b420c18b4c3b891611aa5a9cb53187532c62b581f099571bb48914ca985da0342472c74d0ea21c8c06b8dc91b1e23946ed4ca79a660acc76c4ca5800649aa651c37906ee39e2639c2e91a95307e23c8dd497f71aac3548c731fc92f7635a86b917f52cfe59f8bdc96d32da476982751de5261672d8ef31c063bdc4bfc07d126d0f7e1ce897f161e0f7c576497f873a2a3a4bbcc1f1c9925c65788a3316724c345674967859e3fac0408242915725c445589670b7625da4b8c97f130a16d44b8403d978a328c306857917422a1c01e8b06994715e45ce8b05007a2a1264dd2f7193632762dc85b71689326e5a585bb16e132661fa923303d9325e73d81fe992b18cc31d8306991303e407b8eb8990f3a843438ea897df06ec6204b1f84762fba191cb1f1e090c7e191831f0115314e6438c531c2606fc6fe4c53990e07246294c879c863c4c0dd8ec4990b1eac133833d06d5086e981834504360b62641c6871d7532067218e3906923872637cc390d0e31bc61443b79fa2439c1db4b3196622cba63fd2712385318e6318fb48bf308d42fc4a5b85de296a63bc1c71a7523ae27288ea945f071c6a840e9945e03a263acf2b09da36aa631c4ed1bb92ed65da81bd037634025ffcbff1bf2318c7544bff97fe318c0de8d0897ff2ffc7074341834e0d040194c6d98da3c62639c66b058a193a4d6c9b3132a0f1c4d6407b80f63f1a62ad17717b128be07b8a2e984b07040e18d6a950719ac14d82da8d3b18cc34e4a5d950629725e3ce2f178e3da449b8f78979706f46bd49099e962f2c72743f792120fda604d2811811169e61285a718aa3dea638cf2f18df393c0e38d7a98db35b40e38e44986f31b461b8cff039638a2636cef51a5a07347014c5f85663b6a007c16f001d30de0e381c91aa5) (ReplayFast.packedGroup 6 0xf3c03b8a0e86970f6c45085c306a2156433384d1048e0cdc37783cf02ee291403b840f244230dc64a88bf01eb1a1c1504077890a01dc1a5840101ea41fa55ad3db06a10ae68e482b8895312a426e4ab3a35208ec52b4aa1990e2d040e18c10953f026429548a384fa09c44518512952b29ec7834a81a0c6492c3a981ff1df929fe3438d9a94f705d40bc8e10947f33c451f8da894f329e402680471bb129e638993290f964c042748dd894ef1eac810903e94db200468881c71cb5286650c8f7494c7422c27f86871b81296623e8fa0948b283c788452b85e621540ae81b882a714ac2b8863702a5290e02480471b2528fe0e38d8c90bb367c75284e910b905de51f8e0702ee3c42520c04b008e36da51fc17b02e63902324c6491c0d28f660a8f0e94734edc76146ef8dde2b0a45fc8bf106a22b251bd17b0c464ba2519d2af18a1262e7c68e8d1ee6262c6e64a2d8dbe1a12213c0330a46109a1a4c4010392072c680834919f5286e6f281c71a2528667c78e8f1b9e003c7af4a15837a35a2509d24b05920bb46db49739c1e399479088011e5a1cf439891cc8c933c34788852d1d4a30444b941538a8611ac244901d0c92054c5064a0f9c82071c6b4498b801e3d72486c90d037e07246fc490d9d52070c70746e189d2367a348c6e115810ea65fc83a917e6102434849079ec23e7c1778dd091af367c78582ef1dc922c680e900c90ff3c1c71b81c71abd212e24087149037012c0238db4902b3af471981bb1e01202e2748d87037636520acc14b029245240ac47e5a4320bca3c9c1c11c851dc677b8da11dce09ec425476f996a0342380ce511e62071c6be46e185422a5452c86e1153d0f061e783c116191be63d58fdf220a0b5c25184148dc30f2445890948cc30f2450743a3953e0e8c0cd8ab487472a7c5608a5907920e8a288c5110cc10a5636e829515411b761e583c1079e28b236cc4091ef51a461768c388d1b156c2b08e8e8cf737447488f911eee003c7b0465d9dfe3aec0de8d5a8c5b3c249b58e388a3338e478481c71ac1145699681bf03963472289cd5d22d23c021d4c3f70752391a288c3cf07a2284a287c68d0fc914268a59137146513ae6bd83f6897713543d3449587a20f3c50d85b914210d460cb83512736326a1d2c3d1079e28521a8c1970a2a0e94889811906a2143c28484eb0cba16e45c183d114810d462888351092a16ec5c983d1148912565a683d114710d4628983510c5a12ec2dd8a35162a28e437a877127950e960cb8495040e0fac28a93bf00be0e9428c850e874b081c1f593bf00be0e94288c5b70b6a2d6a24ac1970a2a06ac24a850f0a22197433083d10b722902330cab3079628fa32ecb4707a228da287cb73147a0f4428746538d060c2a1a8ca81169e2cac1a88a448a23146428745098a122df2275ca3509d62d1c53c8b2306a228fa275c6f5105a1dbc2758a7b164a4f2c52044eb8b7213ac58993cb146d143e5b98b3d147a2c746bb8b6e892b06ac28783a5874a12545a7450f832a16dc28785110b6e16d45ae45118a2216d42db8677163118b65218a7f169a0d445944625a4663fc403f93b08c470cac4c54519970216e45a245158eda326a289c6231719143e56186c5174d143658b85b91671141e07a932886a313d440a4337978a2e8a197d07515210a5e0f781ed2546189c101429587820f1450c42238812171c5fc41998d862bea0cbc2231702088c5bf8223032e06645a285b916e1066657f82a107922d545bc832f168a2d7c36193470da617641e4865505764794416882520921fe43f68fbf206a1c3430a861300ba2d7c19b86250a0e14342878fe91642411c830865d03320a5c14a80610e0242da197c6d307924e340ca835107c22b6a111c223174e065c11182a1161e2d6c19784958b6a2e42197cba1065e12544158b6d26ce0ccc5764495a7262db2197cba107922d6c9c68195280a125431681a50b5e146429486d90bb219545aa820707da0bdc97f820b0dc2229c1978ac30f262ef446b8297105a1454289904900ba242c59c860d0dfa1da430987a5086918b632a86e30c5a20b440586910cf62a3a316c67905262a3a312c6e30d86443437c43359f4615747454223866a088a311c5bb16910e962dd8b4a866b35e42dd887f15a5065e0cb83a517022dfc19a8b6f0a1316e45a14335866a2bf42dc8af2866b14242dc833515ad14261e48ad1167a0f8436b819b06a113ae53685b914ed0e965c08b7f05422bfc1e483a516be1b0c9a38ada874b19541e482bb0ce24e34a0285af032a069424a864d164244dc41688251faa0e7c2758a6314420fb417b832123a90cd61f086d706690d4632a8671208640dc41b869124a90cd619983c90c45065e19a8ba7066a2c3c19a819715da0f748298c9b16da0f241ee85af271a06545858797106247843308b34866b065c11183dd07da35e436a82a103a30f2432a9043057620dc3838fc4832f2bdc0cb83351b1e2c3c6c783c906661b741508b5b0caa19cc2da8b910ca62db4361850927262ed43128351105a18b41ef8b9d20920e940e8937d12e21c6e8238a508ca70f249c6819523ca20b441287ed1faa24341ef8b0a8c470e7c3114197832e0cd65d382238b762d620cbcaf71b1e2c3c57b8d8f065e081c0cb41998caa125c27a9061208e12e4058924a832f)) (q (ReplayFast.packedGroup 6 0x27ec7968f2108fa034a1c7c0d30096011c6d940f581ea0f7c63640f581ea0f7c03c4363840a21fc16f80470e2a212c23e8f9685bf33a46c281c71b390b061748220840b0d8c4718a9481a729bc38287130e2a1c8c3a88a3f150207fc06984e91195036e537923306a2056c0ae805103de080c50b807b0b020e3c36f820505824c0c16f80db23aa1a0c44442df97fe2ec415587ab0c12096c2d986df1762181c31f92250a8a0b265cd82c90a7e34aa12dc6df0b62181c31f91c9244a17bc8d442058dbe080c16f857108ca0f7c102829923a6096c04542c980960b9c1bb82c914c213cc52f438fa46601ec13c8bff040607bc5d88a6f06a20aac2ac838f0ada1b841608fe1203a2e6c25482e3060e088418b91c9200e1ddc2d9924b0fb214a402585831ddd12a680e82d10d0a12a42d985530d42301421184ae8fff08b404544a9a03a12a426e808321491b8603d827917fe29bc1558b9907be0b8c11090072522242c46c85b911dd0e3e13c8a6f05560e3c7f083df05c60884307900b13f2492a1c7c27914de0aac2ac8b99071e0b8c5258221062e19ac80587770b66492c3ec8529009a160c794438f85560c941c7458191c629ea1c7c279071e14fe3438c72871f401c4fc9290864b099c13280290102038216fc5170b6614e4541852281930014919835102b6014403b85cb0736078c0f082f30a7e225c194884f04be032423286088193001403b835102b6172c919839b03c6225c194815d0372029431181e10a7e010417982df14ae1a1406482cb1f72091216fc5cb00ee0d44002815b24660e6c0f1889702ba06e405281e10a7e010491885c30d0a032415f86a9052b1acc2b840c985be1944334803d0541001603b82ab0b86172c1a885590ae6015400282c3052a032420283f5059e07c437281ed01fa4c5429581b90a86237c262869f0d521aac089811f22ae2a5c8cb846b16a60b8c8de8471064a0e3c1d180f7178e39fa1d1cbbf12e50e3e07d80f913090c96192804b00922eac1108e6c864b1c1492587130e761d440a881ff1cb50a561fe810705290b0e2b980550dbe2a7c9ea40c98b96032420a83ed000a0d442e1857300aa01dc1c7854305e62a7c0f2936f04ce1aa436886ab023e0c9454b8a5d0ae628644c5848115d222fc342901d0b66471c25882c313ce298c8ab8ab0871f172c9ea8004819300141a885cb0b8615cc02a807707f6103c8b786e503da45ec46f852b0a860bcc26b869f0dbe032414c846b05b2022499d40c986a2172c2e183fb019100161a885cb0b8615cc02a8077000a10241fa86e503da14ac2a182f30dbe032414c88bf203a11ac2d991c90112493a064c1ed0dca15cc02a852b0dbe150c98d8ae6800b170c1a8857300ee172c06483fd07f60b5c60580050a86079408888bf0b6649dc33584dd03262aca002c0c907f60ff41f683510b96170c2b98077073607ac0ac86d10dbe0014192c9bb07820e8a002c39b06a2001450a415990120562002c8b905ae1eac53782ab0ab20c940a48113000a279c55a81ff0e9a1d4c39d877902a20c743438e8c864b156429485471582050c0178027263e11aa064c3510b96170c2b9805500ee1b940f686230a561aa4064829586424ec2064c62306720b5c60588f5276101de2e185cb06a215641ed829502ba48cc330817700ee47c49b781ef147a0fb41fe83fb22b220541928481019216cc258885d03fe1d4c3e6880b09f103268f891590a5216c406580c9010200a4120825f148203444258b6904ea09e43f38e16864b28e478840d1806e00e470b40778b960f6c14a92330b8619840bb835102b60574028839b03c6078417981b9114203ac0468a451a060e3c20a851323161ffc1718851064a11c437085b3096201dc23280d104ea385c76b81c71a79034650781ff0e9a1d44391858101a2372a507cf0f1b3e265c274932880ef0f6c20a918b0cc2144c68185c3148a03ac0bb83510ab2098c52080768dc31564294851727ae1b823ffc5cb07b60a54919839b03c60f7c450438fa466228420791b71a8e0e5461b830504d222b441f88350d0e0e3a370cb99148a144c0bb83df10a20c9423882630b0629043ec87150ea209d413781ff1da10a562e185cb06a215cc02a829523e207ac0ab8543153e020c1a5c6df08d50a561a583fb07fa170c2e587ff06960fec1fe83ed0b860d442b983db0b9615642d984b1141e1b7c23281590736064c0f28111003a09a4370829513762a6c2dc8a988dc32a5c61b8a6f148a340c5218a590dc2262a52cc5131a061eac03bc077144d283e53783510ae60f6c3308a0f05e6079493b8267148630dc54b8a451a06144c4c582790dc3120499492cf0dc1283e1cd814b0292021c86347ff94de0fb41a8857307b6156429488090dbe198450781e50736151c50a88b907161ffc6718a58917305ec45c4ac194de02140b48265175a296250acf11142a3b0a52ccab503fe1d443ec85830902296255acd311756401c01a93548fff00b43ff87c10056009c55a47ff810602043ff846a805b00c40168ab588d6021c0a14a0f8ae607ac2a188be8cc30a541e08660917f202436f93db08d6021c7f8434b8b860d442b9805507b6172c2ac81f10dca07b48f8852b0a860bcc0dc869f0dbe047c4508ab50b660d2c235901d010e022497890ef072a0cdc3778a970802) (ReplayFast.packedGroup 6 0x34474b425789fe2d043438a6c81b7012c02480071cd6343c73a86f11ce101ae1028b9914de0d442ac81e100d62da406d82a9200e110420f85b30a5215141dd92250e4e265c38a8a3f1e363cb41768256883f12c426884c1083d11066cd8efd008e4d5220fcb69173229bc1b1899700da1eec0698c5f177e2f245084363883a121c300846a855308742208cd1083e193c26882a90b65036e5b481e1040a2e6453783510ab20b4406d85b30a52145c2a983bb06c61b2439387770f960a5412b844300fa413477e44438d0e13fc18e8ca701660bb4670443b90be099a12bc2a1214e29fa06dc1e10ab212c42d881d70416036c912937f0d29036e1688b69040a29bc4cb828b18be036c78241d78b62075a035c1e102220d440ad8205173229bc97f855903fe1d343a887530e4601ac12b85b30a521514912843b04d2110c671443b840a29bc1dd805b09061cdc63681fb190a0b7a154c21d08823344327843d0cd9095e0f084d10982193c220825704fa2b341f38a2e84af07841028a6f03fe1d445cc825705f6011c38984831879095e0f0811102b629bc5cc92ff0ab210ec15484710116095c12c868485bf28fc84482de887708140ff87530ef22e6497f855919a2148c21d841d0ae21b7c13382e30636185c1544441a5fe0c1410e8cd10a461074516857080d7081453781ff0ea20784088835102b62e6497f855900d616cc29485170aa61a7c36485710cda0ae467183bb08e2016c5568483011631b42208259081a0bb49ce8a3e8883156442f826705c610321ddc7d907761c4a206c1ff0ea61de43a887d90636185c96783bb8b06011c51f42b9860a0874668885f0846246a035c20514de07fc3a987cd03c204440ad92ff0ab212c42d882b903ae08741dd826900d6022c132846507ce30f41f7c4f9260213a46e143e784e62ecc13c8c768777081453781ff0ea204445cc83bb155a1c4c02382fa877708140ff874d0e462e6407a8c6d055211c404582590716307c39b808f19510aa610292cf008e41fc51f41d783c24bfc6688523108e129426e92250cce1a52020c5cb14de00141f592ff06a20e5c2e1855903da0a9c0f7815d24660e6c5ff820300f610141028a1716220f9c02081d70b6614a428b82a9200e10342c187dd0f460eec13388b107dd0eee803807b17fe17ec36f857103b2179c343861a855307fc3a887d90906160c1548d0b037a37ea154c1c70376349a0ebc8af0b62211c26881d680830e5c53783eb03da48cc5ff820300f60f9c1a8815d054e01042d985170aa61a7c353857107de0eec13382a910bd01062d8804087cf2e6412f8d2b00960ddc03b879b0e321d9c8c4870b1db9097e0ff84af0e9a1c6403b41d78dda075c15183010c9d075e12f82670112020436f80e103ae15c401586a5088101de173837707cd01061f581ed096248cc03d8bff173229bc07a82d1008237ac6ff8cf91682024403b40f583fe1d4c3e680f4895f12bc67e81bd1bdd12be0e381bb1a3503d624180d38d0e13fa068c52d0b0501de1599078808329bc3438b3309fe1f2c38988d30b7223a2002c5cb06a201dc002815d00824dbc06883fd0642332a068c351000a0574020936f2466056c03b85c30b961564069820501a20b3c20a83ed03ce1eac52e83f901ea16cc29489e7084e07fc3a6875109061c8c3ec84c50b0600dc00092c51b1903d616782050962134c2d880f485170a2c01b803b1c150fe64868a3c851729e4994884b1c1a14b402b40f594ba03d40ff83f90ea6120c3e684f909fe1a1c27487e71b0503d65508a9d0c9103461a885cb00ee00140ae815b00824dbc06992330b8603d41fa81e70516134c2d985290a8a46e421384af006e00e406881bf1bd90a2e03b85cb0b8600141a8815d02b648cc020936f01a603d41fa81e707da455c14585b30a52145c2a986c9095d13163ec87130b06012c0238dbc895f297410283510ab2338c21381ff07f21d443ec84830e26160c0238dcf03923632213caa105410a2e79a835102b6057402884d7017e030416c829b0a4600cc6078267094a118c145808a87f3243460a438f8e2610cc02580471b7103d60f780fd012e4c5409c9337098a16c429a80f519950d167968f211c1e14b439942d185a23cb423e8f2085a3120423d8f2284ab0c5c3bb87a9249610cc0258ee881eb4e1c671825501ea0a5407b8c89037638ba14ac3f9177e2ada12ac2e3040a0aac12a822103fe2ab43a8871300960a548de8eb10376387a14acc2f03762ff212ad38705c612c410282ab200e0a548de82551dc23b4c03e863084ab0c5c925877700961d6c3d48ed104aa3ba214acc4b188a315c917924a84b70b1409c8097201a096c10e842684b74c5404b80fd060246f45fd829482a7120c27c40f581f603e477e8e031da601f43948ef881b73cb47938f211db6470470740d387f610148b7839503de0a1c04b881701930a648cb4041800a48cc1a8815b02ba01dc15585c30b961564064840508120fd453780db03c20bcc0dc804102220d14046820501ea0b4425487ab02a6279c12d85b30a522c7c5cd838f058212bc069438f97362ab41c744af858227ec803929084b7283412d901d09b912a689490210609054e3d586090d0a054c2d985171aa615c4354868082a7283434086a10d521acc0a940f5814a0b6c91f80f481a7))) (q (q (ReplayFast.packedGroup 6 0x3606d89e714ba00340ff89fb08821c4c3e58203273a3cb2101ca5d01a5036e241848508fe3ec2006c74f0f321d44389800d071d016e1f585c300ee10541ea91f103e248cc02d4077880a45bc1db8157053a4c2202dc3eb25fe22bc3768559082a08141ea91f114ba07bc8ca92e90962134c2d884d70a6a17d434a8ce3244a010444987130ea207fc1458294808301340238db1245e3752009c0050b960fac97f88af0dda170c1a8801300821024142890f04823f44896829d06420b2c1a0900d0846119c48d4041802600141f583970b86172c1a8855914de080c20a83d5243a010491981591a461b7c93b8ff10a52151c0b489e700ba016c5d590070e0a1c5438c8f071dde3c6c03b8efc80b7279c0ff874d0ea61cec38c81fb00b62ab45c381551d0a39d403b8e928083001400982030b86172c02080da84071014143890f048a47e412040db87d60d4453783970ab2105410283d5243a279c001860f1756401c03687050f761cec38c80db0406085c258841e842f29bc12b420398da3bec03b8f04800708140ff874d0e76000c0fd8483170e05541dd41fb83fe1d440fd8712800700dc01a800302a233d20fdc04b009241fc73b41d794da380a07ac0db19fe0b9c4008e6081b739644008e0080b7016c06a84811f323a643e98faa8083004c00283eb06a2172c0ad8041082a243c44b8d46808300141f583510026172c2e1804103c229dc0d38a6f25fe22bc3768559080a0eb41ea83ab040a036c5dc89e70392183c07a41c993ce2ee41028a6f03fe1d343a887530e46072438984830e6e07ec5dd82de839300dc01a800119be4b1468440db840a0c141a8815b02ba29bc97f8559244a279c03581c91736036c4fd80f5a00e01b438284410fa21c8c2c48a3f1e363cb469a90a681b707245cd89e7040a29bc1a881ff0e9a1d44391871701b603d20e4c5ef0a8a1a5207aca6f03fe1d4408883510ab203d404582310d2a14a42628aad05d2103207ac74f0f321d44044847104921c4c2f386c9001a16cc258838e81b7082c08889e7040a29bc2ac85fb08ca022c11886950a5215145cd84c500b62ab424182e905be09443908d4c80d700cc123885f084617b448d404194de0fac1cb8709054e01ec1018d47243a09041028a1704d2097c30790071a56012c1aa8076802700141f58351002610241da8041246605640a186af010a01fc85f90f10659010600283eb002610241da890f081e172c97f85c306a20e6c0d38033008215cc0c9846310a24fb2020c3510b8600141f580130812243c1da85cb0736069c035840f11460102035c281042e098c1d9885f201901062e5801308120e6c0f080eb06a200141f592ff121e069c29188a1081e170c1028b990ab201ac8068571177242fc1d990f10d3e1b7c31d85f3066e010407a900726aa2912035c5cb002610241cd81e101d60d440ad800507d60ed448792ff034e00cc450840f0b8608145cc88af0dda156442f841d08c6108c428884f0d0a01044fd900700d60ecc0eb863b0b6617d429483370e2a03d4522406b88021bb41d885790c9d01061028b9903fe1d4402083490392072c07a889f14b6337a020ca450a2629048444013800a172c1f583510b8615645378041002648cc93b8fed1fe205642b985290a8e152404281690dbe22dc2fb8b530c4a22fc01682e3082e098c0358bab200e01b438a87af1e463b742f4843480d722dc0ff87510fb201ac55687130b060124740406b83fe1d4c3bc874f0e3a22dc06d831b0c2e4b3a009c0050082069c2e583eb25fe0d442e1806b080a45bc487801303e2215435790bf01c1004e00280410346069c2e583eb25fe170c0358405121e00cc1a88523114230dc16b8b9914de056c0f091b7072a09a400983b30c76190c305832313f6401c158841d0ae21a7c90b833701ea05dc6988ced14250ac62e585c3000a0104035835102b60e54191900703c246dc4fd840507d6004c1d98643121e069c0d1860b0c7609a44508c3705ae2e6453792ff115e1bb42ac81d70bea16cc19b8529068a1c541588d3515010c8e2e585c3000a0104035840507d6004c1d9864303c20d4448781a7034646dc305863b02b60e54134830525fe00cc2918c3705ae29bc1748363083a15c45dc869f242e0cdc53e832305d22e6416080b510690d8e2e585c3000a010403591b7080a30dc0f083eb05d2004c1d9864306a2243c0d381a30c1618ec0ad839504d20b5c5cc8a6f25fe22bc376855903ae17d42d983370a5210341a2c17701eb12541d240138b96170c002804100d610141a8815b072a09a40f083eb236e0c140d181a725fe243c01984170a46228461b82d7173229bc2ac86a7201a217c20e85530bee16cc19b84b101ea27ec00982ed14fa0c8c05a834481eb0ba453e80f5064712540bb40f581ea20d4160406b834e068c1f592ff115e0d443768415075a0f541d5806b0ae60c8c20e8033043a0d8c20fd3db0b650d8e26884c106c50c8e1028b9914de156421b85b309620aa480483a305a20f9c3e584ff16820c8c069807912fe396a1f3c7d90e2601247338ddf01a2398a154c205173229bc0ff874d0ea21d4c39d87cd083e0aa41f38a6d15990aa65378713055201245368de0886f145c21b8808883f120c63683bb0fa6200471a43bb890a3a6a154c7d90e2601240698e9b1bce) (ReplayFast.packedGroup 6 0x15436f91d510a9015e14c84a905b500b63698ae4800b00b4006800506a2173402b8b9718a648cc0ac80b703da07ac2b986a90dbe47c498a919303420c0c8934057805a32640028351005a0fdc00685cd0ab2102420283f5264a081447d862d03da4efc0f7815d23e2025c98a81391fa20b1416789ed0a02216c25f8c931a0a096c2b7856d08d6105c02b8bef16e9015e1fb809719260b8c4f69157262a12fc258868b23e20aac13c86a10d2a46f42f3805701ee3cc479283f10e65015e11082551e6211f4792402d805a3fc41a89277242648cc002857f0ae62a9445f402d86a20014016800d17f20adc25f93210b9a180c02b83eb014d015e02b82b6814f4bfc04c890f076a080c8968ff70066078480684670abe1a12035c379071900b61fa800d000a0d442e692ff00d648cc0ac9277023e1b942b9869f0dbe2a94016803280d70fd41a892ff001a173409484050812001461c851911f609e403590ff04620aac1ea82f30a86029c68c823b0206078480785728477391c6688bf3011a0bb43b740a78a86140442d80a70a5606e436f815d2751029e33580a70a7208ec225423186a2001400685cd00d604a42048c39080a146413c88fb040a0fd497f83db0dda0eb41d581a7112208c42b981e101d20d442b981e10ab21c046668485273a41fc3074231987209e41a892ff0ab2122491281f10206324c0458d05203a2e6c68c8701185601249ce406b86a2003409480050812101428c85cd11f608141fa8e4725fe1a7c35285750ae205740f0806b07aa150c0dc80a50462350c29c84a907bd08c607484890d3e30e413c86950cd20b6c11d885b046101ae1ed81a7075a10241a8800d02521a942e6869f0aea07842b886a1000a101428c88fb040a0fd4723806b0a9e1b240ec901d097a132432986010752325c1bb8a6480d71a941a8869f0aea07840748571091230e413c92ff0d2a08c442d806b1a0a0c2c80e869c846315648f68b9b0e022fcc023939c80d71a9434f857503c205742b886a70d461a8497f885b0cce01ac15c843b04b20e2a035c6a30d4208c40354129856e4c841ea8057a6de150c0ae85cd0a0215cc161846a802f3c740de8d6e802735f40de8f30801b00141a885d50b1a45240068bf9081200345378351000a17542c6914918720fdc5fc8591080a0fd428c8e4704f2004c15583d5002e1b9454b81b90516044c09480570f2a30aa02bc5d50b1a45241fb8543187209e4537925118e216443078c61052a0904223874900ad0906307829d1871005e63883f702ba46040f0824901ae2fca009c3510baa16348a48c390a3209e47238a6f24a231c41fb8bf90b2215641ed86ed0756004c0f08a9705160a5400b824112ed005e1a885d524a216348a48bf907b61bb41fb83ab0b221464723801303c22a5c1458295187209e45378c710ab23cac615847509ca0de400b429d84f229bc63884b100ad0a562b38562851730e413c8a6f18e2156434f8695198a0a2c6638c2b00920de40aa87410e7603543a681ff1e490a2e2f38a6f187231c425884db0d0e120c06987cf0f4642942fd861a8027452461c851904f229bc63883510ab24234009897702f209060ff847509ca34ea006c351000a17542c69149001a09042048c52848317542c885931ee208761fe92ff109d085e024874d0ea21cec652871281930924631400d86a200142ea858d229200346298ac7264a10141fa80fb0c5a07b40f7815d230247c498a82cf096203240bc81ff0ea61f349808e4d03763b2a064c4b1264a18b413c8ac701f6087402bce131e5605d4026847509ca4ca2006c351000a17542c691490ab2015c00683eb07f6078c0f2936f152e2974089821703fe1d3439d926b00ef4b4c748400f9b563bc47348f09001e3bfa006c05706a200142ea85930b2210546698077001a03f4549828701924c2210bcf1318522a7203bc9f700ed015e1a880050baa164c2c8858d229210141fa805726de150c1ed800d02ba0aac16282cf01fa4c5410b8a92843b00dc01c8dfe842f09a42ea859115ce0b8c682846b152e085c29a8cc903fe08843a98f890b163e1210bce691aa23c2470989371e39015e1a8919525fe02640ca85d50b1a45240d1889107aa0eb48f892e902ae33bc8468cb1010215946558695110a09042f38a5d1a0e3334009825703fe1d4402b821d042e14d4132871305c6239412484531f69015e3a88ccd1a0e48742f785a711262394389803b00ad004e6668013185231d46d58f091c263cbc77f921d11a217ac0ba80b484830d442ea858d0d2a179c120425fa2ae33344fa825703fe1d3c3a887590e26347c48482291e95095e0bc817326d1092627284e91bb509062fd83510baa42342c691490c1229dc10bca5d00262b842588ccd0a6a085c7cd8f891f6a11e43ae42178906085c27f91550c35085e2418b3f0d0e01b43dd83ee80b7339c5e44013985231d46a88aa8800b171c002400d83e207bc0ae936e800b172c1a885c3000a0fac97f8013040605740ad800d0812041c48783b702ae0264896884f0066118c806400d8b86080c006805a84070fac97f81f10dca47c41ea912d121e1abc42a400d87d615640ad9233001a0f5489682d3082a1a9c90b924c801b48748f88a5d03de055c974808122de12c42698249040a179c06d800d006e00ec725907f1c15)) (q (ReplayFast.packedGroup 6 0x224c0078077042e07fa01ec5d50aea4dcc2b94003800a1bac1a892e7040e07cc0008fc10c7219043228819202a49dc00881a50a4a01440ad81e103c6149c10580030b2217348c0935f0b0a213c01e8be702221ffa01ec3511f82190437592e7040e07cc31c86451032405493b8011055606940ca84a7146e45bc167803d0bce1a543c68b530c0a48e402085e722ae297402d81ff0ea606843bc8aad0c2e0c7202dca5d1e3e22d411882bc807b0aac1a8901524ee065401e804184ae019c66780411c1a35fc06b8e08808305d4784403d86a2405493b915714ba06542cd855904be297478f899716d2418c3f5805b0b7900461ed92f917f1000e002835100020144293901503c6078440c92771f821914320864d03e6081c97386eb0baa26b415b8bf90446391c5cd840507b630e4074830b0a3208141558be70f5609e410a823505821a5411892251ff5000600283511032147c2e180010aea15cc36f800324ee052c043881080070d442ac800510324b9c10385c30b8e000428f85750d561b7c2b9931d0022000c020803d07fa2e5201ec2070b86171c001800106a2001497388190ae64c742ac851f0aea1aac36f801100820e6c2cf81f30dd60b5c19c803d1fc201ac0f288a111ea0f7a035d3d907821a42020cb9b06a200140f985590cc205dc522853308fa00f420783fd0a2607c4450826104fa01ac72f8e8d01f207ea01ecc3714de2914299847d02ee09ec01e81ff042e286a01ec27b02ee2e6c9d283e71e1e1f2c06940118dd64c540f581f10b3e49dc8bd92e907da0ff41fd808101ce0aac1328bad00221a141be401195d2036c102915703f6110494883a28003000c00283510b86171c10392e710321bac028815d246633cc0088fc307f20e6c31c864d0c8212ac2568627094e4be487580330106039c195916f046a084410a8213040a1a544f3842701b648940ff8bb90e9a1d443a987230e26035401b80011b164b2c7244011800a0d440288cf32466056c00185c30b8e07cc10392e710321bac2cf81e103c628dc45080eb0022157c44b840f109e08142388041263a47ec36f86f90d0a2ee445182bf17321c4c3778751007901061039233040a01441a8815b03c64b9c51b8897109e07840758b9b092601441a8815b040e078c9738a37112e213c23881e10abe0aac91988a119e607cc375846508c61be4342887d057e082c45186ef034200f60ff84008023078410385c706a2001497385c30006078c51b80eb24662284028815b03e619840bb8011081e144c6818a4502ee15641ef885108e209f49ce907f008e367a008d2331a0603ac4508415186e46dc1ca8287060a290413488ad106a20fc241868709d24242001c00506a2170c2e381f3040e4b9c40c851f081210141fa83db055600440f681f1027215d42b99277262a1b7c98e820714de08141a88559007a0b8c0018fe101b62d4c02082a903fe088410b8ac880832e6c10283e70eee0c5c03c8e5b00fa380c49b8ef280070b8c5cd8a6f040a279c06d800317561c14925873b03ad00f65cd820714de08142ac8325175a036c0018bab0e0a1cec0eb80f524950046919835102ba00140f983db07ea101420485c30b8e081c97388190ab2004414c803d1f8607bc32082f70c4e0c1c12e869a807b0a6417182050556078452e923f060a194c89484a900ae45ec0418081204600c4223846b22ae036c9c3804119c6492c38992230881004610384050b8648cc102835102ba00140f983db05560fd497f84090b8e4b9c40c8011052e3f0c0f786390c9a12ac256862701c20b6c0198a6f09d601ec50b8083046a0dcc22382c8802348cc0028351040e0fd497f8cf303e60f6c15584050812170c2e392e710321bac2cd85590b3e07841018685180a08b40088b99093200f40c881591e2e22cc555419194ba081415581ff0e9a1d443b18191011209a4223844f006219a43fb8bb905821c4c39b85bd038e29ca0c8c2650391056652e820505562da44cb900b0e221e2c0ac8089088e113c01886690fee08c403e82491de505661328158807b48cc5cc81e114ba00140d4820506a2057497f8cf30556147c37585590fd217e414d8ce30c9e036c02086510e261d440ff8441007a3f4a008c1e102222974919820506a2056c97f931d0716455c0088c6d00f208ec13482c105a236840c88ee6847701e40458471175a0b0434389fb0ee100460f08a5d246608141a8815b047609a412a82c103fe090417d874d00221c8c97992c51ea109568ab8a5d040a0b444fd82310e2201f4779878b049322641c4423ba2ae044452e820525fe1564045847108c62eb40ac887d04160902116c2c505aa193a101c409040e171c0f08a5d000a167c0d484050b8648cc102835102b605741fa92ff19e607cc1ed82ab25ce206428f86eb0bf61b7c9e8857110fa4c74232820b0536080c0888b9b011609a412c822d04820b444fd823b0e1e382476c8f030eb2476a120cb9b058207fc0d08f7f1efa11f47c3423b94ba0814168823100fa3b84769889904d508c64fd8c208407297410282ab0ab20b3c16a91570c020ae43538b5301b606840ff89fb088205645c5877083431d3c3a887590e26012c023881b1b5a476c6c0415993f6308422041398d3e1a942ba41299ad61e4c7624005840e001205bcfb71c9e14b47d940a78ae6) (ReplayFast.packedGroup 6 0xec32386350bc217942f18c1d251a3ffc12f82bf0e261d44237878915b208049ce81ca8043002c002821524b1003650680090852177c2f0919b05822cc4596400b800a002c920800d2546008491985b1012e011420786cc808b008404b92330d72177c2f2812d06d6011412180810195011692c92330d720dac11c817f023a02f41558295008a008404692a30a524ce400484290bc217942f181bf092609ec237855904c64a2c14e8265032104b608e86ab0d6e191c31a85e10bc64a3416c80cb010611ac2b88182801b002c92080052672002401d86ab0d6e191c35c86b10bbe18d42f085e50d46006c1308575025a04f48a6840f06d63ffc12f82bf0e0a003439d85b1029605240438113084a1e2456c926b273a308a09ec0050016490409692590c8e18d416c815304721adc35585750036490400484290bc2178c0df827b001a02fc0608845027a115498241538bbe179412282110b624a82096c6b70d5615d435c86a313c2191c1dc85e10bc647c40f5846f0f12266c48989e5137e09040cd8c348017001400583f303864962005c0050d72177c2f2800b229a0dc4207812c80171adc35580050aea006c1588d532672002401d84290d721ac42ef85e10bca1a8c005836d16a6054c12283730112097c212871324462cea0a9c6b906da04b66018ab88017006c1589339001200ec2f085e52442097c27d87130ea207fc1ae4005800a054c096889b0812002a02cc009007610a438a804b21660162005c64724660d9c1a38295254614a499c8009007610a42ef8635008a0b6c1458a4703fe1d3c3a887590e2610c400591af0bd208a2096c1532672002401d86ab0c7a1adc32385e10bca178c00d82610aea10141fa8409025a0bac185846f175a099c3c481fb15b1054e0028a0d0d56191435b85e10bc61a8c6a985b31a5e16a40a9816723f611ac0438fd682a7102420283f502a6027c31e86470bc2179485790bd0102101a0a9c6b70d5615d400d82b11aa64ce4004803b085218f432385e10bca178c185846f175a099c59d878903f5001600292410d561adc2f085e302a64a8c01092330b62025c1fa83d903de032c0b0808308d615c20a9c3f5025b07b42ef85e103ad003635b86ab0aea098435c86a313c24ce4004803b0bc2178c98a85b303d614a423792690f121c544eb80a917d900162048d530d561adc35c86a3080a00341f989e10b6612c409693c906de45ac0029258825b0fd41f985df0bca07bc09682bd12ce02148c7412d808a191c35c836f05160044155812d008e002c14b8be117a62f6c0cf8bd6825b0ac499c8009007601b438987bb0ea204b410082a8825b302414b84e902a50036202812d058612c42d685df0bca02644b3828b0d720dbc02283f5204a09748f883d5036a003492c425d8d6e1aac2ba82b11aa64ce42f085e303e211bc135825c858704b435b86ab0aea354c2f085e30b662164237878913d104b62ef85e1025a0fd437281d6858300242f48c6a857f09f41388c7a817b306411c928f011602f442242bd801210a435586b70d62177c2f286a320d62d8215cc11302c50aa635c836f1aa60aa44984045808a316c07d8c4885170a2c632827318cd098648e8260852b0a543aa8c5c85634acc95f42a9801210a490841bf991e30b40df8c48854f0f2436090ed1605072e0e58c5c853b002401d924b16f609e4954429b94ce0cbc535429797ae2f640dd8bd2852b05f40bd8c4c85173194645426b8d6e1aac2ba800900922fc4611852d0939099694580090076011426287150e4e33649628bec84c331740b88c1284bf012c0248c1684bb002401d825d14f2336212ec009007601b43e890390a5a419c60341cb979a072c65e41c39a664a5c61381c317ed096e9578a33176e0714613425986c2105212bc02500e2051212ac00f1142235c1778d87038e33aa124c1b522f24042120c3c507a2271211dc1bd1a9d08d62fe8fee846314742a8422d879626ca110c6af17b9086e10d837906ee343c72981bd1cb1086e10d837b1a963b9c0de8eb2843b1454995421b9cc234540de8e54842f26f436b8a02842b4a1c5db8c51039a2fda109c3cf07a2265203cc68700f1039604380890729038e07293f301c502de34380b68423020404292668417245c4e842059ff211aa101c8f52439075e09882a0839324940d3803280fb0bb4173807c835348cc93b91490296021c02040f581ea2fa4744837b1eb5069671f8d67038e3c3a0d0c517027244242b94057a47e015a0c8cc551891056662381b881eb2fa41bc83771cdd03a67de8f9e81c32e146518e8681af10142088bf881a7145c2b981390aea4f742a6407d85d2366203bcf911d7e07146b0406b87ea2e5a02dc0f7044100b636b802c8083147c2b985750dbe204201ec4e911b900461fa8d54801f352471081c71dc9000e2b9834b0ae900061a8800525ce206428f86eb040e07cc0008fc1202a149431c86410c8a069493b80110556000c01e85910b2617349af821d001e2fe46388b9b17ce30e4537840507ea146454b92ff04f24c0c293823504221a5414a848315de4a42007c20706a2001437592e703e600047e086390c82191440c901524ee004428f8003007a164c2c8821d0a4a4d7c2e681a50c9a156498a928f03e2297429383f507f60b6455d821b152e084434a829516a6)))) (q (q (q (ReplayFast.packedGroup 6 0xfac8898d5721c60654146880d03621a3c28741b189361954371902d0cee1a5c41641af93e228140d4c5b913b5067e020819f0b5627ba0cfca0301b716e44ec40cd86260872058c5b713d101764e787c3135d015e4f885b713d5010615080411322010402b92a30b6601740f980cd0a3e15d44c786d1016103360f98aa3131e02c60c188251f7e410c042c95707c2252202ec91500830a8402b92a3025e036c2d98085019a017c00081970ab2147c2ba8573110e2e9c59c86d108a20274020882d105e06548bf87f90e9605a402e8ba1161e19bc2ff83c9049609c40e981cf016207ea066ca03010b015c95185b3033e017c0008351110e147c2ba85730da2021402081950ce22bac586880f05222f1487a8a4e80833f0c02084ad01061f02042d2a3013a20b441287c51f7e410c1ee81ed03e245fc9a580cd010e02141ee84510ce211ac018826303520f840da8b8683532b3c56984f52709067e02b85b3048e06a450089e3137a0664236911302cd06664f189bd11fe11b2053c0a7013b4794102902c80af0a8402b899100ae02744c78183104a3efc122813d9206255a04ec2a100ae26442d98057013903162dd896e813b263c315894919220f844ab805f1229015e15085b30b36015c062805f0002065c2ac8ba71672027409e85bf0ec61d340cc83c9161d06660d293a502ee13dc0ff413d877a0f648f2882d209206fa04ec655167202ac9f5911716b6125c27a84b9209220b404e413187f60fd41b28874818b015c5014079842a069202bc5b30492015c02f8001110e03141f6802127d601e40658aeb07c22c32065c0cb07c20664816882d14562bd445d8af08197032c1e482108197479441690490ce228940cf897080430c841ec836914aa0082062c5b3110e03149f5807b073a01e2062d117073a2f140e188370e0e027615391e480f70ff41fa8c370d0e1e440d24057849216cc10b813d035e280402b807b0b3e02744ce83d12296029e4128fbf02ce410a04ed11707b20da419080cb07ba157c010809f067e295203dc0930a3e169403d809d0b520904363931506d20a64190864107f6086418440579402085c2d9851f040220944178fbf0e96410c1ee8241032a015c1df820a80af07f414c8321018a015c04f81b1024a04e405392350261031698a917b060a0204062424180f602742d493150642190489441af827a09242d981d7140202b40d681af05460fa4889824104b6437c353900d02624bf42fb8633243a4bd212dd113040220bc3a580ad032a0ef410542418dbe4e5442f91ee841726c44f1820b226504f609e82451402085c10088251f7e0902124c351048d032e82180cb106e1c1c1539136848f27a42dd89d882c316cc88981d7015a28040b08200815b0fa488983d5146e02b2122c3d30676010c1b6828707f6113487192190c7643ba120c8ff20850806315902c813b027403dc39b17fe102403d4161905a41240b0820113b101e64508c6d081201e210ac687186d072e33892090396410203dc68700f508461e88a1c840b0f240cc42018b76411c4e541d78be20fd444641cb8daa26da0e1c70d24122b920dfcb390e362d6a0dacaf509ea2bc20cfd04715a506464e884f513b1060e81686c312e9059e4e183e1137905864cd85bb1331054e4ea84f513b904f64e18a0113c61bec4d5412da41630c2075d0410e1a1b5c4a340cb9392273c4e9846d136902f60b68938815b0f5469f400d8a3e0032054c2e30159016666881ee808b05c43ea403f88ee1efa010cc950f8d0036211888e8013198c01f4005800a191431a85e10bc601640048205008900260048021000a00345e780bd0152001435888a5004246fc61f927b001210a42ef8961038a33041b38ba5165d02f60028cdd0d6222940108009181a14b458d80a9896a174c66d400d8d620014452802117be003202cc5d1004300842e680210bc2178c61d80050c8a1adc2d08cd7000a336c2728009085213642ef85e105422cc402c8b65085e2d4202cc58d1935008600686b1000a229435586b7004201149e982e4808b001466e86ab0d6e15c466b855b16ed008600285d4801b1ac400288a500123374606852d0019001600280550d6e1aac54580510b861e24473401b821e12440db40058b8e170c002400d8bbe17845b28b668017076c88c40058b964ce4002800b001a008495185ab015202f434980eb0036496434992a30a5248cc0e58045081e0162022c3470089016695185292466047400484290bbe4a3426f926d04920d442ac8a4718f205ec02c40a9a4660d1c95185292672307494680bd0d2603ac00d9259008b0a54004803b0852072c65092ab17b2011c308401b801210a465c8bc323363dbc5f2400d80162834002800908521aac35b85df0bc2178c1308575004202f4175846f0f1200344ae896512f2415c054842b085e2fb488f8bea801b178c2f086b70d5615d401080050016011405e846f0f12098400d93390d72072c00691f3081e32841b5937704fa49dc2948058801b178c2f086b70d5615d423780090852124c0e5878924d21794130801b0076177c0658ca1001a091c1a38a26801b1ae4006836b0a21032e17581110bca178c08f8033011a4ce400484290bbe4a340c4934b2006291c421852904d2099205ec25b24b1011635b86ab0aea098400d93390012) (ReplayFast.packedGroup 6 0x8e045801d803a2184038806f00e601d41a88024803b01540288573003a21bc0118055009e170c064401d840e013c02881eb25fe21840d2825700aa0004038806f00e601d41f5801d0a3e15ec35783fb07ea0db2011c06f00ea008c0a380528047008c038807300de01d4163888280a701c4039806f00ea008c012c2cd1105008e01185d325fd008e029886100de00940118075019a0fac0dc8197028f4b9c28240cd80e201cc037807500a6220c4358879213a0f74440846d10e216bc282405387fe01c401280530286084a029c04f00a207ac066886d10c2051c1ec888107920fec1fe85c700a5051e10983f5004a218403780231fca03340278051172e45b40f5886110da218c1e2805500a215cc0a38872819b2184038806f004a008c027805100e607ac43c83e910ca084c0a1920b07a63f94431832d0199084e1fa88610736314c266928e80a7014c02780510cf508466b98000841f184c15041a58b1a0692105c8c503d9069e0d38b06840b35bc6ad82e71a9d0806347845683fb24f400089b083f712d428340b1823a02c40b141d78d3e2b120aac82902a9075624091b283a70d8490e41cfa3b2456a053c359014d072e1bd816d22bd06fe0008926836b0b5c19c8c0b11e902c62b58565016106ce09281d521ed06c60be88ec835f0a3c1898cd4835b1a0c80e41a9917a2d8a0ccc2810331069e3068b04834b014485141a38b1a2db20d0c00f0ba9017602e81fa83331eac43d41938ce620120c1ca85272e2a1a0bbc29f19c905862e1800e82a7054c49488cf12b1054e461894107c6248a02fc05f0619051e3468334828303144be400f8b8e003a002c00506b5019600280648263001434040c3800a030a096c00510d1032e0028fda8167001436740b1800a051a056c005244902a60029134814f001435e409d82b605041c98192808310a43d0400f801e010404e85ad130502760d88041801e16b404e8b8f013a43cc020409d8082003c2d685b1013a02a405389ee813b003c2d885ad008202b404e82a10b72073c4098ad2815b036c053c00107d6355c1e990e903461f940d384ba813b20dc383809d054101065d3800f0b5a2e4400785b10b5a010403dc00114050106020807b104a1f840538b6d16b64d7458740a786760f4c501890f1aae0fac0d181a7225a12ea03dc67d205a40ac8888a4d0cb608fc55f405f816227ba020c6c316d9003e00780410852017c4c782a1030620b482489610ed225ba03cd02b0306443a02fc00f132216ac02bc19f1305010e36b8948804301fc06f400f8082003c2d9802100860d44000931d0ae6057402b8b37174e10a41508b0d15d62d6440990290ed1015e0d586f70842080431c89de80872804010c00f0b66010402f805706a2010c98e8573254647ec36880010262221c150809d104a3efc821839d0042032a021c42916720a84021809c80af017c020800f263a16cc02b91fb0da2280c05382a080bf003c2d9805f015a0104007931d0b6615cc35d807903ae06540d68fd7219201fc0fe917b0c560a84816807b105e44b43a580b3041502b60078a03054205840cc4079a63a4a8c2b98057848e280a007c0410b56003c0da842900ae01e4054c2a115ba2c046b2881280f30a842dc81cf07924794412839f15a501761e483d11455015e1508b0f167219541e486f5008720b4824876916b5003e02085450a8e16ac007804300020d4419d920b21d20f5c1b881a3034e078c11981a10065010e03c8043035e0f3c4d84043835e085c03c842900ba20b441290491f7e010c02b82a101520f5457c904307ba06fc2dc912d1fa228dc311900d219a07644d18669113a095202bc9d513e6054c3d040438152085c5018057008502a61ea80ad20bd015e1ee8fd1015a015c054405da3ca017203cc33b21d20f5c1fd836c801f01042d58429001e000403c80b3045a267a059c001042501e600080b300f206a44f84079800228c44f78509105a412400085b9133224444e34057808616dc0df404383964ecc4d4400f8082151c2d5800f025a0f4c0fe83eb0346243c0218391039210f4121400f867614a4007867f00ae0ef40e993f50dd2444c1fd88ff1141015e096855903664ba419d83d32226207c0bb8d03119201e45378c3710ee0692007c33b001e0ef49fa86e922260fec45081d300ae06fc1e885b71335074e0e98a04801f10a409683d3222607f405992e900861eac20783fb001e30dc450862905ce268a059c9ff13aa28144d089f3146a4794059904b2271054e0a989fe834b0694522800f04da212a100c02b006212ac40e412d87a604b41cd41fd87a61ba20e4d219039107ee58683c5149d074e1e889a0837f26e41f289a6815326dc1f289a480830a840548041036b16ac5c790f3174d02a605480410b56260c05481b19322067e2dc896e815302a4020819f0b560d440008655164e2e4456e8b4b092e06c458081b5079235b20d8c3eb2226438c33f8a7d051a2e241f28806815301040cf8351015214320acc3eb1aae0f4c0d381588153000404990a1025e19540d881b5105a209441790490f8a1fb43f08fd50e96073c1e4819b268218bc0e9868f07ba0f7c05580a90b72083c56940a9837e2d6c1ec88f706420b5c0548fe11929073e58781c38b722bd20dad1e521da0f441e48b0521ea28aa0d8c49b0caa)) (q (ReplayFast.packedGroup 6 0x3cc6599181197611f491580d11802047407680b081e702c40688c01243e156408e8007195e17642eb84190f661e6438180ed8a52470a068c0b1036630cc0038caf007617742ed811701a2076c5f18047012a1bf43d281411976171465f40d18162001c65780610bb2451c2ac80ed0f661f5c20c8cb30ad232ec23e80d081db02c40d98c33022e001c657803b0bba176c2eb8799028232ec2b48cb3009a11cc37f8433012a02442588be30e6a2f02058c161197d014e2e18cbe800f001c017c5cb197d001e0768c33000e44646008053191a018462781bb005e1d4c0fb402f800e00bc65b85db0f6e02c455e85590ad204dc65940ed800e06cc8cf80b0800f00bc65b8007197612040298c8d01f603b40ee81db195a2f8c17684e9214e1cb43dd868709f903b601780070341019e2ac90d6800f03b4619800700cd03b60178cb700a632342ed81250f1e2f540f09181195a15645f18cb305da04dc8eb8352800f00dc0768c4f091e06140298c8d005e32dc07d8061037603cc003809501222f8c5e08a9304d2419423a872f196503ce08b80ed189e06ec01b802f196e01842ee85db11c21d3437e804d070e32ca076c02f196e014c64685dd0bb617640d981dd03b630cc6568be305c20bb402380951966429c8c087250226047437f8037180100be0768cbb005e173c627402f805e4464600817b122900be0768cbb005e019e5038c00805f0434659804d00a6323407b80ed19760614030803702f607e43a687b1024e14a40338163257603cc0178c330fb602445e0412780c207e43a787310e9a1ec40c285db0bb2405c8d681131866058c0f0855917c613b4230410d81da32ec5578cbe81db08a42468053191a01842ee85db03021d140d9810d04d230cc0ba914721ee44640138113024e300401b812d193e210c63e84850096037c5f180ed012a208a096c2691802009c2ac848d1752176c2ec848502d21fec3fe87b10eb211740b98cb3197e31a409684c713f905d60d98c3304d2014c64685dd0bb207740ed8cad17c603b41768cf70e4e1d9c3da825118fa0a0c0b48c9e80a717742ec8053091a043c0ba8c9f036e313c0c0874515be09a41428c7d18d2173c65d81690ff61ff438b875904a605cc1bb8c01141232b20dbc05302ea327c0db921f180205ec0fa8cbb04922f541348285186631a496f917502e506de02981cf049209a414281b718d105d61448174845315f405841f58afa073e0fa80b082f7071c0dd8bc118663d3c65f40b1801e32fa029c05301620682079c5dd0bb6058c08986fd26ad02c60298c4f081e327c65b848f030a03e403085dd0bb609f424180f318d20a1401188c7020e2f8c5e08047006a46cc04780b105721bf2079c27d007202c45ea921f186630040b991750e7d014e2078c9f0bb2175c0bd8cbb091e014c079827d050a31f463481b7157a487c0ee81db180232b45f1834d05de46420dbc0390bb2175c03380b101761ee20bdc10b0302103c64f8cb700c217742ec848102f62b7c0118c7d04d20a140258c6902d200e43fd87df0f4601b438b86bf01de09445e08be305c6025c0ed80dc82f7176c2438cb302d21fec3d8845882eb12340878402828311f40a041738bba175c1a6822882d317642eb827d090a18720a0c5db0bae14b421a40f38502014a058c56919660134030806708f24d8a034c0f901ee32dc64682810439019e2ed85d90ab215a4659847908b901860308c4f02da306c0b98c01023a05e464f817b197601a40b48ba90bb617642eb921f016246042ac85290a8232cc9138cae80c301a403385db0bae01840d98c1b02d605bc6008c9f237e03cc29487610f5e0502030c06100d2176c6198411193e05f40ba816f1976300460d9119243e076c2ac856917c632cc27681ce828305c421a8cbb0a8232ba079c5dd0bae4fdc3f88347045231a2057c0ab138100564b780150496264200ac98f04662644371896f092e19cc0db865712ea050486887e3105a20944c390490f8a1fb47df862109721a24214842d01e609ec09e8015123e233405782af124e19e44c4861d23de1fec2289272802b19cc15592350932114427780150086410a119c99104ca247c2588141280a4e342d58915103218e432684ad032a06ac10a8949010a255c119853d077a43aa132c99112de19cc2d58141202a24540d5894911e2255a131d11724ad09862dd897c84bf033c80a41b789ea25ba0aac4810aba0552065c0cb036d07261da81c884bb172400741938dce12840c9425b8fc23f549b8850b2731093e127876b0d7d095e919856b234509561f5800121d21e9c6ab4073817e01ca09ec991027a245402bc1f300ad04f64c8813d12c225bc973824b8b72260a09ec98f1322092c86888251f7e04f4150424b8b1a25d2124c1850439033e2e385cb0b86068200ec01d019d068600e81a082ef00740bb400f803a003a0b0c01d02c1072600e81c88037007400d4159803a0562118c01d0461091600e8848848700746a04241803a0c7a11fc01d0f9108b600e859c843b00744194217803a229a10ac01d0a4d084e00e86ca836f00741d741a5803a222a0a3c01d0d31033600e84d48117007442d4075803a06da039c01d10ad01c600e885280df00744284055803a213a029c01d1099014600e8820809f00744234033803a1472012c01d0065) (ReplayFast.packedGroup 6 0x4d1400f804b0016102c0178067002e102468c865d0442062c08d9345079a22543a183470ef600040a1805305c60bf418b82ab0021014e013861f23fd011600584090096002c205802f00ce01249a2816f0236005c1e687410e7a1c7400f8091037a1cec0ea8bcb00a601a401a83790cba346496e804509620894795405382060d9c3b2921d1a320aac96680b91e4a12c4224401f84ea09e403487650cb9002e0178b9701fe061c0308077011a002c029807502de000493d8143007614a401385d30ba2104c06e8063003e06d436e8f9f1f4a0de40aa408d97a207146614075868e0184025801f05f20662030c411172d012e0308411005e012c030800b00ea0d1c209801f80ee014c00f81c518b23e7a036c06d1ec901d6205806080db038474a837b1f290186025802f172e01d41af934500c20ddc00b406180c201d4017804b172e0d9c034835f268a09d41ac833d068e01b403392a3011a006c009817d07121e0c3c287170eb20a948a784090cba0acc102408da43e00ba036c14d03d90186017804b172e0d7c9a2836700d209d41a3911900ce086c030808c809700bc919808f00ce046c025818b0312004c9a2821b104e1d0c3c591212689012e0179233011e019c08d807500962e5c000814b02860254073810302022f2c32e826d080a4d140b7821b029e219c3a0873b01aa4624009854100d90256013800101bd023e0179233000203fc0c3927b0076050c29485d30ba2102c2098411004e018c02980dd02e2325489586611f4a03d40aa408d805e35bc0de8f1d00163a540e28f9f06be3e540b783671e9209d41a3811b071246d43c1407584763bc2036cf25037a35c2034cedf037a3512033cd17037a39a2031cd7d038a3e9a029c0531a2d018608d837902de24ac1e64053838a3a4201ec0ff0cbe14dc0b2403b81fe061c47e8143004e0d0c89d80dc805f0fdc017840b025230940e28d0c805f37f4694812f01560734094840b07ed007e68b8d5b1a5235bc44a8d60803715ac0544019a54648cc2a58359015a487a003c053003600646578ba90bb200f465d848f000e00dc47c8c010316150406186df0b31001e65b802f189e03e400c8caf000e306c03085db003e2f040318c01022a071c0fc874d0f621cec475803b24d5018e0348066803f019c00f8019195e03f446f8cbe803f019c65b800718362f8c0348c01022a007c0478bc1197e00f465d8cb7003232bc0038c1b0a76134c98e8cb30ac2018a034c03d018e32ea033ccb7000e306c619811b00ce2f8c04a801e80cf30cc033808d01222f0407e801900d232ba033c02f189e001c60d811b003232bc02480610bba176c37f874f00ce2f0407e809700d34cdc65f4067837a404a031c5db0bb2063201ec1f5005e313a00fc0ef003232bc0038c1b009201842ee85db0dfe007c39e84e702a200ee0338cb2803f17742ed8a748033176c2eb801900a632ec23e8141086610d460084b10a5232fc00f8cb7096a2f045ef800e803f014c00dc25d197d006600c847b196e11f465d85c1197d006600c8c4f0f4a1cec3d6875f000e306c00f8cbb00c630040c5803b01ce03dc07c80690162323465b8c7d1866006c0e58c9e807700ec3d7800718360124030806d007a09ec646403d800e306c02480610f5e00ec0368269003e32ec0318c0103161e6410e8cb7007a2f8c39580ba807b007c65d80631802062c00c8c4f0f521c7c3d287b1007601d4659803d020e2f0430c8c33018f4c1c65f40758bb61764076406380761ebc00c8c4f003e32ec3cc874f0f4a1cec3d880071836012403085dd0bb6176408a86fd00c601b4068827b17c632340478bc1020e031c64f801b00ea32dc2458cb301db139c22d40c7800e306c13a826f063231a463e897b1959018e00c8c4f0f5e1ce43d6875f000e306c03180f701e203e46468bc1196e05ec00d8135193e0d1c65f8173099a031c63440d1800e306c024806100da09ec64680d1195a117c61981bb027503460038c1b257a0dfc05dcc7d05f21eac13b8c68816317742eb806301ee03c46468bc102ae1d5c155822718d1007e1148019807611fc00c8529003e32ec2968c01030e45fc93d80ed1865007e23f87a90e3e1ebc3d2803b000e306c02480610bba176c2e78cb7003e039c08580ff020a01b46468be3178209c413c8273253e023c63e8c9f18d20aac37e81d3022a300200fc5cf196e063c23f87a50f6200ec0038c1b007a007c659403d8f5e1eb40038c1b009201842ec85d706ea09a405d806c80331ebc39c87a50076001c60d80490bba176c0688c01022a006463f86fd068e00040798c33007a2f04047852f17c500f606887af0e72001c60d8c010032176c01d87a50092177408a86fd18fe0d1c00087990fae03cc61984a309624c9c5f185db0bae02c465d85cf196e03bc01e40f39802070404a8bc122d62f8a068c7a50e7600ec0038c1b009201842ee85db030e0344089811f0dfa30cc04a809117c62f0407f916b03be05440a78cad0ac20de41bf855d1966327c63e8cbb05060dd2068c0d11976474465f40ed868e1e9439d87ad0ebe001c60d804900c217742ed85d702361bf404a809117c62f048f8916b0556077c115814f195a31a41bc8361193d03463cc87d70163001c60d80610aba160a003c0610bb6175c0038caf01a2300408e921f0ab2))) (q (q (ReplayFast.packedGroup 6 0xaec515406d80fa29440438a3b123e282c006800106a201d41f583d3042601b452488c9093d021e03e8a0b149e19548ee88251f7e294482e806c80fb021c033807d077a019c32c83d31322249c4a4898f008607f433884b6810f0034033808707d607cc493898f1306023c41d88370ee61c1c7e581fd132225241f287f31312084c64e408f855a2642043c06700fb26444a4898f11e6255a033c00d00ce0c4c5478a8d14ca19c47e288f1104a29a47df81f300fa29c2033c08f010e2a3c067806714fa16e4538408f80020f4c1ef83f5019e1b62043c2ab010e033c04783fd1eed023e04783df1f3d023e03380010676243c3fa8f77120e22f446a805b118d02367b680af1ee2358a043c00105560f4402e8aeb174e0fac0f983e520ba438c5c7883b0c861dcc04387f3173e1b7c64e40878ee606bc3f98b9e80fb41742dc8a7c801b0034150407787ca29a203ac5ab0b620d44103806f8b66163400740498092320202ac5970b2a0152020c58d0342003c278804121a901b6514806f1442009c0368a2280df28a42dd8a1e80db16e450f406b92b600544b6406997f20fd47234067804e09140cb400d9406003406d89ee801b280c0068246806f132c2614027854200360068639019e3f02006c25f25ce003425180270a3e033c2e885d30eea04e42b980d3263a4bf48df8b310826210405b8b64801b097c01392e70ab2033c292801300ce310c2e6800d019e166c01b8b3909ea2d6a01bce9d1e5e393c3cf88da801b01a406780270a4a019c09e85cd04be004c62185930b223f04320819525ce003401b81ab13c606ac0c88c711c9e4ba409980cb03f9003656a8ad309ea393c6388133262a07f400680c8806f00dc57d802f07922daa01bc6d7019e01ac821846d10762d644828b0d20921fb427a90470ed241840908e9d1e5e393c216827b01ee00da035c3dd07be059c0f88001042a0364117802280d3033c013825f00264b9c58d8acf00d22bc41f0846d166d01a60d589d080cf147c3ba85730b0e0682013c027019e019a013d2e7002e033c80a81e31f8219040f081b30c720854292815d25ce147c00082170dbe16142b781a1056e01a49518bf31ab213b4723822f004e035c10c90c5187201f453840698126436492e82372805019e97390150366467c1cc8fd6806f00dc0b5924a80cb024c053406392be00544c0406186f205bc11a405f87260e44011405b85121ef2029c58d1885005e00b82a0809b022c4c6801512c5012e000803a80932d5c79f834f1f2101160378414807f248401e85b9123100f62d789828067024c6ba866b01264394019829f02ee04fc11840338cd6439416c82dd047202fc0608033034900ee01d8935125e16e449f403b927e24bc49d8015125a4b9c2dd893280730a6c54840358336096a017c3e10a7900a62c7809c804f174c111402180420f2420d4021943a0f44565401f81c201b200dcd25131d005e00a8960802319d43378a888017002c8b5800b23e200441ec80008023005c0058011000214c48f893150cd64bbc6299197064209649ef4017a2d6002a008c00b22d6077c0f393d48017002c00b8ead005e00440008b9706be3afc0bc83671d5e09d469480f1068e006c1c487872445006e00b8b97002200040058ead005e0d7c75f83671d5e09d41ac8d2901e2024c01a801b07ea3b1a00dc17918820de472b92a3243e02b400d85290ab23b2c767804d02bd005e103801080271634069401180220ffc005802f0022004c00b803d22323b1c01d801f005602848a291d3056a320c76685cf0b0e15cc02f401fa65e004200bc4130021004e07f80171a520c3c01a91191cae174c02481711d9a3aec05a82e322890046005802f2232395c6948ead172e00441a3836706be3abc75f8013003e197415980bd1d8e0bfc454401f85f23a7a00bc2f901ba00a44b54013801600bc5cb801106be3afc1b38eaf068e34a462091191d6a005c7678065041a395c1bd82751d5a03c40b680490b9a3b34009847508f63b2c764856721ad005e72b8eb506f609d46948ead01e205b402480171d9a406417193ef0549005e10682750902004e127879d05c63a7c75d4011801634a475680f1172e00bc01a80110056009c860814302923afc043818b0a523b3c00980172232395c0b6804901c6007c766884b007e15642348eca803f00fc7659349238a11aa00bc02f00162e5c008802721823afc00980a3005234a47568c412232395c0b6896b0cba038c17182ff0602080c75782b300b5004e137827504f23ad475787651d75004601780110042050a008c02f0246044c0058d291d5a03c488c85a30022002c01791490a82446472b8ead02da01240098ec91a5200d42c685cd1d9a138c23d84b503f627342da89ca802700bc00591490a823b240c58d2904d2155c76684e3096a2742008ce571d5a05b4767855d268612ca005c00b00d60ffc005c00b081600bc005801124660d7c1ac836701264a8c294804b067a007c03493450072006c009801702fa487c2ac80ad1e56102402684771a321c5200dd2332546006c90f4017802200bc005923306be4d149518529002610240bc8d1903fe1d443ec8fe28023002c20580670236005c008801302e210149a28045079a34e439d874d03fe102468c401f803e10149a240118096002c205802f080a) (ReplayFast.packedGroup 6 0x140c28b81a50c7e15bc00c81ad000a466490a831100420f7c0464003801a00cc0038053034215cc2448027023e033c00080170026051400d91e9003e000a00dc3eb0a86006a00bc033034215cc11281f107da01b2003c033001a033c0038c53002e0fda003c007019e0d4400e81e103ca15640008347005a00942a1802318562fe472380d7081214640308c388047027c8f88023047e021c02f8591034100760168001004a00ac00380390132055c2a182f300b2008c00e40398056033c00b8c528057033c5fc8015005a033c1fb82f30a862fe41a88001081201a41fa840500b202941ef83050aaa194c044827f08d631bc1b785cd20190096067808301ce00942e985cd0a06040c08483f717f21c040168bf3008e003400083510126156487f802b0a86111c5cd840503621462015c0cf004a174c084800d002a2fe2012c209004a033c1fb8bf9001a00040168351068e15642048069080a30e40888519008201846154025819e04140128c53002e0032012c083010201fc549810501320034000802d000e150c179805907ea00761fd823e800f033c00a83eb000e03a200dc04907fa008c0124017804601243324007801a001c00ac3d30035001e00b8029040e001c01683dd243207241da802b001200041a8809311fa438c874801d0c76003c00a803f0f4d0056000809306a2163403a8aa50ae5003e01580090002232404982070e8e16140ad81a1001e4c845fc8145048600e2003c3dd000e0034004800104260d42003c405000e0f4c00a4007800e00ce103800c800f0a84019804306760034000800680870a841ee83b3279e1b7c0068351000d00ce1ee8017082a48644b4401fa226006e0008008802f444c00ac00900020032004c2a1000f01cc0138991002a001c0cf88c0800f04f40068991000e010c00a808f0ce2033c4c786550012410448f88370046007c3838017006601e200ac991001a001c0138207027a06841e983eb003a006c80881c90d5a10543268d2d00be140c00a80630b72256a00ec3eb0039001e4c8800d00ae001a016c027001a0244039401187be00b45d38b8f173e24045758011151a2c3448286db241209340908293066620ec41c8615041e06743b9878105e20e0c1c0831502de16dc9d6402d805a01b44c8402d800e0f7c03e802d009a0744131891e809b01f45158b070c1a4e22025c0cf0015008e1ec8022808b0fb4022402387aa001e006800100e6001c103804b077a0f6c150804d124e0a6419083ed131e25bc00b8bbd0ce620947df8027027a068428085030006056c0118d0513220214075404d811e0b8c0a988030f2e20c441e82a1177a264c904894a800f01340038001011e012c039801b040e009c150898f177a19544128055082a0394027891f00a225ba027c08f00e6081c013813d131e0a8432a8055177a20ac3be81a10036023c103898f082a0e14193821f05ae133c027405587ba0fb48978926809f01cc103898f0d8a006c0478331082a0e14193821f0006057402781ef05ae4f7c8cb40519faa023c14891eb03262302027c98f011e06549b7809705ae247a001c1ed0416150c0958002809b0004025808f0786263a024c00d07da017201ec10f004500a60df83eb124e43a4049811907a6438c47e9219076a18ec052803d040e00a412a803f819a026c2d992fd17f2310c9de402987d6249c01e83d3243223f487180a503921484049833b00e2190c1da87f50c1600a42c68075234601541168182807b0d44493403b8232056201cc1a90b4d00869f1802114a600e403b401b8092007c01d8017011e00fc148803d00e61114150898f003625bc3bf89868077013401d84130092007c1fe81c9076a013c037851b2432103c09e81a100a2107421e900d0ae215cc71e836b04ad014628d93e900a9013e015921b07fa48642d8804f0872138431d813d00a20eca02ac1d70a9e02cc0a1403b809a22aa00fc04900aa033c190892706560ca400f8073011e054c150898f0a2e1954897803b034a005a00fc04900aa033c190840f07fa48640e4804d225a35cc4b4851b0d4e1abc8229233154a15dc00f404d87fa051c0264049881e0122026c3fd076a104c0264049819e0122026c76d271e06ac17a82a303d223540b1401f803e0132024c04900e501364a189450b6e2532024c3fd0826009c02492a303da07c43729277023e0bd480881b8809304f40138413034223ec024808b009a018c2dc806a80930a145538049007500e601c83c7115901060f08094806b010401a89910542019c5288211140501064c88035222601ea01ac0cf01420a845018991174e2c3c1e48197012200045c8809315da47940cd8333105a209401a90491faa2db404e81a300820e843f7802921aa2ce41ef828d0522132421f84cb01162944120823905b502861038a02813b0d440d185d4812f0f1c6904095813e40f2048c02706a101ce4be80c51321009633590e500e60092047c08f129e00544aa408f92b2254413092e70b72254a043c109056e140402f406d801a0174000806d1ae629945348a8d151e0f7c36b81d080db000402e8d730cea065c1ef802700da021c5878aed17220a4c1e483a70336080437940878cea065c013806d0caa34dc0e18b0080db2e9c5868aeb171e0a4c0cd880e80bb01f448f8a4f0caa282c528806d00ba)) (q (ReplayFast.packedGroup 4 0x140f592a30b1a435401b81a0800b012c001c00306a20032001c005000e014c00181b303424a8c28b80cf2466024c86a911903c607840bf8027001e1bb431b86a90d6a150c2b8801524ba005c0088a57021e004c20a40178c6e024c00383670be5005635a864b0342033c28b8503034a0044204830b00d9004602d9198801f00140038053000606cc0d080cf2466024c95190d52232009c08f800f1aea132401d8130801f001c029800303660684067923301264a8c86a848d0a2e44640f18027023e005c00881d924ba15c40188543002a007c6b9800f005100460038003223248cc95181b303c6014c0d080cf012643542468017000a0784013811f087a00ec0dc8131014a19a400d8019081e004200dc40900230c2c0084019800e014c00181b30342033c919809325464354246911903c605fc20a80450351005e28b86df06ae2d8c0328414800b001c029800303660684067923301264a8c86a848d2232078c0bf80270c66190c00290e30a86497400b85f306ce08f401e8414802f024c009c3610be5001600380032546111402981b30342140c321863f019e48cc04990d5091a44640f1817f032a438c02f8005201a48143428045077a00d40d3802f15c5001600380032232078c919864321c6033c0298093254643540d981a10996) (ReplayFast.packedGroup 1 0x120a8406780030016003400083f50066000c0f740018066033c0018b97000e003400083510126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30115 : (runProg 6 (evenMask 217) (s30115,get4 s30115 0) p30115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h15 h46 h47 h52 h60 h64 h78 h91 h96 h103 h112 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s30115 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z784 u32 32) u48 48),(R (R (R (R Z5054 u15 15) u60 60) u124 124) u126 126),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u96 Z1643 96),Z6129,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2658,Z7069,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4116 u15 15) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1002 68),(R Z5291 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z6418,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2822 53),Z7233,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4721 u60 60) u124 124) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1174,(R (R Z5563 u60 60) u124 124),Z1174,Z1174⟩,⟨(R u112 Z2067 112),Z6737,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3321,Z7434,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4879 u78 78) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1363,(R (R (R Z5815 u60 60) u124 124) u127 127),Z1363,Z1363⟩,⟨(R (R Z2263 u48 48) u60 60),Z6888,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3575,(R Z7663 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z869,(R Z5093 u91 91),Z869,Z869⟩,⟨(R u65 Z1694 65),Z6210,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u52 Z2692 52) u60 60),Z7097,(R (R u52 Z2692 52) u60 60),(R (R u52 Z2692 52) u60 60)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4242 u60 60) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R Z5338 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z6494,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2931 121),Z7295,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4767 u78 78) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1210 96),(R (R Z5677 u60 60) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2123 121),Z6769,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,Z7462,Z3376,Z3376⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4920 u15 15) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1470,(R (R (R Z5867 u60 60) u124 124) u127 127),Z1470,Z1470⟩,⟨(R Z2342 u111 111),Z6937,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3620,Z7742,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3954,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z911,(R Z5164 u127 127),Z911,Z911⟩,⟨Z1750,(R Z6280 u46 46),Z1750,Z1750⟩,⟨(R u117 Z2744 117),Z7132,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,Z4382,Z270,Z270⟩,⟨Z1107,(R (R (R Z5415 u60 60) u124 124) u126 126),Z1107,Z1107⟩,⟨Z1955,(R Z6554 u46 46),Z1955,Z1955⟩,⟨(R u57 Z2951 57),Z7356,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z482,(R (R Z4799 u78 78) u91 91),Z482,Z482⟩,⟨(R u121 Z1279 121),(R Z5720 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z6800,Z2177,Z2177⟩,⟨Z3427,Z7525,Z3427,Z3427⟩⟩,⟨⟨Z657,(R (R Z4975 u15 15) u120 120),Z657,Z657⟩,⟨Z1506,Z5989,Z1506,Z1506⟩,⟨(R u112 Z2491 112),Z6972,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z966,(R (R Z5211 u91 91) u103 103),Z966,Z966⟩,⟨Z1791,(R Z6336 u46 46),Z1791,Z1791⟩,⟨(R u53 Z2761 53),Z7193,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4592,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1128,(R (R Z5495 u91 91) u120 120),Z1128,Z1128⟩,⟨Z1975,Z6716,Z1975,Z1975⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z7411,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z541,(R (R (R Z4846 u60 60) u78 78) u124 124),Z541,Z541⟩,⟨Z1328,(R Z5764 u120 120),Z1328,Z1328⟩,⟨(R u47 Z2207 47),(R Z6835 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3496,(R Z7593 u46 46),Z3496,Z3496⟩⟩,⟨⟨Z742,(R Z5013 u15 15),Z742,Z742⟩,⟨Z1566,Z6058,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7041,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3806,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u112 (R u96 Z804 96) 112),Z5059,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6146,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2663 u116 116),Z7073,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u68 Z173 68),Z4126,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1013 68),(R Z5305 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R Z6434 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2883 u64 64),Z7248,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4726 u60 60) u124 124) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1178,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1178,Z1178⟩,⟨(R u57 Z2086 57),Z6742,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3333,(R Z7440 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),(R (R Z5829 u60 60) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6892,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3585,(R Z7674 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z888,(R (R Z5101 u91 91) u127 127),Z888,Z888⟩,⟨Z1712,Z6238,Z1712,Z1712⟩,⟨(R u53 Z2725 53),Z7108,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z4296,Z225,Z225⟩,⟨(R u117 Z1069 117),(R (R Z5369 u103 103) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z6514,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2935 121),Z7301,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4783 u78 78) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1219 96),(R Z5685 u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2136,(R Z6775 u46 46),Z2136,Z2136⟩,⟨Z3386,Z7469,Z3386,Z3386⟩⟩,⟨⟨Z640,(R (R Z4933 u15 15) u120 120),Z640,Z640⟩,⟨Z1476,Z5914,Z1476,Z1476⟩,⟨(R Z2347 u111 111),Z6941,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3635,Z7770,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z916,(R (R Z5184 u60 60) u124 124),Z916,Z916⟩,⟨Z1761,Z6302,Z1761,Z1761⟩,⟨(R u117 Z2749 117),Z7145,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4501 u60 60) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1114,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1114,Z1114⟩,⟨Z1962,(R Z6586 u46 46),Z1962,Z1962⟩,⟨(R u121 Z2980 121),(R Z7373 u46 46),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1299,(R (R Z5728 u103 103) u120 120),Z1299,Z1299⟩,⟨Z2181,Z6808,Z2181,Z2181⟩,⟨Z3446,(R Z7535 u46 46),Z3446,Z3446⟩⟩,⟨⟨Z664,(R Z4992 u15 15),Z664,Z664⟩,⟨Z1510,Z6002,Z1510,Z1510⟩,⟨(R u112 Z2495 112),(R Z6988 u46 46),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4062 u15 15) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z970,(R (R Z5232 u60 60) u124 124),Z970,Z970⟩,⟨(R Z1813 u103 103),Z6361,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2786 117),(R Z7198 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4635 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1135,Z1135⟩,⟨(R u47 Z1986 47),Z6720,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7415,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z546,(R (R Z4853 u78 78) u103 103),Z546,Z546⟩,⟨Z1335,(R (R Z5785 u120 120) u127 127),Z1335,Z1335⟩,⟨Z2224,Z6843,Z2224,Z2224⟩,⟨Z3503,Z7637,Z3503,Z3503⟩⟩,⟨⟨Z752,(R (R (R Z5026 u15 15) u60 60) u124 124),Z752,Z752⟩,⟨(R u96 Z1581 96),Z6074,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u52 Z2576 52),(R Z7049 u46 46),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5077 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6170,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u52 Z2670 52),Z7077,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4178 u60 60) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),(R (R Z5312 u126 126) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),Z6455,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2918 57),(R Z7253 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,(R (R Z4737 u15 15) u78 78),Z384,Z384⟩,⟨Z1182,(R (R Z5586 u126 126) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6752,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z7448,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4902 u60 60) u78 78) u124 124) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),(R (R (R Z5836 u60 60) u124 124) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u112 Z2273 112),Z6904,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3593,(R Z7693 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,(R Z5134 u120 120),Z894,Z894⟩,⟨Z1734,Z6250,Z1734,Z1734⟩,⟨(R u53 Z2736 53),(R Z7114 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z243,(R Z4314 u91 91),Z243,Z243⟩,⟨Z1087,(R (R Z5387 u60 60) u124 124),Z1087,Z1087⟩,⟨Z1924,Z6538,Z1924,Z1924⟩,⟨(R u121 Z2939 121),Z7320,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z453,(R Z4789 u78 78),Z453,Z453⟩,⟨(R u57 Z1242 57),(R (R Z5699 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z6783,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3413,(R Z7479 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4949 u15 15) u60 60) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1490,Z5958,Z1490,Z1490⟩,⟨(R u112 Z2385 112),Z6952,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3642,Z7803,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3990 u78 78) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,(R (R (R Z5191 u60 60) u124 124) u127 127),Z940,Z940⟩,⟨Z1765,Z6310,Z1765,Z1765⟩,⟨Z2753,(R Z7163 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4537 u103 103) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1120,(R (R Z5455 u91 91) u103 103),Z1120,Z1120⟩,⟨Z1967,(R Z6614 u46 46),Z1967,Z1967⟩,⟨Z2999,Z7398,Z2999,Z2999⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4815 u78 78) u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1310,(R (R (R Z5740 u60 60) u103 103) u124 124),Z1310,Z1310⟩,⟨Z2185,Z6818,Z2185,Z2185⟩,⟨Z3471,Z7572,Z3471,Z3471⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4999 u15 15) u60 60) u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1520,(R Z6016 u46 46),Z1520,Z1520⟩,⟨(R u128 (R u112 Z2499 112) 128),(R Z6997 u46 46),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4084 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R (R Z5265 u60 60) u103 103) u124 124),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1818,Z6374,Z1818,Z1818⟩,⟨(R u53 Z2808 53),Z7219,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4674,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1151,(R (R Z5529 u60 60) u124 124),Z1151,Z1151⟩,⟨Z2030,Z6726,Z2030,Z2030⟩,⟨(R Z3180 u64 64),(R Z7419 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1339,(R (R Z5793 u60 60) u124 124),Z1339,Z1339⟩,⟨(R Z2236 u111 111),(R Z6859 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3534,Z7645,Z3534,Z3534⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z5034 u15 15) u126 126),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u96 Z1634 96),Z6102,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2607 u116 116),Z7056,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z5086 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z6190,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2679 52),Z7087,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u65 Z206 65),Z4198,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1053 117),(R Z5329 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1877 53),Z6470,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2927 57),Z7267,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4757 u78 78) u103 103),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1205,(R (R Z5662 u103 103) u127 127),Z1205,Z1205⟩,⟨(R u121 Z2115 121),Z6764,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z7455,Z3359,Z3359⟩⟩,⟨⟨Z607,(R (R Z4910 u15 15) u103 103),Z607,Z607⟩,⟨Z1449,(R (R Z5859 u120 120) u127 127),Z1449,Z1449⟩,⟨(R Z2292 u124 124),Z6933,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3606,Z7707,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z901,(R Z5140 u103 103),Z901,Z901⟩,⟨Z1743,Z6266,Z1743,Z1743⟩,⟨(R u117 Z2740 117),(R Z7124 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z251,(R Z4338 u91 91),Z251,Z251⟩,⟨Z1098,(R (R Z5409 u60 60) u124 124),Z1098,Z1098⟩,⟨(R Z1948 u46 46),Z6546,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2943 121),Z7337,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z464,(R Z4794 u78 78),Z464,Z464⟩,⟨(R u57 Z1254 57),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2166,(R Z6789 u46 46),Z2166,Z2166⟩,⟨Z3420,Z7507,Z3420,Z3420⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4958 u15 15) u91 91),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1498,Z5974,Z1498,Z1498⟩,⟨(R u47 Z2415 47),Z6963,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4028 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z947,(R (R Z5205 u60 60) u124 124),Z947,Z947⟩,⟨Z1787,Z6322,Z1787,Z1787⟩,⟨(R u53 Z2757 53),Z7189,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z315,(R (R (R Z4543 u60 60) u103 103) u124 124),Z315,Z315⟩,⟨Z1124,(R Z5476 u91 91),Z1124,Z1124⟩,⟨Z1971,Z6654,Z1971,Z1971⟩,⟨(R u57 Z3013 57),Z7402,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,(R (R Z4825 u78 78) u127 127),Z523,Z523⟩,⟨Z1320,(R (R (R (R Z5750 u60 60) u103 103) u124 124) u126 126),Z1320,Z1320⟩,⟨Z2189,Z6824,Z2189,Z2189⟩,⟨Z3489,(R Z7584 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z734,(R (R (R (R Z5009 u15 15) u60 60) u103 103) u124 124),Z734,Z734⟩,⟨(R u96 Z1537 96),Z6042,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7017,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4108 u15 15) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z987 4),(R Z5283 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u52 (R u4 Z1828 4) 52),Z6402,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u53 Z2818 53),(R Z7223 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4697 u60 60) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1161,(R Z5547 u120 120),Z1161,Z1161⟩,⟨(R Z2052 u48 48),Z6733,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7426,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4870 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R (R Z5808 u60 60) u124 124),Z1347,Z1347⟩,⟨(R Z2240 u111 111),Z6869,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3548,Z7654,Z3548,Z3548⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z5045 u15 15) u126 126),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u96 Z1638 96),Z6114,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2611,Z7062,Z2611,Z2611⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z790 96),(R (R (R (R Z5055 u15 15) u60 60) u124 124) u127 127),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 Z1644 96),Z6130,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2659,Z7070,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4118 u15 15) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1004 68),Z5298,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6422,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u117 Z2845 117),Z7238,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1175,(R Z5573 u120 120),Z1175,Z1175⟩,⟨(R u112 Z2071 112),Z6738,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3323,Z7435,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,(R (R Z5816 u126 126) u127 127),Z1367,Z1367⟩,⟨(R Z2264 u48 48),Z6889,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3581,Z7667,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R Z5094 u91 91),Z882,Z882⟩,⟨(R u65 Z1698 65),Z6214,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2721 53),Z7098,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4254 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),(R Z5339 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1887 53),Z6502,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u121 Z2932 121),Z7296,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4769 u78 78) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1211,(R Z5678 u126 126),Z1211,Z1211⟩,⟨(R u121 Z2125 121),Z6770,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,Z7463,Z3382,Z3382⟩⟩,⟨⟨Z637,(R (R Z4926 u15 15) u103 103),Z637,Z637⟩,⟨Z1471,(R (R (R (R Z5869 u60 60) u120 120) u124 124) u126 126),Z1471,Z1471⟩,⟨(R Z2344 u111 111),Z6938,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3621,Z7749,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3958 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z913,(R Z5170 u126 126),Z913,Z913⟩,⟨Z1752,Z6294,Z1752,Z1752⟩,⟨(R u117 Z2745 117),(R Z7133 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4388,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1108,(R (R (R Z5416 u60 60) u124 124) u127 127),Z1108,Z1108⟩,⟨Z1957,(R Z6556 u46 46),Z1957,Z1957⟩,⟨(R u57 Z2952 57),Z7357,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4804 u78 78) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5721 u103 103) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2178,Z6801,Z2178,Z2178⟩,⟨Z3428,Z7526,Z3428,Z3428⟩⟩,⟨⟨Z658,(R (R (R Z4976 u15 15) u60 60) u124 124),Z658,Z658⟩,⟨Z1507,Z5990,Z1507,Z1507⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6975,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4052 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z967 u91 91),(R Z5213 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1793,Z6350,Z1793,Z1793⟩,⟨(R u53 Z2762 53),Z7194,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4609 u60 60) u124 124),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1129,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1129,Z1129⟩,⟨Z1976,Z6717,Z1976,Z1976⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7412,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4848 u78 78) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1329,(R (R Z5776 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2217,Z6839,Z2217,Z2217⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩,⟨⟨Z743,(R (R (R Z5018 u15 15) u60 60) u124 124),Z743,Z743⟩,⟨Z1568,Z6061,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7042,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3808,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z811,(R (R Z5070 u60 60) u124 124),Z811,Z811⟩,⟨(R u128 (R u96 Z1648 96) 128),Z6150,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2665,Z7074,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z174 68),(R Z4130 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1018 u116 116),(R (R (R Z5307 u60 60) u120 120) u124 124),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u68 Z1853 68),Z6450,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2914 57),Z7250,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1179,(R (R Z5582 u120 120) u126 126),Z1179,Z1179⟩,⟨(R u57 Z2089 57),Z6743,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,Z7444,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u60 60),(R (R (R Z5832 u60 60) u120 120) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6893,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3586,Z7688,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z889,(R (R Z5112 u60 60) u124 124),Z889,Z889⟩,⟨Z1718,Z6242,Z1718,Z1718⟩,⟨(R u53 Z2729 53),Z7109,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,(R (R Z4301 u60 60) u124 124),Z228,Z228⟩,⟨Z1076,(R (R (R Z5370 u60 60) u103 103) u124 124),Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R Z6518 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2936 121),Z7302,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4784 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1222 96),(R Z5686 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2140,Z6780,Z2140,Z2140⟩,⟨Z3388,(R Z7470 u46 46),Z3388,Z3388⟩⟩,⟨⟨Z641,(R (R (R Z4934 u15 15) u60 60) u124 124),Z641,Z641⟩,⟨Z1479,Z5923,Z1479,Z1479⟩,⟨(R u112 Z2375 112),(R Z6942 u46 46),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3637,Z7771,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z917,(R (R (R Z5187 u60 60) u120 120) u124 124),Z917,Z917⟩,⟨Z1762,Z6304,Z1762,Z1762⟩,⟨(R u117 Z2750 117),Z7147,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4502 u60 60) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1115,(R (R Z5429 u91 91) u126 126),Z1115,Z1115⟩,⟨Z1963,Z6602,Z1963,Z1963⟩,⟨(R u121 Z2981 121),(R Z7379 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1300,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1300,Z1300⟩,⟨Z2182,Z6809,Z2182,Z2182⟩,⟨Z3456,(R Z7553 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z666,(R Z4993 u15 15),Z666,Z666⟩,⟨Z1517,Z6006,Z1517,Z1517⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6994,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4064 u15 15) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z973 4),(R Z5233 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1814 u103 103),Z6362,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2789 117),Z7202,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4637 u60 60) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1136,(R (R (R (R Z5506 u60 60) u91 91) u124 124) u126 126),Z1136,Z1136⟩,⟨(R u47 Z1988 47),Z6721,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7416,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4854 u78 78) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1336,(R (R (R Z5786 u60 60) u124 124) u126 126),Z1336,Z1336⟩,⟨Z2225,(R Z6844 u46 46),Z2225,Z2225⟩,⟨Z3505,(R Z7639 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z5027 u15 15) u126 126),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u96 Z1582 96),Z6078,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2585,Z7053,Z2585,Z2585⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3831,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5079,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6174,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u52 Z2672 52),(R Z7078 u46 46),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u1 Z181 1),Z4190,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u53 Z1038 53),(R Z5313 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1865 u116 116),Z6456,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2922 57),Z7259,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z387,(R (R Z4742 u15 15) u78 78),Z387,Z387⟩,⟨Z1186,(R Z5654 u103 103),Z1186,Z1186⟩,⟨(R u57 Z2097 57),Z6754,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,(R Z7449 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z595,(R (R (R Z4903 u78 78) u126 126) u127 127),Z595,Z595⟩,⟨(R u96 Z1432 96),(R (R Z5837 u126 126) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 Z2275 112),Z6907,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3594,Z7699,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,(R (R Z5135 u60 60) u124 124),Z895,Z895⟩,⟨Z1735,Z6253,Z1735,Z1735⟩,⟨(R u117 Z2737 117),Z7118,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z248,(R Z4322 u91 91),Z248,Z248⟩,⟨Z1088,(R Z5388 u126 126),Z1088,Z1088⟩,⟨Z1928,Z6541,Z1928,Z1928⟩,⟨(R u121 Z2940 121),Z7323,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z459,(R Z4790 u78 78),Z459,Z459⟩,⟨(R u57 Z1248 57),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u46 46),Z6784,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3415,Z7501,Z3415,Z3415⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4950 u15 15) u126 126),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1495,Z5962,Z1495,Z1495⟩,⟨(R (R Z2399 u78 78) u126 126),Z6959,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3644,(R Z7804 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,(R (R Z5192 u126 126) u127 127),Z941,Z941⟩,⟨Z1771,Z6314,Z1771,Z1771⟩,⟨(R u53 Z2754 53),Z7175,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4539 u103 103) u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1121,(R (R (R (R Z5461 u60 60) u91 91) u103 103) u124 124),Z1121,Z1121⟩,⟨Z1968,Z6630,Z1968,Z1968⟩,⟨(R u57 Z3010 57),Z7399,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,(R Z4818 u78 78),Z517,Z517⟩,⟨Z1313,(R (R (R Z5744 u60 60) u103 103) u124 124),Z1313,Z1313⟩,⟨Z2186,Z6819,Z2186,Z2186⟩,⟨Z3472,(R Z7574 u46 46),Z3472,Z3472⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z5000 u15 15) u126 126),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1527 96),Z6030,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z7005 u46 46),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4088 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z982 4),(R (R Z5267 u103 103) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z6378,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),Z7220,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4681 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1156,(R Z5533 u103 103),Z1156,Z1156⟩,⟨Z2031,(R Z6727 u46 46),Z2031,Z2031⟩,⟨(R (R Z3181 u46 46) u64 64),Z7423,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4864 u78 78) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1340,(R Z5794 u126 126),Z1340,Z1340⟩,⟨(R Z2237 u111 111),Z6863,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3540,Z7646,Z3540,Z3540⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z5035 u15 15) u127 127),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u96 Z1635 96),Z6106,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2608 u116 116),Z7057,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5087 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1680,Z6193,Z1680,Z1680⟩,⟨(R u52 Z2689 52),Z7089,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u65 Z207 65),Z4206,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),Z5332,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),Z6474,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2928 57),Z7278,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4763 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),(R (R Z5669 u60 60) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2117 121),Z6766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z7456,Z3372,Z3372⟩⟩,⟨⟨Z609,(R Z4912 u15 15),Z609,Z609⟩,⟨Z1450,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1450,Z1450⟩,⟨Z2295,Z6934,Z2295,Z2295⟩,⟨Z3609,(R Z7719 u46 46),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z903,(R (R Z5154 u60 60) u124 124),Z903,Z903⟩,⟨Z1744,Z6270,Z1744,Z1744⟩,⟨(R u117 Z2741 117),Z7128,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z254,(R Z4346 u91 91),Z254,Z254⟩,⟨Z1100,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1100,Z1100⟩,⟨(R Z1949 u46 46),Z6549,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2944 121),(R Z7339 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z466,(R (R Z4795 u78 78) u120 120),Z466,Z466⟩,⟨(R u121 Z1268 121),(R Z5708 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2173,Z6795,Z2173,Z2173⟩,⟨Z3422,(R Z7508 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z653,(R (R (R Z4962 u15 15) u91 91) u120 120),Z653,Z653⟩,⟨Z1499,Z5978,Z1499,Z1499⟩,⟨(R u47 Z2418 47),Z6964,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4032 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z950,(R Z5206 u126 126),Z950,Z950⟩,⟨Z1788,Z6326,Z1788,Z1788⟩,⟨(R u53 Z2758 53),Z7190,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z321,Z4566,Z321,Z321⟩,⟨Z1125,(R (R (R Z5478 u60 60) u91 91) u124 124),Z1125,Z1125⟩,⟨Z1972,(R Z6658 u46 46),Z1972,Z1972⟩,⟨(R u57 Z3014 57),Z7405,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z526,(R (R Z4838 u78 78) u103 103),Z526,Z526⟩,⟨Z1322,(R (R (R (R Z5751 u60 60) u103 103) u124 124) u127 127),Z1322,Z1322⟩,⟨(R u47 Z2194 47),(R Z6825 u46 46),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3491,Z7588,Z3491,Z3491⟩⟩,⟨⟨Z736,(R (R (R Z5010 u15 15) u103 103) u126 126),Z736,Z736⟩,⟨(R (R Z1551 u78 78) u126 126),Z6046,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7018 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4109 u15 15) u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z5284 u127 127),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u4 Z1831 4),Z6406,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2819 53),Z7228,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4699 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1163,(R (R Z5548 u60 60) u124 124),Z1163,Z1163⟩,⟨Z2053,Z6734,Z2053,Z2053⟩,⟨(R Z3233 u64 64),Z7428,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4871 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1349,Z1349⟩,⟨(R Z2241 u111 111),(R Z6870 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3550,(R Z7656 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z5048 u15 15) u60 60) u124 124),(R (R (R Z781 u15 15) u32 32) u48 48),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6118,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2613,Z7063,Z2613,Z2613⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z792 96),(R (R (R Z5056 u15 15) u126 126) u127 127),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6138,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2660 u116 116),Z7071,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4120 u15 15) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1008 68),(R (R Z5300 u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z6426,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z7242,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1176,(R (R Z5574 u60 60) u124 124),Z1176,Z1176⟩,⟨(R (R Z2079 u103 103) u120 120),Z6739,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3327,Z7438,Z3327,Z3327⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4882 u78 78) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z5823,Z1394,Z1394⟩,⟨(R (R Z2265 u48 48) u60 60),Z6890,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3582,(R Z7669 u46 46),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R (R (R Z5099 u60 60) u91 91) u124 124),Z885,Z885⟩,⟨(R u65 Z1700 65),(R Z6218 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),(R Z7103 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4272 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),(R (R Z5360 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z6506,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2933 121),Z7297,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4780 u78 78) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1213 96),(R Z5679 u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2126 121),Z6773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R Z7464 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z638,(R Z4928 u15 15),Z638,Z638⟩,⟨Z1472,(R (R (R (R Z5870 u60 60) u120 120) u124 124) u127 127),Z1472,Z1472⟩,⟨(R Z2345 u111 111),Z6939,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3632,(R Z7755 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,(R Z3978 u78 78),Z88,Z88⟩,⟨Z914,(R Z5171 u127 127),Z914,Z914⟩,⟨Z1755,Z6296,Z1755,Z1755⟩,⟨(R u117 Z2747 117),Z7139,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4409 u60 60) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1110,(R (R Z5417 u126 126) u127 127),Z1110,Z1110⟩,⟨Z1959,Z6570,Z1959,Z1959⟩,⟨(R u57 Z2953 57),(R Z7358 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4805 u78 78) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1282 u91 91),(R (R (R Z5722 u60 60) u103 103) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2179,(R Z6802 u46 46),Z2179,Z2179⟩,⟨Z3430,(R Z7527 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z660,(R (R Z4977 u15 15) u126 126),Z660,Z660⟩,⟨Z1508,Z5994,Z1508,Z1508⟩,⟨(R u112 Z2493 112),Z6976,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4056 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z968 u91 91),(R (R (R Z5219 u60 60) u91 91) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1799,Z6354,Z1799,Z1799⟩,⟨(R u53 Z2763 53),Z7196,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4610 u60 60) u124 124),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1130,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1130,Z1130⟩,⟨(R u47 Z1982 47),Z6718,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7413,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4850 u78 78) u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1330,(R (R Z5780 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2219,Z6840,Z2219,Z2219⟩,⟨Z3500,(R Z7601 u46 46),Z3500,Z3500⟩⟩,⟨⟨Z745,(R Z5021 u15 15),Z745,Z745⟩,⟨Z1571,Z6062,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7043,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R Z5072 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1649 96),(R Z6154 u46 46),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u52 Z2667 52),Z7075,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z175,Z4150,Z175,Z175⟩,⟨Z1023,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z6453,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2916 57),Z7251,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4728 u60 60) u124 124) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1180,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1180,Z1180⟩,⟨(R u57 Z2091 57),(R Z6744 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3341,Z7445,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5834 u120 120) u127 127),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u112 Z2269 112),Z6896,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3589,Z7691,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z891,(R Z5113 u126 126),Z891,Z891⟩,⟨Z1723,Z6246,Z1723,Z1723⟩,⟨(R u53 Z2732 53),Z7111,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z237,(R (R Z4302 u60 60) u124 124),Z237,Z237⟩,⟨Z1077,Z5376,Z1077,Z1077⟩,⟨(R u117 Z1917 117),Z6533,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2937 121),(R Z7303 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z436,(R Z4787 u78 78),Z436,Z436⟩,⟨(R Z1231 u120 120),(R Z5694 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2151,Z6781,Z2151,Z2151⟩,⟨Z3390,Z7474,Z3390,Z3390⟩⟩,⟨⟨Z644,(R Z4938 u15 15),Z644,Z644⟩,⟨Z1481,Z5954,Z1481,Z1481⟩,⟨(R u112 Z2376 112),Z6946,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3639,Z7797,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3987 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,(R (R Z5189 u120 120) u127 127),Z935,Z935⟩,⟨Z1763,Z6306,Z1763,Z1763⟩,⟨(R u117 Z2751 117),(R Z7154 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,(R (R Z4504 u60 60) u124 124),Z281,Z281⟩,⟨Z1116,(R (R Z5430 u91 91) u127 127),Z1116,Z1116⟩,⟨Z1965,Z6606,Z1965,Z1965⟩,⟨(R u121 Z2982 121),(R Z7384 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z493,(R (R (R Z4812 u78 78) u91 91) u127 127),Z493,Z493⟩,⟨Z1302,(R (R Z5730 u103 103) u126 126),Z1302,Z1302⟩,⟨Z2183,Z6812,Z2183,Z2183⟩,⟨Z3469,Z7567,Z3469,Z3469⟩⟩,⟨⟨Z669,(R Z4994 u15 15),Z669,Z669⟩,⟨Z1518,Z6010,Z1518,Z1518⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6995,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4068 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z976 4),(R Z5259 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,Z6366,Z1815,Z1815⟩,⟨(R (R Z2805 u120 120) u126 126),Z7215,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4638 u60 60) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1137,(R (R (R (R Z5507 u60 60) u91 91) u124 124) u127 127),Z1137,Z1137⟩,⟨(R u47 Z1995 47),Z6722,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7417,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1337,(R (R (R Z5787 u60 60) u124 124) u127 127),Z1337,Z1337⟩,⟨Z2230,Z6850,Z2230,Z2230⟩,⟨Z3530,Z7643,Z3530,Z3530⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5028 u15 15) u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u96 Z1587 96),Z6082,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2604,Z7054,Z2604,Z2604⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5080,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1653 96),Z6178,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u52 Z2673 52),Z7084,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4193 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z5324 u60 60) u91 91) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,Z6462,Z1871,Z1871⟩,⟨(R u57 Z2925 57),(R Z7261 u46 46),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1192,(R Z5655 u103 103),Z1192,Z1192⟩,⟨(R u57 Z2099 57),Z6755,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,Z7453,Z3355,Z3355⟩⟩,⟨⟨Z599,(R Z4905 u15 15),Z599,Z599⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5854 u60 60) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2279 112),Z6922,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3595,(R Z7701 u46 46),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z897,(R Z5136 u126 126),Z897,Z897⟩,⟨Z1736,Z6254,Z1736,Z1736⟩,⟨(R u117 Z2738 117),Z7122,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z249,(R (R Z4326 u91 91) u103 103),Z249,Z249⟩,⟨Z1090,(R (R Z5394 u60 60) u124 124),Z1090,Z1090⟩,⟨Z1937,Z6542,Z1937,Z1937⟩,⟨(R u121 Z2941 121),(R Z7328 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z461,(R Z4791 u78 78),Z461,Z461⟩,⟨(R u57 Z1250 57),(R (R Z5704 u120 120) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2162 u46 46),Z6787,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3417,Z7502,Z3417,Z3417⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4954 u15 15) u91 91),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1496,Z5966,Z1496,Z1496⟩,⟨(R u47 Z2412 47),Z6960,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3645,(R Z7819 u46 46),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4010 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,Z5194,Z942,Z942⟩,⟨Z1773,Z6318,Z1773,Z1773⟩,⟨(R u53 Z2755 53),Z7179,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,(R (R (R Z4541 u60 60) u103 103) u124 124),Z304,Z304⟩,⟨Z1122,(R (R (R Z5470 u60 60) u91 91) u124 124),Z1122,Z1122⟩,⟨Z1969,Z6634,Z1969,Z1969⟩,⟨(R u57 Z3011 57),Z7400,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4822 u78 78) u120 120),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1316,(R (R Z5746 u103 103) u127 127),Z1316,Z1316⟩,⟨Z2187,Z6820,Z2187,Z2187⟩,⟨Z3475,Z7578,Z3475,Z3475⟩⟩,⟨⟨Z732,(R (R Z5001 u15 15) u127 127),Z732,Z732⟩,⟨(R u96 Z1528 96),Z6034,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7009,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4092 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z984 4),(R (R Z5274 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z6382,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2810 53),Z7221,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4682 u60 60) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1158,(R (R (R Z5539 u60 60) u103 103) u124 124),Z1158,Z1158⟩,⟨Z2033,Z6731,Z2033,Z2033⟩,⟨(R (R Z3182 u46 46) u64 64),Z7424,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4865 u60 60) u78 78) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1344,Z5802,Z1344,Z1344⟩,⟨(R Z2238 u111 111),Z6864,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3545,Z7647,Z3545,Z3545⟩⟩,⟨⟨Z758,(R Z5042 u15 15),Z758,Z758⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6109,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2609 u116 116),Z7058,(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z5088 u91 91),Z859,Z859⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u52 Z2690 52) u60 60),(R Z7091 u46 46),(R (R u52 Z2690 52) u60 60),(R (R u52 Z2690 52) u60 60)⟩⟩,⟨⟨(R u65 Z208 65),Z4214,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),(R Z5336 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1881 53),(R Z6478 u46 46),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 Z2929 57),(R Z7279 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4764 u78 78) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u32 32),Z5672,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2119 121),Z6767,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R Z7457 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z618,(R (R (R Z4918 u15 15) u60 60) u124 124),Z618,Z618⟩,⟨Z1458,(R (R (R Z5861 u60 60) u124 124) u127 127),Z1458,Z1458⟩,⟨(R Z2320 u46 46),Z6935,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3610,Z7735,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z905,Z5157,Z905,Z905⟩,⟨Z1746,Z6274,Z1746,Z1746⟩,⟨(R u117 Z2742 117),Z7129,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z257,(R (R (R Z4357 u60 60) u91 91) u124 124),Z257,Z257⟩,⟨Z1101,(R (R Z5413 u120 120) u126 126),Z1101,Z1101⟩,⟨Z1951,Z6550,Z1951,Z1951⟩,⟨(R u121 Z2945 121),Z7343,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z469,(R (R (R Z4796 u60 60) u78 78) u124 124),Z469,Z469⟩,⟨(R u121 Z1270 121),(R Z5717 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2175,Z6796,Z2175,Z2175⟩,⟨Z3424,Z7516,Z3424,Z3424⟩⟩,⟨⟨Z654,(R (R (R (R Z4963 u15 15) u60 60) u91 91) u124 124),Z654,Z654⟩,⟨Z1500,Z5982,Z1500,Z1500⟩,⟨(R (R u47 (R Z2423 u15 15) 47) u48 48),Z6966,(R (R u47 (R Z2423 u15 15) 47) u48 48),(R (R u47 (R Z2423 u15 15) 47) u48 48)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z956,(R Z5207 u127 127),Z956,Z956⟩,⟨Z1789,Z6330,Z1789,Z1789⟩,⟨(R u53 Z2759 53),Z7191,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z328,(R (R Z4577 u60 60) u124 124),Z328,Z328⟩,⟨Z1126,(R (R (R Z5485 u60 60) u91 91) u124 124),Z1126,Z1126⟩,⟨Z1973,(R Z6674 u46 46),Z1973,Z1973⟩,⟨(R u57 Z3015 57),Z7406,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z532,(R Z4840 u78 78),Z532,Z532⟩,⟨Z1325,(R (R (R Z5752 u103 103) u126 126) u127 127),Z1325,Z1325⟩,⟨(R u47 Z2196 47),Z6829,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3493,Z7591,Z3493,Z3493⟩⟩,⟨⟨Z737,(R (R (R Z5011 u15 15) u103 103) u127 127),Z737,Z737⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7023 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4110 u15 15) u60 60) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z5289 u60 60) u124 124),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u4 Z1833 4),Z6409,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2820 53),Z7230,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1167,Z5551,Z1167,Z1167⟩,⟨(R Z2055 u48 48),Z6735,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3317,Z7429,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1351,(R (R Z5813 u120 120) u127 127),Z1351,Z1351⟩,⟨Z2242,(R Z6874 u46 46),Z2242,Z2242⟩,⟨Z3566,Z7661,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6124,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u52 Z2623 52),(R Z7064 u46 46),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u112 (R u96 Z794 96) 112),(R Z5058 u91 91),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u96 Z1646 96),Z6142,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2661 u116 116),Z7072,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u68 Z172 68),Z4122,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1010 68),(R (R Z5304 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z6430,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u52 Z2878 52),(R Z7244 u46 46),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4725 u60 60) u124 124) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1177,(R (R Z5578 u60 60) u124 124),Z1177,Z1177⟩,⟨Z2083,Z6740,Z2083,Z2083⟩,⟨Z3331,Z7439,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1396,(R (R Z5825 u60 60) u124 124),Z1396,Z1396⟩,⟨(R Z2266 u60 60),Z6891,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3583,Z7673,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R Z5100 u91 91) u126 126),Z887,Z887⟩,⟨Z1706,Z6234,Z1706,Z1706⟩,⟨(R u53 Z2724 53),Z7107,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4274,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R Z5368 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z6510,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2934 121),Z7298,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1216 96),(R (R Z5684 u60 60) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2128 121),Z6774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z7468,Z3385,Z3385⟩⟩,⟨⟨Z639,(R Z4929 u15 15),Z639,Z639⟩,⟨Z1473,(R (R (R (R Z5872 u60 60) u124 124) u126 126) u127 127),Z1473,Z1473⟩,⟨Z2346,Z6940,Z2346,Z2346⟩,⟨Z3633,(R Z7759 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z915,(R (R Z5180 u60 60) u124 124),Z915,Z915⟩,⟨Z1760,Z6298,Z1760,Z1760⟩,⟨(R u117 Z2748 117),(R Z7141 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z277,(R (R Z4410 u60 60) u124 124),Z277,Z277⟩,⟨Z1113,(R Z5422 u91 91),Z1113,Z1113⟩,⟨Z1961,Z6578,Z1961,Z1961⟩,⟨(R u57 Z2954 57),(R Z7366 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z490,(R (R Z4808 u78 78) u91 91),Z490,Z490⟩,⟨Z1288,(R (R Z5723 u103 103) u126 126),Z1288,Z1288⟩,⟨Z2180,Z6807,Z2180,Z2180⟩,⟨Z3441,Z7533,Z3441,Z3441⟩⟩,⟨⟨Z663,(R (R Z4991 u15 15) u103 103),Z663,Z663⟩,⟨Z1509,Z5998,Z1509,Z1509⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z6978 u46 46),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4061 u15 15) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z969 u91 91),(R (R Z5220 u91 91) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1805,Z6358,Z1805,Z1805⟩,⟨(R u117 Z2785 117),Z7197,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z334,(R (R Z4612 u60 60) u124 124),Z334,Z334⟩,⟨Z1134,(R (R (R (R Z5503 u60 60) u91 91) u120 120) u124 124),Z1134,Z1134⟩,⟨Z1984,Z6719,Z1984,Z1984⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7414,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4851 u78 78) u103 103),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1331,(R (R (R Z5783 u60 60) u120 120) u124 124),Z1331,Z1331⟩,⟨Z2223,Z6842,Z2223,Z2223⟩,⟨Z3501,Z7633,Z3501,Z3501⟩⟩,⟨⟨Z748,(R Z5023 u15 15),Z748,Z748⟩,⟨(R (R Z1574 u15 15) u32 32),Z6070,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2560,Z7047,Z2560,Z2560⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z819 1),Z5074,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6156 u46 46),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u52 Z2669 52),Z7076,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4175 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z6454,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2917 57),Z7252,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4735 u15 15) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1181,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1181,Z1181⟩,⟨(R u57 Z2093 57),Z6751,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,Z7447,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z4901 u60 60) u78 78) u124 124) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5835 u60 60) u124 124) u126 126),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2272,(R Z6897 u46 46),Z2272,Z2272⟩,⟨Z3591,Z7692,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,(R Z5114 u127 127),Z892,Z892⟩,⟨Z1729,Z6248,Z1729,Z1729⟩,⟨(R u53 Z2735 53),Z7112,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z238,(R (R Z4304 u60 60) u124 124),Z238,Z238⟩,⟨Z1079,(R (R Z5379 u60 60) u124 124),Z1079,Z1079⟩,⟨(R Z1919 u103 103),Z6537,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2938 121),(R Z7316 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,(R (R Z4788 u78 78) u103 103),Z440,Z440⟩,⟨(R u57 Z1239 57),(R (R Z5695 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2152,Z6782,Z2152,Z2152⟩,⟨Z3412,(R Z7475 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z645,(R (R Z4948 u15 15) u120 120),Z645,Z645⟩,⟨Z1487,Z5957,Z1487,Z1487⟩,⟨Z2379,Z6949,Z2379,Z2379⟩,⟨Z3641,(R Z7799 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,(R (R (R Z5190 u60 60) u124 124) u126 126),Z938,Z938⟩,⟨Z1764,Z6309,Z1764,Z1764⟩,⟨(R u117 Z2752 117),(R Z7159 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z291,(R Z4520 u103 103),Z291,Z291⟩,⟨Z1119,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1119,Z1119⟩,⟨Z1966,Z6610,Z1966,Z1966⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7388 u46 46),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4814 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1305,(R (R Z5731 u103 103) u127 127),Z1305,Z1305⟩,⟨Z2184,(R Z6814 u46 46),Z2184,Z2184⟩,⟨Z3470,Z7568,Z3470,Z3470⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4998 u15 15) u120 120),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1519,(R Z6014 u46 46),Z1519,Z1519⟩,⟨(R u112 Z2498 112),Z6996,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3694⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4080 u15 15) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z978 4),(R Z5260 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1817 u103 103),Z6370,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2807 53),Z7217,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4639 u60 60) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1146,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1146,Z1146⟩,⟨Z2000,Z6725,Z2000,Z2000⟩,⟨(R (R Z3179 u46 46) u64 64),Z7418,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1338,(R Z5792 u120 120),Z1338,Z1338⟩,⟨Z2235,(R Z6852 u46 46),Z2235,Z2235⟩,⟨Z3531,Z7644,Z3531,Z3531⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z5033 u15 15) u60 60) u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1593,(R Z6086 u46 46),Z1593,Z1593⟩,⟨Z2606,Z7055,Z2606,Z2606⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5085 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z6182,Z1659,Z1659⟩,⟨(R u52 Z2678 52),Z7085,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4194 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1043 53),(R (R Z5326 u91 91) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),Z6466,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2926 57),Z7266,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4752 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u32 32),(R (R (R Z5660 u60 60) u103 103) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2112 121),(R Z6760 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,Z7454,Z3357,Z3357⟩⟩,⟨⟨Z605,(R Z4907 u15 15),Z605,Z605⟩,⟨Z1447,(R Z5855 u126 126),Z1447,Z1447⟩,⟨(R u112 Z2281 112),Z6932,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3596,Z7706,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z899,(R Z5139 u103 103),Z899,Z899⟩,⟨Z1738,Z6262,Z1738,Z1738⟩,⟨(R u117 Z2739 117),Z7123,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z250,(R Z4330 u91 91),Z250,Z250⟩,⟨Z1093,(R (R Z5405 u60 60) u124 124),Z1093,Z1093⟩,⟨(R Z1945 u46 46),Z6545,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2942 121),Z7333,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z462,(R Z4793 u78 78),Z462,Z462⟩,⟨(R u57 Z1253 57),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2164,Z6788,Z2164,Z2164⟩,⟨Z3418,Z7506,Z3418,Z3418⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4957 u15 15) u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1497,Z5970,Z1497,Z1497⟩,⟨(R u47 Z2413 47),Z6961,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3647,(R Z7833 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4016 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z944,Z5202,Z944,Z944⟩,⟨Z1782,Z6320,Z1782,Z1782⟩,⟨(R u53 Z2756 53),(R Z7184 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4542 u60 60) u103 103) u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1123,(R Z5473 u91 91),Z1123,Z1123⟩,⟨Z1970,(R Z6638 u46 46),Z1970,Z1970⟩,⟨(R u57 Z3012 57),Z7401,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R Z4823 u60 60) u78 78) u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1317,(R (R (R (R Z5747 u60 60) u103 103) u120 120) u124 124),Z1317,Z1317⟩,⟨Z2188,Z6823,Z2188,Z2188⟩,⟨Z3488,Z7582,Z3488,Z3488⟩⟩,⟨⟨Z733,(R (R Z5003 u15 15) u103 103),Z733,Z733⟩,⟨Z1531,Z6038,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7010,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4107 u15 15) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u52 (R u4 Z986 4) 52),Z5277,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u4 Z1827 4),(R Z6386 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),Z7222,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4683 u60 60) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1160,Z5545,Z1160,Z1160⟩,⟨Z2046,Z6732,Z2046,Z2046⟩,⟨(R Z3183 u46 46),Z7425,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4868 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,(R (R Z5804 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2239,(R Z6865 u46 46),Z2239,Z2239⟩,⟨Z3547,(R Z7648 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z5044 u15 15) u60 60) u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1637 96),Z6110,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2610 u116 116),Z7059,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z5091 u91 91) u103 103),Z864,Z864⟩,⟨(R u65 Z1692 65),Z6206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u52 Z2691 52) u60 60),Z7095,(R (R u52 Z2691 52) u60 60),(R (R u52 Z2691 52) u60 60)⟩⟩,⟨⟨(R u65 Z212 65),Z4230,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),(R (R Z5337 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1883 53),Z6493,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u121 Z2930 121),Z7294,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,Z5675,Z1209,Z1209⟩,⟨(R u121 Z2121 121),Z6768,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,Z7461,Z3375,Z3375⟩⟩,⟨⟨Z619,(R (R Z4919 u15 15) u126 126),Z619,Z619⟩,⟨Z1469,(R (R (R Z5866 u60 60) u124 124) u126 126),Z1469,Z1469⟩,⟨Z2330,Z6936,Z2330,Z2330⟩,⟨Z3613,(R Z7737 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3930 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z908,(R Z5163 u126 126),Z908,Z908⟩,⟨Z1749,(R Z6278 u46 46),Z1749,Z1749⟩,⟨(R u117 Z2743 117),Z7131,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z264,(R (R (R Z4358 u60 60) u91 91) u124 124),Z264,Z264⟩,⟨Z1103,(R (R Z5414 u120 120) u127 127),Z1103,Z1103⟩,⟨Z1954,(R Z6553 u46 46),Z1954,Z1954⟩,⟨Z2946,(R Z7349 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z476,(R (R Z4798 u78 78) u127 127),Z476,Z476⟩,⟨(R u121 Z1271 121),(R Z5719 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2176,Z6798,Z2176,Z2176⟩,⟨Z3425,(R Z7518 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z655,(R Z4970 u15 15),Z655,Z655⟩,⟨Z1505,Z5986,Z1505,Z1505⟩,⟨(R (R u47 (R Z2424 u15 15) 47) u48 48),(R Z6967 u46 46),(R (R u47 (R Z2424 u15 15) 47) u48 48),(R (R u47 (R Z2424 u15 15) 47) u48 48)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z964 u91 91),(R Z5210 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1790,(R Z6334 u46 46),Z1790,Z1790⟩,⟨(R u53 Z2760 53),Z7192,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4578 u60 60) u124 124),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1127,(R Z5494 u91 91),Z1127,Z1127⟩,⟨Z1974,Z6713,Z1974,Z1974⟩,⟨(R u121 Z3039 121),(R Z7407 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4841 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1326,(R (R Z5758 u60 60) u124 124),Z1326,Z1326⟩,⟨Z2198,Z6834,Z2198,Z2198⟩,⟨Z3495,Z7592,Z3495,Z3495⟩⟩,⟨⟨Z739,(R Z5012 u15 15),Z739,Z739⟩,⟨Z1564,Z6054,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7038,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4111 u15 15) u60 60) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z999 68),(R Z5290 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6410,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u53 Z2821 53),Z7232,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1172,(R (R Z5556 u60 60) u124 124),Z1172,Z1172⟩,⟨(R Z2056 u48 48),Z6736,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3319,(R Z7430 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4875 u78 78) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1358,(R (R (R Z5814 u60 60) u124 124) u126 126),Z1358,Z1358⟩,⟨Z2246,Z6886,Z2246,Z2246⟩,⟨Z3570,Z7662,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z5053 u15 15) u120 120) u127 127),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6126,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2639,Z7068,Z2639,Z2639⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30115 ok30115)
