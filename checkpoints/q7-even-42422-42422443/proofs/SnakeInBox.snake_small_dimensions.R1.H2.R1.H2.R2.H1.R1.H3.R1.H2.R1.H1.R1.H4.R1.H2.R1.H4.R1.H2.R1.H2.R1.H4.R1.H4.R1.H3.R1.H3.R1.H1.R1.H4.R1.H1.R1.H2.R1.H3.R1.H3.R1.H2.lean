import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s38179 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 107764756545596) (lf 90117)) (node (lf 11342766243) (lf 1035953267681312868) (lf 11342766243) (lf 11342766243)) (node (lf 12249124497688531337228) (lf 8043744299713359953998) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 128108608659625) (lf 7969660049559096819724) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 1008919572671741980) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 8855473106447699329120) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735087) (lf 91268994875406) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 138547391594524) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399019) (lf 1008926169741606956) (lf 34638710399019) (lf 34638710399019)) (node (lf 794713) (lf 9932922900) (lf 794713) (lf 794713)) (node (lf 17114783975) (lf 107762072190996) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537319477275) (lf 1135009369739460666) (lf 33537319477275) (lf 33537319477275)) (node (lf 56630151012419) (lf 8486421110491804434490) (lf 56630151012419) (lf 56630151012419)) (node (lf 1585320401054597152) (lf 936845486160740400) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178765) (lf 91270471270436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3391829) (lf 7674737355146901635140) (lf 1597579)) (node (lf 7046766629) (lf 1135039056419192944) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 9298167932724164952142) (lf 1695823) (lf 1695823)) (node (lf 909411) (lf 8560009903114404757516) (lf 909411) (lf 909411))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 1080983764853276700) (lf 11879702697) (lf 11879702697)) (node (lf 6107619411) (lf 1022395190134030348) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 118756785979406) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777027746147745798) (lf 125351036813319) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094124077) (lf 1135039055815114796) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388194831515674) (lf 1022413882771505178) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007707) (lf 7969714098252183502870) (lf 1007707) (lf 1007707))) (node (node (lf 14966595727) (lf 963883579015348302) (lf 14966595727) (lf 14966595727)) (node (lf 8486466157489772093574) (lf 8855401027962940342330) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 1022435875286089788) (lf 827491) (lf 827491)) (node (lf 3195163) (lf 990899681167441956) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3318163) (lf 118761215164496) (lf 319495)) (node (lf 3154485291) (lf 837765192095219740) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297862) (lf 8412724221582542372950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958059) (lf 936825693676224524) (lf 1958059) (lf 1958059))) (node (node (lf 13892968591) (lf 95660598853637) (lf 13892968591) (lf 13892968591)) (node (lf 12550824083) (lf 1144046255204073500) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1044959917515800588) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 6789122476433113088020) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 981880385204600878) (lf 3825410069) (lf 3825410069)) (node (lf 12685090977) (lf 9371864819434403758126) (lf 12685090977) (lf 12685090977)) (node (lf 1135030266232520908) (lf 1022431475360464928) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104127525053) (lf 8560117997202043240474) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1297089471455658008) (lf 1035945571099918422) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15638012103) (lf 9371972912422530613306) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229124) (lf 15235334214) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260711) (lf 11140579366) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253509) (lf 3457383) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 1026922976333217820) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192777) (lf 8855446081551400173658) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315497005) (lf 7969660050658608447502) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940559) (lf 119852807454727) (lf 14026940559) (lf 14026940559)) (node (lf 12416508055) (lf 981896874993221676) (lf 12416508055) (lf 12416508055)) (node (lf 122609976631495) (lf 16845488142) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 990888684977258516) (lf 2056419) (lf 2056419))) (node (node (lf 50029725442059) (lf 963872583899070522) (lf 50029725442059) (lf 50029725442059)) (node (lf 1613893) (lf 8855419035764380090414) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 1022435873675477028) (lf 122610245099727) (lf 122610245099727)) (node (lf 1148555360443678942) (lf 7969840204539308245024) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013838499) (lf 1080983766262743130) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 8855401037858544992332) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394278) (lf 15235530972) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 14765391920) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 118759872987196) (lf 286739)) (node (lf 11745419427) (lf 1144039658604183652) (lf 11745419427) (lf 11745419427)) (node (lf 121510062301381) (lf 8855401038958056620110) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388457) (lf 81373255860236) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 3539315) (lf 11476787339) (lf 11476787339)) (node (lf 792729753094504590) (lf 1135020364117164060) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 132506252353737) (lf 9372026976508780085344) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 96766553096206) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 139646903238684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 1144034160575987756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509769) (lf 1022407285433204758) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023655) (lf 990906277163565076) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 1008918473160097797) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 7896134307331279798330) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 124809469362224) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211535) (lf 7674638258362913259556) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 1044956072983199812) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 95660598984732) (lf 11342766245) (lf 11342766245)) (node (lf 100949364581849158054887438) (lf 8855473096552094679118) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811083) (lf 999889286625263628) (lf 811083) (lf 811083))) (node (node (lf 112159649513604) (lf 3539325) (lf 112159649513604) (lf 112159649513604)) (node (lf 132503030849681) (lf 1035951066443415580) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 1022401787203895308) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488242360368) (lf 127552879132686) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253527) (lf 131950321729580) (lf 1253527) (lf 1253527)) (node (lf 68723570860077) (lf 7896044228741662457902) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733373595) (lf 1022425977399590938) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056411) (lf 103364159832086) (lf 2056411) (lf 2056411))) (node (node (lf 14966513807) (lf 1080977169192976462) (lf 14966513807) (lf 14966513807)) (node (lf 5436416071) (lf 8412697184591615311930) (lf 5436416071) (lf 5436416071)) (node (lf 1876195) (lf 12617277500) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 114360215797796) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1368199) (lf 3473761) (lf 127557308317776) (lf 1368199)) (node (lf 3959775267) (lf 981880382318559260) (lf 3959775267) (lf 3959775267)) (node (lf 8781650092566125265038) (lf 9371954913417183887446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1663147) (lf 8560172032700990390284) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 102258473926661) (lf 2214731791) (lf 2214731791)) (node (lf 4094058517) (lf 1144009971319816236) (lf 4094058517) (lf 4094058517)) (node (lf 12618104419557713788950) (lf 1022401787338113038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 811059) (lf 990879888884105236) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1035923578652311557) (lf 5973155865) (lf 5973155865)) (node (lf 12617973936) (lf 9298086850338686091310) (lf 12617973936) (lf 12617973936)) (node (lf 138553297944780) (lf 122056528912416) (lf 138553297944780) (lf 138553297944780)) (node (lf 1139548160517701820) (lf 114359544709146) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1319065) (lf 1135024762768031830) (lf 1319065) (lf 1319065)) (node (lf 14564335817) (lf 9298239979323086733370) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 124809469624400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 7674674293757002055728) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3457387) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 1144016568389681180) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461298487312) (lf 8855464095949909688410) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16980484325) (lf 82472901722126) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 123151744991239) (lf 11879587985) (lf 11879587985)) (node (lf 101167016493206) (lf 963883575726948396) (lf 101167016493206) (lf 101167016493206)) (node (lf 9076798002144061571270) (lf 1022413882368851988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 101165002326036) (lf 1859763) (lf 1859763))) (node (node (lf 10404224881745549475850) (lf 1008908577555300359) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 6778593349) (lf 9298167915131978907694) (lf 6778593349) (lf 6778593349)) (node (lf 14967070927) (lf 15235055652) (lf 14967070927) (lf 14967070927)) (node (lf 3260675) (lf 103364830920736) (lf 3260675) (lf 3260675))) (node (node (lf 6778331173) (lf 1144034161180262490) (lf 6778331173) (lf 6778331173)) (node (lf 14698504387) (lf 8855419052257054507084) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 1859806) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506491) (lf 103366441533496) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3408207) (lf 122059078811710) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1080990363466727526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960629957) (lf 8412697195586731589710) (lf 130306960629957) (lf 130306960629957)) (node (lf 1049465172316979368) (lf 990876589812301836) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071953480082833550) (lf 1026938369496236060) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8855378520966094717072) (lf 9371981942711529554020) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911023) (lf 103363622961166) (lf 16040911023) (lf 16040911023))) (node (node (lf 204821) (lf 102263507337260) (lf 204821) (lf 204821)) (node (lf 103916399648923) (lf 1144037459110920236) (lf 103916399648923) (lf 103916399648923)) (node (lf 123159866687640) (lf 1022431474689376278) (lf 123159866687640) (lf 123159866687640)) (node (lf 7047159865) (lf 8560262109091584475156) (lf 7047159865) (lf 7047159865))) (node (node (lf 10478020867438799962132) (lf 1035940073407561804) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127008023060679) (lf 8486430117691059191866) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890896033) (lf 1022425979412856888) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326223) (lf 8560118002699601379364) (lf 3326223) (lf 3326223)))) (node (node (node (lf 303109) (lf 3473751) (lf 7969930297422576746566) (lf 303109)) (node (lf 11879653541) (lf 117653515894812) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 9372026966613175435342) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958125) (lf 96766418878476) (lf 1958125) (lf 1958125))) (node (node (lf 9961593089371192508422) (lf 3441023) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 1035953265466703900) (lf 1466419) (lf 1466419)) (node (lf 5973368901) (lf 1022418279878557708) (lf 5973368901) (lf 5973368901)) (node (lf 132507057660081) (lf 990874391325884436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429642899) (lf 139646432804871) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 8855274920576303972398) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 15234973722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711436586065690684) (lf 14765178902) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 122056529363086) (lf 1144027563976278094) (lf 122056529363086) (lf 122056529363086)) (node (lf 5973286981) (lf 9371927876426256826426) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 118753900298302) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 14899511332) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335889) (lf 3391845) (lf 1818844) (lf 335889)) (node (lf 11745452171) (lf 1080959575597105180) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 8855473100950141190230) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389533805) (lf 114358605185036) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473613) (lf 112159112134684) (lf 3288473613) (lf 3288473613)) (node (lf 3825508373) (lf 1008908577555300396) (lf 3825508373) (lf 3825508373)) (node (lf 122610110882003) (lf 1022420479036063758) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056437) (lf 6936714443421567451156) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 1144009971319816197) (lf 12416393365) (lf 12416393365)) (node (lf 103366442483872) (lf 8412679163596036030510) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202833862875) (lf 1022408385884373028) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093884496544902529086) (lf 990882088712699936) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1843361) (lf 1144031962022789206) (lf 1843361) (lf 1843361)) (node (lf 5302231115) (lf 8043708269816829296716) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798918) (lf 124809335472216) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457327) (lf 8560136023695180660784) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646761) (lf 3375473) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 1008918473160097820) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595533) (lf 9298194960918998990938) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 7969714093854136991758) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 126450682527749) (lf 1204243) (lf 1204243)) (node (lf 135252279607446) (lf 1144027563506122796) (lf 135252279607446) (lf 135252279607446)) (node (lf 9076798002144061472918) (lf 1022425976996937748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16913440996) (lf 8560136008302017871892) (lf 16913440996) (lf 16913440996))) (node (node (lf 12550627467) (lf 1035930177802911802) (lf 12550627467) (lf 12550627467)) (node (lf 125907840311491) (lf 9371981913024715604014) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587351) (lf 1022425978204897318) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 108862389141536) (lf 3514795) (lf 3514795))) (node (node (lf 1026913085091496068) (lf 1080987064797626464) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 8855446073854818779212) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047274537) (lf 7674485122781442850828) (lf 7047274537) (lf 7047274537)) (node (lf 3309887) (lf 114361557975096) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 14899970110) (lf 1335431)) (node (lf 3825541159) (lf 1144040757645852677) (lf 3825541159) (lf 3825541159)) (node (lf 8707800064226900869260) (lf 9371927887421373104206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 6936696424625011425292) (lf 893027) (lf 893027))) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 62125695672361) (lf 1144031961552699420) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 9298240003512342544486) (lf 1728595) (lf 1728595)) (node (lf 9372026984762097385646) (lf 8560172033800502018062) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10000416900) (lf 119855693643820) (lf 10000416900) (lf 10000416900)) (node (lf 1126003273486385306) (lf 1144039658134208556) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1794139) (lf 1044959918186889238) (lf 1794139) (lf 1794139)) (node (lf 1693418338057388088) (lf 14765162516) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10805797007) (lf 1144026464464650316) (lf 10805797007) (lf 10805797007)) (node (lf 127008023109831) (lf 8043744288718243676218) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714764448) (lf 15235219512) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277079) (lf 103365099356196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3440987) (lf 14765572166) (lf 1351813)) (node (lf 15637815465) (lf 126450682658844) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945487) (lf 8486484176279750525014) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941675) (lf 990895281510252556) (lf 1941675) (lf 1941675))) (node (node (lf 13892722831) (lf 95666437472263) (lf 13892722831) (lf 13892722831)) (node (lf 1532083) (lf 1080990361923141660) (lf 1532083) (lf 1532083)) (node (lf 186922882973716) (lf 972854491970469900) (lf 186922882973716) (lf 186922882973716)) (node (lf 8892402629997261095088) (lf 6936669407425293664276) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797335) (lf 927837189810274350) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705583) (lf 7896125293534955274286) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890977997) (lf 1022418281220735008) (lf 123709890977997) (lf 123709890977997)) (node (lf 208915598770236) (lf 999887088541499418) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 53328528777241) (lf 1008923970718318599) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047159881) (lf 9298167921729048674362) (lf 7047159881) (lf 7047159881)) (node (lf 13134550210374361710628) (lf 1022431477910601798) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359011) (lf 8560081975002093977638) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1253511) (lf 3539301) (lf 1253511) (lf 1253511)) (node (lf 26941055131661) (lf 927843783054671900) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 9372026971011221946454) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315693645) (lf 14765096972) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436219409) (lf 117656670355484) (lf 5436219409) (lf 5436219409)) (node (lf 1387141673934684180) (lf 1135009369000722476) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 122610110881943) (lf 1022435872199081998) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056439) (lf 8560027921910960783380) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 918836587625283642) (lf 14564139161) (lf 14564139161)) (node (lf 14161584323) (lf 9371909855430677545006) (lf 14161584323) (lf 14161584323)) (node (lf 15101321431) (lf 1022424878559035428) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678942) (lf 96767761055776) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2886000675) (lf 1008926172358901850) (lf 2886000675) (lf 2886000675)) (node (lf 6107521035) (lf 8043744298613848326220) (lf 6107521035) (lf 6107521035)) (node (lf 128108608413863) (lf 1044959922616074328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 108863462883376) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 1812045835) (lf 1812045835)) (node (lf 34637770743823) (lf 1135019264605519900) (lf 34637770743823) (lf 34637770743823)) (node (lf 132506252353743) (lf 9372081016405773746266) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523735143) (lf 90169483231246) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 131948911755269) (lf 10134659219) (lf 10134659219)) (node (lf 466969) (lf 1035945568885194796) (lf 466969) (lf 466969)) (node (lf 729175) (lf 120956211978260) (lf 729175) (lf 729175)) (node (lf 974935) (lf 9932619796) (lf 974935) (lf 974935))) (node (node (lf 120409073868939) (lf 1080966174076698682) (lf 120409073868939) (lf 120409073868939)) (node (lf 1026932878448541828) (lf 7600977394952135344186) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332287299617) (lf 15235072038) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 122060555943968) (lf 3227913) (lf 3227913))) (node (node (lf 10846892702916925472774) (lf 1144037459580928096) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12249124497688531386436) (lf 9298194953222417596492) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584161865) (lf 5903624713299868942348) (lf 7584161865) (lf 7584161865)) (node (lf 3162439) (lf 14899675192) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 108864268189756) (lf 90119)) (node (lf 11745435815) (lf 1080989263820882020) (lf 11745435815) (lf 11745435815)) (node (lf 121510062301387) (lf 8265105228598277226574) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789404873) (lf 990873291277369356) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 1026933971449659420) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353741) (lf 9298194964217533874272) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449731119) (lf 7674638246268285353998) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 138546786828295) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 1026940568519524396) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288921) (lf 15234924564) (lf 6510288921) (lf 6510288921)) (node (lf 17114783959) (lf 990900779605344276) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944730714125) (lf 1144016568860000314) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 8855355991966666555450) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025212121) (lf 1022431476434206768) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 6789194542823244169252) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3424597) (lf 8560181070686570725444) (lf 1335443)) (node (lf 3825606697) (lf 1135039055815114759) (lf 3825606697) (lf 3825606697)) (node (lf 44535523139655) (lf 9371954909019137376334) (lf 44535523139655) (lf 44535523139655)) (node (lf 1007727) (lf 87970325725196) (lf 1007727) (lf 1007727))) (node (node (lf 81000834017453136398098436) (lf 3441021) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132503030849705) (lf 1135026961187029020) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107586627) (lf 666609717308719116) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 122060555796494) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1252047977019793414) (lf 125353386082348) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4094124061) (lf 1144046255204073516) (lf 4094124061) (lf 4094124061)) (node (lf 122610379350227) (lf 1022418280818081818) (lf 122610379350227) (lf 122610379350227)) (node (lf 1007675) (lf 90170020102166) (lf 1007675) (lf 1007675))) (node (node (lf 10403111055) (lf 1026933973664432206) (lf 10403111055) (lf 10403111055)) (node (lf 8486466157489704943750) (lf 9298122885732774887482) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 120958896332860) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 107763145932836) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3375457) (lf 122060556337232) (lf 581639)) (node (lf 3020251171) (lf 918829986595848220) (lf 3020251171) (lf 3020251171)) (node (lf 8191291231262545068174) (lf 8486511197877514797142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859787) (lf 9395748876) (lf 1859787) (lf 1859787))) (node (node (lf 7600842263877932630150) (lf 95666437472284) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825623077) (lf 1144052852273938460) (lf 3825623077) (lf 3825623077)) (node (lf 48934106587207) (lf 9396051980) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 6936696429023057936404) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 981880385338818606) (lf 5972893717) (lf 5972893717)) (node (lf 12685025441) (lf 7896134300734210031662) (lf 12685025441) (lf 12685025441)) (node (lf 123160135155916) (lf 972865487086747680) (lf 123160135155916) (lf 123160135155916)) (node (lf 1139548161054703836) (lf 7969840201240773361690) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297089471455658000) (lf 1080981567239487574) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14027399365) (lf 8855473085556978401338) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229092) (lf 1022435876628267088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309863) (lf 8560172046994641551398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3359083) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 1035930175722176540) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901350691461298487368) (lf 9298167939321234718810) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175177957) (lf 8559955861018387841038) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 119855827861532) (lf 10805715085) (lf 10805715085)) (node (lf 16577405079) (lf 1026932871938015276) (lf 16577405079) (lf 16577405079)) (node (lf 118211661586583) (lf 1022401787740766228) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 96766955749396) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 981886982274367546) (lf 50031738724379) (lf 50031738724379)) (node (lf 5167947843) (lf 9298140893534214635566) (lf 5167947843) (lf 5167947843)) (node (lf 140202699612375) (lf 124809335046180) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 990895282852429856) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 1135026961791287386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198019) (lf 9298122895628379537484) (lf 13893198019) (lf 13893198019)) (node (lf 9076843046387410583718) (lf 1802339) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 14899609648) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 14765490236) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1144039658738401380) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 9298122896727891165262) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080992019110461640) (lf 82472767504396) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 1071953480082866342) (lf 1144027563506122780) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 132506252353681) (lf 9372081019704308629600) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 8560117990604973473806) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946329107) (lf 139646432673799) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550600218) (lf 1026943867054456876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509721) (lf 1022408384944848918) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023639) (lf 114359142055956) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477269) (lf 1008918473160097799) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768159698950) (lf 8043708259921224646714) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179297) (lf 1044959919931719728) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244303) (lf 8560081973902582349860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3359063) (lf 14765555780) (lf 1089541)) (node (lf 11879653543) (lf 102258474057756) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551566) (lf 9298194954321929224270) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811051) (lf 90169349013516) (lf 811051) (lf 811051))) (node (node (lf 112159850864772) (lf 3359103) (lf 112159850864772) (lf 112159850864772)) (node (lf 16174686377) (lf 1080987063388209180) (lf 16174686377) (lf 16174686377)) (node (lf 14698569923) (lf 1022405085738827788) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 5903633724897170210836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429659287) (lf 138547391594540) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 8043618181331607306286) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245066907) (lf 1022431474957811738) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056379) (lf 990906277297782806) (lf 2056379) (lf 2056379))) (node (node (lf 87971266216078) (lf 1135020364117164037) (lf 87971266216078) (lf 87971266216078)) (node (lf 5973286983) (lf 8486484160886587736122) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 15235252284) (lf 1892579) (lf 1892579)) (node (lf 3440925) (lf 118758262374436) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3490145) (lf 14765719640) (lf 1630343)) (node (lf 3959775243) (lf 1008901980485435420) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092016033906830) (lf 8486529212276024311894) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023323630321834) (lf 107761535320076) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473615) (lf 102263507337244) (lf 3288473615) (lf 3288473615)) (node (lf 3422855189) (lf 927843783054671916) (lf 3422855189) (lf 3422855189)) (node (lf 103367511405016791359471638) (lf 1022405085873045518) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 679987) (lf 999887088138846228) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 1035923580733145134) (lf 12416393367) (lf 12416393367)) (node (lf 12617973920) (lf 9371873826633658515502) (lf 12617973920) (lf 12617973920)) (node (lf 138553499295948) (lf 1044959918857977888) (lf 138553499295948) (lf 138553499295948)) (node (lf 9335178535360133824700) (lf 118757591285786) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15100813465) (lf 1135024762163740679) (lf 15100813465) (lf 15100813465)) (node (lf 15638077641) (lf 9372026955618059157562) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 1044959922079203408) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 8560118009296671146032) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3506539) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 927853678659469340) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 9298185953719744233562) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906676941) (lf 84671925010446) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 123154362794012) (lf 14027071633) (lf 14027071633)) (node (lf 135252279705766) (lf 981897974504865836) (lf 135252279705766) (lf 135252279705766)) (node (lf 8191327264458147414166) (lf 1022418280415428628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 7969840197942238478356) (lf 1728691) (lf 1728691))) (node (node (lf 10404368996933625331722) (lf 1008908580172857402) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 6778626117) (lf 9298185929530488422446) (lf 6778626117) (lf 6778626117)) (node (lf 17114587355) (lf 1022413883576811558) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 122056528609312) (lf 3416479) (lf 3416479))) (node (node (lf 6778363941) (lf 1026943869269082208) (lf 6778363941) (lf 6778363941)) (node (lf 14698504331) (lf 9298140910026889052236) (lf 14698504331) (lf 14698504331)) (node (lf 7047274597) (lf 15571116136) (lf 7047274597) (lf 7047274597)) (node (lf 3522875) (lf 12348538936) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 120960238354494) (lf 1597573)) (node (lf 1384489) (lf 1135033558256893957) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 8486484171881704013902) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110232232) (lf 999883789067042828) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 1071952929991475342) (lf 1035945568885194780) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8855446076609906966672) (lf 9298240002412830916708) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 1044913185855356942) (lf 17114718415) (lf 17114718415))) (node (node (lf 237589) (lf 112159112134700) (lf 237589) (lf 237589)) (node (lf 103916399583387) (lf 1035953265466703916) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311374549144) (lf 1022435872735952918) (lf 119311374549144) (lf 119311374549144)) (node (lf 206716105719896) (lf 118757188632596) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 10478020865789331144716) (lf 1080976069681348684) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 118211393151171) (lf 8855364999165921312826) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709622460577) (lf 1022431476971077688) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 101166076067876) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3490135) (lf 8560226107782356140102) (lf 565253)) (node (lf 12416524453) (lf 119852807585820) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945543) (lf 9372081009808703979598) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941731) (lf 8560117989505461846028) (lf 1941731) (lf 1941731))) (node (node (lf 9961593105863934074886) (lf 3473791) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 483379) (lf 1080989262411497500) (lf 483379) (lf 483379)) (node (lf 5570600981) (lf 846753702403866636) (lf 5570600981) (lf 5570600981)) (node (lf 132506789224625) (lf 999881590580625428) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1761431) (lf 837765197128482862) (lf 1761431) (lf 1761431)) (node (lf 68723570745373) (lf 9297996778346138517550) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956933029609626) (lf 1022407286104293408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 208915598884924) (lf 127553416003606) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 122056529330318) (lf 981902375437156438) (lf 122056529330318) (lf 122056529330318)) (node (lf 7047028805) (lf 8412724206189379584058) (lf 7047028805) (lf 7047028805)) (node (lf 57731139018789) (lf 811070) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 127554355527716) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3424613) (lf 15571058792) (lf 598033)) (node (lf 12550758563) (lf 1135002771930857500) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412361) (lf 9298194958719975735382) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194637) (lf 990910674673270796) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 112159246352412) (lf 5435957261) (lf 5435957261)) (node (lf 4093943829) (lf 1026922976333217836) (lf 4093943829) (lf 4093943829)) (node (lf 119311441748167) (lf 1022425976594284558) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 7969732111551181389844) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 1144009971790233646) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 8486466139891008454702) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 1022413883442593828) (lf 15101321435) (lf 15101321435)) (node (lf 1720444884832141374) (lf 999889287967440928) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 15100813465) (lf 1144031961552699399) (lf 15100813465) (lf 15100813465)) (node (lf 6107537483) (lf 8412643151291691417676) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798886) (lf 122060287008856) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178801) (lf 103365904662576) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7379454317793767374980) (lf 3408241) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1026932871938015260) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858316945) (lf 9371981937213971415130) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523751535) (lf 87970459942926) (lf 8523751535) (lf 8523751535))) (node (node (lf 1543675923) (lf 126452763508764) (lf 1543675923) (lf 1543675923)) (node (lf 135251876954262) (lf 981902372551442476) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076798001593970114710) (lf 1022431474555158548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 103364025614356) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 1035930175722176519) (lf 14698111115) (lf 14698111115)) (node (lf 918844288368394372) (lf 9298239972726016966702) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114587343) (lf 1022431475763118118) (lf 17114587343) (lf 17114587343)) (node (lf 3383707) (lf 990906277968871456) (lf 3383707) (lf 3383707))) (node (node (lf 125355399856260) (lf 1080987063388209159) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 9371954907919625748556) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161893) (lf 7969633027961332547596) (lf 7584161893) (lf 7584161893)) (node (lf 3350935) (lf 118759604551736) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3260753) (lf 1802302) (lf 1597575)) (node (lf 7046766631) (lf 1144040758115811430) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132620) (lf 8412724217184495861838) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007725) (lf 7674566187574735667212) (lf 1007725) (lf 1007725))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672337) (lf 1008926169741606940) (lf 62125695672337) (lf 62125695672337)) (node (lf 712787) (lf 9372026979807314968678) (lf 712787) (lf 712787)) (node (lf 1974385) (lf 107761669537806) (lf 1974385) (lf 1974385))) (node (node (lf 10201768068) (lf 123154228576300) (lf 10201768068) (lf 10201768068)) (node (lf 9224218816401005428890) (lf 1080990361923141676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558312547387064394) (lf 15234940950) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 206715166064696) (lf 14899380244) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 14966595739) (lf 1144026463994478599) (lf 14966595739) (lf 14966595739)) (node (lf 7896134315035445444742) (lf 8265105217603160948794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714698912) (lf 1022425979681292348) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293463) (lf 936838887815757860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3473755) (lf 14899789894) (lf 1613957)) (node (lf 15637881001) (lf 131948911886364) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 8855419057754612645974) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958115) (lf 999902480764993548) (lf 1958115) (lf 1958115))) (node (node (lf 11745222795) (lf 138547391594503) (lf 11745222795) (lf 11745222795)) (node (lf 1466531) (lf 1135033558256893980) (lf 1466531) (lf 1466531)) (node (lf 1531272257321074708) (lf 1022435872064864268) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1085498367919390896) (lf 990876590349172756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825410071) (lf 963865986695086126) (lf 3825410071) (lf 3825410071)) (node (lf 174826577149998) (lf 8043699246124900122670) (lf 174826577149998) (lf 174826577149998)) (node (lf 139103322218715) (lf 846764697520144416) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 87971265249306) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53328528777233) (lf 1026938371710943318) (lf 53328528777233) (lf 53328528777233)) (node (lf 13490512069) (lf 9371954898024021098554) (lf 13490512069) (lf 13490512069)) (node (lf 13134568224772871192612) (lf 1022435875957178438) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162407) (lf 96768163708966) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3359079) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 963872580610506780) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 9372081014206750490710) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315693613) (lf 14899314700) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 117656804573212) (lf 9731956877) (lf 9731956877)) (node (lf 1387141674337337364) (lf 1144016568389681196) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 135804250415303) (lf 124809334865934) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 90169885884436) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 927843783054671877) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624729795) (lf 8265123225404600696878) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862863) (lf 1022425978070679588) (lf 140202833862863) (lf 140202833862863)) (node (lf 140204511772910) (lf 990893083829141536) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 87650737709102135901454371) (lf 1026940570734198874) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13893214411) (lf 8265105227498765598796) (lf 13893214411) (lf 13893214411)) (node (lf 131407143297191) (lf 14496325720) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473717) (lf 990906279042613296) (lf 3473717) (lf 3473717)))) (node (node (node (lf 5033271307) (lf 3506545) (lf 5033271307) (lf 5033271307)) (node (lf 34637770711055) (lf 1144026463994478620) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573265) (lf 8486529217773582450784) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449927759) (lf 7674593210272011567118) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 131950321729564) (lf 10403094675) (lf 10403094675)) (node (lf 1515689) (lf 1080981565829988396) (lf 1515689) (lf 1515689)) (node (lf 6510288983) (lf 122055723606036) (lf 6510288983) (lf 6510288983)) (node (lf 8523800679) (lf 7969876226739257507860) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983751221386) (lf 1080966172666970119) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878649892996) (lf 7896125300132025040954) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 193520556769360) (lf 1022418282294476848) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260681) (lf 14765260832) (lf 3260681) (lf 3260681))) (node (node (lf 88859811084653856798556166) (lf 1144037459715145824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12248998395249496195084) (lf 9371981929517390020684) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584161833) (lf 6051198665889813790732) (lf 7584161833) (lf 7584161833)) (node (lf 3227975) (lf 127555697705016) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3391821) (lf 114361826410556) (lf 155659)) (node (lf 127005338443943) (lf 1080989263955099748) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082829) (lf 8412679181188222074958) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 999880490532110348) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 1035941170838618140) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085556881) (lf 9371981940512506298464) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 999895883829346318) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 138547525812252) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 1080983764853276716) (lf 34638576115755) (lf 34638576115755)) (node (lf 729161) (lf 1022401787874983958) (lf 729161) (lf 729161)) (node (lf 2089207) (lf 108861583835156) (lf 2089207) (lf 2089207))) (node (node (lf 33537051025429) (lf 963882479369502796) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 9298077849736501100602) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212113) (lf 936845487771353136) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244301) (lf 6936768495413189017636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3473749) (lf 8560226106682844512324) (lf 1597587)) (node (lf 7046832169) (lf 1144046255673950320) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 9298185947122674466894) (lf 44535523106831) (lf 44535523106831)) (node (lf 909387) (lf 6936714439023520940044) (lf 909387) (lf 909387))) (node (node (lf 79174300680324) (lf 3473789) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879702673) (lf 1144034160575987740) (lf 11879702673) (lf 11879702673)) (node (lf 14698602707) (lf 1022398488668962828) (lf 14698602707) (lf 14698602707)) (node (lf 111225344864161882050265136) (lf 14765113358) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1252047976952643590) (lf 126450682658821) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8389107771) (lf 1144052852273938476) (lf 8389107771) (lf 8389107771)) (node (lf 122610379350171) (lf 846761398985261082) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072827) (lf 96767089967126) (lf 2072827) (lf 2072827))) (node (node (lf 14966546583) (lf 1035941170838618117) (lf 14966546583) (lf 14966546583)) (node (lf 1646665) (lf 9371909862027747311674) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 124809469460540) (lf 811075) (lf 811075)) (node (lf 3277083) (lf 990900780679086116) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1171591) (lf 3408225) (lf 14765654096) (lf 1171591)) (node (lf 3959791659) (lf 927837185984806940) (lf 3959791659) (lf 3959791659)) (node (lf 8781587041621250719886) (lf 8855446079352376918102) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859755) (lf 990899679556829196) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 95660598853639) (lf 1187857) (lf 1187857)) (node (lf 3825623061) (lf 963865983540641836) (lf 3825623061) (lf 3825623061)) (node (lf 48934106488855) (lf 15234859020) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 7674566191972782178324) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 1008901983103090734) (lf 3825475609) (lf 3825475609)) (node (lf 12416589985) (lf 8043708253324154880046) (lf 12416589985) (lf 12416589985)) (node (lf 138553499295962) (lf 1022435873407041568) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548161054703804) (lf 990895282449776666) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297089471455625232) (lf 1080981567373705302) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270277) (lf 9298194943326812946490) (lf 14564270277) (lf 14564270277)) (node (lf 8707908163813707907236) (lf 120960238510160) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375405) (lf 118758396592166) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3391851) (lf 1646725) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 1080966172666970140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 101553310987325458780586000) (lf 9371954915616207143002) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980517101) (lf 81373390077966) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456909) (lf 123151744991237) (lf 11879456909) (lf 11879456909)) (node (lf 12013854871) (lf 1080976068271767596) (lf 12013854871) (lf 12013854871)) (node (lf 122609976533143) (lf 1022405086275698708) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 990893083023835156) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707987) (lf 1008908577555300357) (lf 50031738707987) (lf 50031738707987)) (node (lf 6778560579) (lf 9371927869829187059758) (lf 6778560579) (lf 6778560579)) (node (lf 14967070935) (lf 1044959919126413348) (lf 14967070935) (lf 14967070935)) (node (lf 3195139) (lf 999902482107170848) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 1135026961925505114) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 9371909871923351961676) (lf 14698537163) (lf 14698537163)) (node (lf 9076870067985174806694) (lf 1859804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 127555160834096) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 14899707964) (lf 1138821)) (node (lf 15503515811) (lf 1080990361923141637) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301325) (lf 9371909873022863589454) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110461608) (lf 5903651734897633214476) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476885643) (lf 3375481) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 981902372551442460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609906966728) (lf 8855473108646722584676) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718439) (lf 101164599672846) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946361877) (lf 139647037456412) (lf 1946361877) (lf 1946361877)) (node (lf 94905178115550791936065562) (lf 1080987063388209196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123159866687688) (lf 1022418280549646358) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986815033) (lf 990910675210141716) (lf 7986815033) (lf 7986815033))) (node (node (lf 33537319477261) (lf 1026932874152804428) (lf 33537319477261) (lf 33537319477261)) (node (lf 118211393167559) (lf 8265069188806141919290) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890961617) (lf 11811971120) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260687) (lf 96768029491236) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3408215) (lf 14899773508) (lf 106501)) (node (lf 12416524455) (lf 112155286667292) (lf 12416524455) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 9371981930616901648462) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 614443) (lf 7674638245168773726220) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 1135030259721961500) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 1022407284762116108) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 6789077440436839301140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237139) (lf 139646432804869) (lf 1237139) (lf 1237139)) (node (lf 4094009373) (lf 8264979110216524578862) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 1022435873004388378) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072701) (lf 114359276273686) (lf 2072701) (lf 2072701))) (node (node (lf 999887088542466190) (lf 1135020364721520718) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047028807) (lf 8855419042361449857082) (lf 7047028807) (lf 7047028807)) (node (lf 1859779) (lf 16845865020) (lf 1859779) (lf 1859779)) (node (lf 3490077) (lf 1044956070835716132) (lf 3490077) (lf 3490077)))) (node (node (node (lf 139271) (lf 3514795) (lf 14899937368) (lf 139271)) (node (lf 11745452195) (lf 1026916379263352860) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 8855464093750886432854) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 108861046964236) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 102258473926663) (lf 5435957263) (lf 5435957263)) (node (lf 4094107685) (lf 963872580610506796) (lf 4094107685) (lf 4094107685)) (node (lf 12618104419557713690646) (lf 1022407284896333838) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13651140118577370775602) (lf 8560009907512451268628) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14563877015) (lf 1080959577006932014) (lf 14563877015) (lf 14563877015)) (node (lf 12617908384) (lf 8043744282121173909550) (lf 12617908384) (lf 12617908384)) (node (lf 123710025195735) (lf 10738229280) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089087) (lf 14765211674) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 1135024762902249558) (lf 1319057) (lf 1319057)) (node (lf 15638143177) (lf 9372080998813587701818) (lf 15638143177) (lf 15638143177)) (node (lf 65427989127207) (lf 15235416144) (lf 65427989127207) (lf 65427989127207)) (node (lf 3506477) (lf 101166881374256) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1384601) (lf 3539307) (lf 1384601) (lf 1384601)) (node (lf 26941189349415) (lf 963882476215304220) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901350691461164236816) (lf 9371972930014716657754) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484301) (lf 6493974567954688507918) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027202705) (lf 125353251864604) (lf 14027202705) (lf 14027202705)) (node (lf 135252279705750) (lf 1026933971449659436) (lf 135252279705750) (lf 135252279705750)) (node (lf 9076798002144061571222) (lf 846758100450377748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056518695862450) (lf 990895282047123476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627475) (lf 1026922978548154426) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 8855473078959908634670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699579599) (lf 1022418281623388198) (lf 140202699579599) (lf 140202699579599)) (node (lf 3449251) (lf 10737926176) (lf 3449251) (lf 3449251))) (node (node (lf 92370051022980) (lf 1035951066443415557) (lf 92370051022980) (lf 92370051022980)) (node (lf 8043708269824413548682) (lf 9371927886321861476428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584161895) (lf 5903597691702104670220) (lf 7584161895) (lf 7584161895)) (node (lf 3162431) (lf 990900782021263416) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 122060286918718) (lf 1138823)) (node (lf 2751782949) (lf 1135033558861054054) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132676) (lf 8855419053356566134862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992018976014504) (lf 84671790792716) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42334217674763) (lf 3473785) (lf 42334217674763) (lf 42334217674763)) (node (lf 1450033) (lf 1080981565829988380) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 9372026978707803340900) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718383) (lf 9529966606) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 113258623778860) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126003273486450858) (lf 1080989262411497516) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1008925627905540248) (lf 124809334931478) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 206716105719864) (lf 122060555845652) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10478020867438799912972) (lf 1135019265209892940) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127007486173379) (lf 9298086856935755857978) (lf 127007486173379) (lf 127007486173379)) (node (lf 1013431976714764496) (lf 1022435875017654328) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211543) (lf 990895283120865316) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3359067) (lf 114362497499206) (lf 1155205)) (node (lf 15637749925) (lf 123151745122332) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 8265123247394833252438) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056429) (lf 101164465455116) (lf 2056429) (lf 2056429))) (node (node (lf 96216999387275) (lf 3506559) (lf 96216999387275) (lf 96216999387275)) (node (lf 417827) (lf 1135032458745249820) (lf 417827) (lf 417827)) (node (lf 5973254165) (lf 1022425976460066828) (lf 5973254165) (lf 5973254165)) (node (lf 1085498367919587536) (lf 82473304375316) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1253401) (lf 918829990421299246) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 9371783754641110941742) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 1022408385615937568) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1711436586065690684) (lf 6936696432321592819738) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 122056126677134) (lf 981902375571374166) (lf 122056126677134) (lf 122056126677134)) (node (lf 5973352521) (lf 8486511182484352008250) (lf 5973352521) (lf 5973352521)) (node (lf 13134568226422340206660) (lf 1044942873944719428) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3244321) (lf 6789194543922755797030) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 15571075176) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1144009971319816220) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434569) (lf 9371981935014948159574) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194605) (lf 118756651761676) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 113258623778844) (lf 3288604689) (lf 3288604689)) (node (lf 1387141674337452068) (lf 1035930175722176556) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 122610110881991) (lf 936826794463068174) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 990882087907393556) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 1144009971319816199) (lf 12416458905) (lf 12416458905)) (node (lf 13356277955) (lf 8855401021365870575662) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 1022418281489170468) (lf 123710025162959) (lf 123710025162959)) (node (lf 1720444884832075838) (lf 90170691190816) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1335331) (lf 1144031962157006934) (lf 1335331) (lf 1335331)) (node (lf 6107553867) (lf 9298086866831360507980) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563297027211302) (lf 124809469689944) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 11811668016) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 1035940071326973980) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573321) (lf 9298239996915272777818) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211023) (lf 7674584203072756809742) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812111379) (lf 126450682527751) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1008923970718318636) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 972858890016981012) (lf 1777753) (lf 1777753)) (node (lf 1040503) (lf 120956211675156) (lf 1040503) (lf 1040503))) (node (node (lf 14698373275) (lf 1035930177937129530) (lf 14698373275) (lf 14698373275)) (node (lf 8412634141899923931268) (lf 9372026949020989390894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9371954918371161194702) (lf 124809335062566) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178761) (lf 114359947362336) (lf 3178761) (lf 3178761))) (node (node (lf 125355601207428) (lf 1135030260326170720) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535388872717) (lf 9371972922318135263308) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258185) (lf 78074720927756) (lf 7047258185) (lf 7047258185)) (node (lf 3547567) (lf 1044956072177893432) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3342673) (lf 1818686) (lf 1204363)) (node (lf 3288670245) (lf 1144040757645852679) (lf 3288670245) (lf 3288670245)) (node (lf 8707854107422429315212) (lf 8486511193479468286030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893003) (lf 990879888347234316) (lf 893003) (lf 893003))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 1026940568519524380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 745555) (lf 9372081023002843512934) (lf 745555) (lf 745555)) (node (lf 62129856716849) (lf 108861181181966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 125351036813317) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 1135033558256893996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558312547387064346) (lf 1022405086678351898) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1024123) (lf 127553281785876) (lf 1024123) (lf 1024123))) (node (node (lf 10805764239) (lf 963883575726948357) (lf 10805764239) (lf 10805764239)) (node (lf 8486430125394151096454) (lf 8412679170193105797178) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976446263456) (lf 1022431477239513148) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326231) (lf 122056797044772) (lf 3326231) (lf 3326231)))) (node (node (node (lf 122887) (lf 3490139) (lf 127556637229126) (lf 122887)) (node (lf 8560118009301034123428) (lf 138546786959388) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 113813078204559) (lf 9298140915524447191126) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056431) (lf 8560136003903971360780) (lf 2056431) (lf 2056431))) (node (node (lf 13892706443) (lf 8925839388) (lf 13892706443) (lf 13892706443)) (node (lf 1466515) (lf 1144040757645852700) (lf 1466515) (lf 1466515)) (node (lf 186922480205844) (lf 120955675107340) (lf 186922480205844) (lf 186922480205844)) (node (lf 1085498367650955440) (lf 999883789603913748) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972893719) (lf 963865983540641799) (lf 5972893719) (lf 5972893719)) (node (lf 174830805049402) (lf 8486421103894734667822) (lf 174830805049402) (lf 174830805049402)) (node (lf 139103053766861) (lf 1022420480244023328) (lf 139103053766861) (lf 139103053766861)) (node (lf 139104664527037) (lf 90170288537626) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1297054836503805968) (lf 1035945568885194757) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14027399367) (lf 8486529196882861523002) (lf 14027399367) (lf 14027399367)) (node (lf 128108474179749) (lf 124809469542470) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211559) (lf 8560118003799113007142) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646727) (lf 3408231) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 981886979388424220) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 8412724223781565628506) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501005) (lf 127552744914956) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715087) (lf 119852807454725) (lf 10805715087) (lf 10805715087)) (node (lf 12416606375) (lf 927853678659469356) (lf 12416606375) (lf 12416606375)) (node (lf 119311441649815) (lf 1044959917650018318) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 6936768486617095995412) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 927843783054671879) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 8412697177994545545262) (lf 14161600707) (lf 14161600707)) (node (lf 15101321423) (lf 936838889090973732) (lf 15101321423) (lf 15101321423)) (node (lf 140204511772894) (lf 8560118000500578123808) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 11208532131) (lf 1035947767908483077) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 8412679180088710447180) (lf 13758980291) (lf 13758980291)) (node (lf 135805189808295) (lf 15235481688) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506485) (lf 114361021104176) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1812062219) (lf 3539313) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 963883575726948380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595473) (lf 8855464099248444571744) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927727) (lf 999890386271125518) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 131948911755271) (lf 12013707411) (lf 12013707411)) (node (lf 1515673) (lf 1135024762163740716) (lf 1515673) (lf 1515673)) (node (lf 5973401625) (lf 124809469132820) (lf 5973401625) (lf 5973401625)) (node (lf 8523800663) (lf 990899680093700116) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 1080966174210916410) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 8043699252721969889338) (lf 1630279) (lf 1630279)) (node (lf 193520556769312) (lf 846773493613166640) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293449) (lf 14899478560) (lf 3293449) (lf 3293449))) (node (node (lf 10847144904496058220550) (lf 1035953265466703877) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386380) (lf 9372026965513663807564) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404901) (lf 6493920523659648335884) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260743) (lf 122058407657532) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548875) (lf 3440973) (lf 990910677894496316) (lf 548875)) (node (lf 15503532199) (lf 1135032459349426276) (lf 15503532199) (lf 15503532199)) (node (lf 121509793849541) (lf 8486466157483194499150) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789388489) (lf 8559955859918876213260) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403045515) (lf 3506547) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221903) (lf 1080977167783411740) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178579089) (lf 9298240000213807661152) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 8560081961807954444302) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161240211) (lf 139646432673797) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115739) (lf 1135026961187029036) (lf 34638576115739) (lf 34638576115739)) (node (lf 729113) (lf 1022405086409916438) (lf 729113) (lf 729113)) (node (lf 16577781975) (lf 7969930269934786052116) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537051025421) (lf 981896877879017548) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217785703672605851654) (lf 9371864826031473524794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212065) (lf 124809335144496) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162383) (lf 7231916400593078714404) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3490133) (lf 118760409858116) (lf 1597603)) (node (lf 7046897705) (lf 1144052852743716988) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551622) (lf 9371972923417646891086) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 909355) (lf 7231862344203410636812) (lf 909355) (lf 909355))) (node (node (lf 918813498284261508) (lf 3506557) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686383) (lf 1026943867054456860) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 1022399588180606988) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 14899331086) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118207768879251) (lf 126452763508780) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064438813) (lf 7600896323561772761134) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733439131) (lf 1022420479841370138) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089211) (lf 101165136543766) (lf 2089211) (lf 2089211))) (node (node (lf 14966546575) (lf 1035941172919189582) (lf 14966546575) (lf 14966546575)) (node (lf 4899528773) (lf 8265123232001670463546) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 1044959920737026108) (lf 811043) (lf 811043)) (node (lf 3375389) (lf 990906278237306916) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3440993) (lf 14899871824) (lf 1237127)) (node (lf 3959808043) (lf 963865983540641820) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297806) (lf 9298167937122211463254) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056395) (lf 999906878811570188) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 95666571690012) (lf 1140973581) (lf 1140973581)) (node (lf 4094058533) (lf 1026916379263352876) (lf 4094058533) (lf 4094058533)) (node (lf 12618104419557713788998) (lf 1022398488803180558) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 811091) (lf 7969714097152671875092) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 1026916381478387758) (lf 5972959257) (lf 5972959257)) (node (lf 103366442483872) (lf 8855364992568851546158) (lf 103366442483872) (lf 103366442483872)) (node (lf 1135030266232520908) (lf 124809335013408) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054572732) (lf 103364428267546) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10625756950164750401552) (lf 1135024762163740677) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012101) (lf 9371981919621785370682) (lf 15638012101) (lf 15638012101)) (node (lf 9003056068993060733092) (lf 124809335406672) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391789) (lf 127554489745446) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253521) (lf 3441003) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 1135009369000722460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901283135817486237712) (lf 8486529214475047567450) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177933) (lf 990874390923231246) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 123154228576284) (lf 14026940557) (lf 14026940557)) (node (lf 16577257623) (lf 1144026463994478636) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 1022407285298987028) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859795) (lf 8560117993903508357140) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707979) (lf 1008908580038639674) (lf 50031738707979) (lf 50031738707979)) (node (lf 5167980613) (lf 8412724199592309817390) (lf 5167980613) (lf 5167980613)) (node (lf 140202699612367) (lf 11006664740) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227907) (lf 8560136014899087638560) (lf 3227907) (lf 3227907))) (node (node (lf 3020234789) (lf 1144034161046044762) (lf 3020234789) (lf 3020234789)) (node (lf 13893197963) (lf 8486484170782192386124) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 1818723) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 990895284463042616) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 127555966140476) (lf 1204357)) (node (lf 15503581351) (lf 1080990363332509798) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323533) (lf 8265123242996786741326) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 6936669403027247153164) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624369291) (lf 3408249) (lf 13624369291) (lf 13624369291)) (node (lf 1071953480082866318) (lf 1008923970718318620) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8265082710607389065360) (lf 9298194966416557129828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 8560136005003482988558) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946361877) (lf 95666437472300) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124557991190806554) (lf 1135030259721961516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 1022425977131155478) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986683961) (lf 999917874464882708) (lf 7986683961) (lf 7986683961))) (node (node (lf 33537050976269) (lf 1035940071326973957) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007486189767) (lf 8412643141396086767674) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709890961569) (lf 15235153968) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293455) (lf 990893084097576996) (lf 3293455) (lf 3293455)))) (node (node (node (lf 172037) (lf 3424599) (lf 127556503011396) (lf 172037)) (node (lf 15637749927) (lf 113254932512796) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300615) (lf 9298239990318203011150) (lf 114912858300615) (lf 114912858300615)) (node (lf 109412288176133264657432618) (lf 8560081960708442816524) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961448974183116652550) (lf 3408255) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1080961229026295952) (lf 1144037459110920220) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 981902380672499858) (lf 1022408384273760268) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057856689) (lf 7969669061156398088212) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429642899) (lf 139646903238700) (lf 14429642899) (lf 14429642899)) (node (lf 8389107757) (lf 8486340039101441851438) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 1044959918455324698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 208915598884972) (lf 118757322850326) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 122056529363094) (lf 1135020364117164039) (lf 122056529363094) (lf 122056529363094)) (node (lf 5436416069) (lf 9298140900131284402234) (lf 5436416069) (lf 5436416069)) (node (lf 1859747) (lf 114355853721662) (lf 1859747) (lf 1859747)) (node (lf 3522845) (lf 14765293604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 204817) (lf 3375461) (lf 127557845188696) (lf 204817)) (node (lf 12550791339) (lf 1035923578652311580) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 9371972927815693402198) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194661) (lf 990906276626694156) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 102263641554972) (lf 2214731789) (lf 2214731789)) (node (lf 4094107669) (lf 981886979388424236) (lf 4094107669) (lf 4094107669)) (node (lf 12618104419007622332438) (lf 1022413881966198798) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023669) (lf 87970862596116) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 1135002772535476270) (lf 10805780629) (lf 10805780629)) (node (lf 12349472928) (lf 8265105211006091182126) (lf 12349472928) (lf 12349472928)) (node (lf 123710025195727) (lf 15235022880) (lf 123710025195727) (lf 123710025195727)) (node (lf 1720444884832141422) (lf 127553684439066) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15100813457) (lf 1144031961552699397) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 7896134317226884448332) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 120960775381080) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 7231970450385677025328) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646745) (lf 3285391) (lf 1646745) (lf 1646745)) (node (lf 26941189349391) (lf 981896874993221660) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573325) (lf 8855473103149164445786) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 7674566188674247294990) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850316) (lf 125353386082332) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107986675349635222) (lf 1135020364117164076) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076770979996205891734) (lf 1022420479438716948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 999902481301864468) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 1035930175722176517) (lf 14698111123) (lf 14698111123)) (node (lf 112713432342723) (lf 9298194936729743179822) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967038159) (lf 1022420480646676518) (lf 14967038159) (lf 14967038159)) (node (lf 3482023) (lf 107762877497376) (lf 3482023) (lf 3482023))) (node (node (lf 1026913085091496068) (lf 1080987063388209157) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 8412724216084984234060) (lf 1679437) (lf 1679437)) (node (lf 7047274569) (lf 6493893502061884063756) (lf 7047274569) (lf 7047274569)) (node (lf 3244351) (lf 990906279579484216) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 14496235582) (lf 1204359)) (node (lf 3288670247) (lf 1135033558256893959) (lf 3288670247) (lf 3288670247)) (node (lf 8117504253868195217548) (lf 9298140911126400680014) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 6493974566855176880140) (lf 909421) (lf 909421))) (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695688749) (lf 1135024762163740700) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 9372081021903331885156) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040714415) (lf 7674728318260832927758) (lf 16040714415) (lf 16040714415))) (node (node (lf 83572884127876) (lf 117656670355500) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126003273486450842) (lf 1135032458745249836) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123159866572952) (lf 124809469149206) (lf 123159866572952) (lf 123159866572952)) (node (lf 206716105588792) (lf 1044956069761974292) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 10805797015) (lf 1144026463994478597) (lf 10805797015) (lf 10805797015)) (node (lf 127008023044291) (lf 9371873833230728282170) (lf 127008023044291) (lf 127008023044291)) (node (lf 8302034753247350751392) (lf 1044959920468590648) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227927) (lf 999902482375606308) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3391835) (lf 122060556255302) (lf 1220741)) (node (lf 12416589993) (lf 125351036813340) (lf 12416589993) (lf 12416589993)) (node (lf 131406606508239) (lf 8412697199984778100822) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941707) (lf 7969840193544191967244) (lf 1941707) (lf 1941707))) (node (node (lf 11745239183) (lf 3539327) (lf 11745239183) (lf 11745239183)) (node (lf 417811) (lf 1144039658134208540) (lf 417811) (lf 417811)) (node (lf 186922882973764) (lf 1022431474018287628) (lf 186922882973764) (lf 186922882973764)) (node (lf 1085498367919587504) (lf 5903651739295679725588) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1677910037) (lf 927837189676056622) (lf 1677910037) (lf 1677910037)) (node (lf 16912982202) (lf 7600977388355065577518) (lf 16912982202) (lf 16912982202)) (node (lf 9224371956382669815962) (lf 1022413883174158368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711436586065690684) (lf 990879889286758426) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1318945) (lf 1008923970718318597) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 8855446063959214129210) (lf 7047094345) (lf 7047094345)) (node (lf 13134568226422340206628) (lf 15235317828) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3277089) (lf 999895885439959078) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3506533) (lf 1187975) (lf 1187975)) (node (lf 837765199679471754) (lf 918836583665713180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192783) (lf 9298239994716249522262) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501029) (lf 122060555780108) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436088337) (lf 113258757996572) (lf 5436088337) (lf 5436088337)) (node (lf 1387141674337452052) (lf 1080966172666970156) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 135804653084887) (lf 1022431474152505358) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007219) (lf 999889287162134548) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 918836587491065914) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 9298122879135705120814) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 1022420480512458788) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093884496544902529086) (lf 7674638256163890004000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2617548835) (lf 1008926172224684122) (lf 2617548835) (lf 2617548835)) (node (lf 6107521091) (lf 9371873843126332932172) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777063) (lf 122060287205464) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375413) (lf 107763951239216) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 1080976068271767580) (lf 25841409253391) (lf 25841409253391)) (node (lf 132505178595529) (lf 9372026973210245202010) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210991) (lf 8560027918612425900046) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812127763) (lf 126452897726492) (lf 1812127763) (lf 1812127763)) (node (lf 466985) (lf 1026938369496236076) (lf 466985) (lf 466985)) (node (lf 6510288983) (lf 1022435872601735188) (lf 6510288983) (lf 6510288983)) (node (lf 974951) (lf 122055723302932) (lf 974951) (lf 974951))) (node (node (lf 120409073868947) (lf 1080966172666970117) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026930679425286276) (lf 9372080992216517935150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1843297) (lf 1044959919260631078) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 118757993938976) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 1135030260460388448) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 8855473095452583051340) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047258153) (lf 5682263784414951669772) (lf 7047258153) (lf 7047258153)) (node (lf 3195205) (lf 14765457464) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 15570108478) (lf 1335435)) (node (lf 3825541157) (lf 1135039055815114757) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898083468) (lf 8855446074954330406990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 892971) (lf 999887087601975308) (lf 892971) (lf 892971))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795094032) (lf 1035947767908483100) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 680003) (lf 9372081028500401651824) (lf 680003) (lf 680003)) (node (lf 62129454063665) (lf 114358739402766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1252013892092182534) (lf 125353251864620) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1548349) (lf 1144040757645852716) (lf 1548349) (lf 1548349)) (node (lf 1558312547386998810) (lf 1022407285701640218) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1040507) (lf 6789122477532624715798) (lf 1040507) (lf 1040507))) (node (node (lf 14966595735) (lf 963883575726948359) (lf 14966595735) (lf 14966595735)) (node (lf 8486466154191170060422) (lf 8486466146488078221370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013430876934635680) (lf 972880880249536572) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162395) (lf 11006361636) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3539291) (lf 990910679236673616) (lf 188423)) (node (lf 1400875) (lf 139646432804892) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 9371927891819419615318) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958091) (lf 103363488743436) (lf 1958091) (lf 1958091))) (node (node (lf 113811198697611) (lf 9060057116) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824099) (lf 1135039055815114780) (lf 12550824099) (lf 12550824099)) (node (lf 186922882859028) (lf 124809469067276) (lf 186922882859028) (lf 186922882859028)) (node (lf 1085497268139327664) (lf 84672327663636) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214797333) (lf 963865986829303854) (lf 2214797333) (lf 2214797333)) (node (lf 12685090993) (lf 8855355985369596788782) (lf 12685090993) (lf 12685090993)) (node (lf 139103322218701) (lf 1022425977802244128) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104664395965) (lf 96767358402586) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625756950164750401552) (lf 1035945568885194759) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 9298185936127558189114) (lf 14564270279) (lf 14564270279)) (node (lf 134705543946405) (lf 1044959921408114758) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227943) (lf 103365233573926) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187973) (lf 3424615) (lf 1187973) (lf 1187973)) (node (lf 33538393350157) (lf 1008908577555300380) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418129) (lf 8486511200076538052698) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389500973) (lf 7674512145478718750734) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456911) (lf 119855693643804) (lf 11879456911) (lf 11879456911)) (node (lf 12416606359) (lf 963882476215304236) (lf 12416606359) (lf 12416606359)) (node (lf 135804250415255) (lf 15234875406) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 7674638249566820237332) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 963872583764852794) (lf 50029725442067) (lf 50029725442067)) (node (lf 8338874188302428700867) (lf 8486484154289517969454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114603743) (lf 1022431475628900388) (lf 17114603743) (lf 17114603743)) (node (lf 140204511707358) (lf 101165807632416) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 11476967587) (lf 1035947769988956250) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 8486466156383682871372) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394310) (lf 14496522328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522869) (lf 118759067680816) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510375) (lf 981897974504865820) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556937) (lf 9371972933313251541088) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 8560036925811680657422) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 131950455947292) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1144031961552699436) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1044959918052671508) (lf 6510288969) (lf 6510288969)) (node (lf 7986798679) (lf 8560172037099036901396) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 1135009369605242938) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630151028807) (lf 8265060181606887161914) (lf 56630151028807) (lf 56630151028807)) (node (lf 193520556703776) (lf 882802290632196144) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326217) (lf 127554087092256) (lf 3326217) (lf 3326217))) (node (node (lf 10847144907794660253702) (lf 1035953267547095140) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12249124496039062568972) (lf 9372081008709192351820) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 128108608659657) (lf 6936642381429482881036) (lf 128108608659657) (lf 128108608659657)) (node (lf 3293511) (lf 12616974396) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p38179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426a8a7c8a1106d45361f5914b87d200a28a4c3e107ba00a28a3c74f0a5b14b441b514587aa41a28a1c85f11614506361874ea27f16b42d78028a27b1cac15c831ca27712942b28536a2731bf43a75137914a202643c8808a26b14fc3368748a267195422883d101360ff2898c6a3225f227c4508872a25b419c438512b915a21c2880c773220144a633991278e3e1d42892c5a90dde19a42e14f6d9eda3be40c48e428e6b1cd444e911f8ee6447a891c0c12243093c147511f91561d3a88ec1d1069d446e385813305d9446687988aaa22f0bb488ac6eb09e5444e15c83350c79217e449885e84fb090414b827ca22322c43a7486590ca18ba887c3830ba920c64308879106142ce317883b10f221a231ec6410c7a0c523abd0b30ead44363908732a217126c26351098ca2441e38e872ea1ff18ec31890fea20b12943858565026613ca3a7c71f0e9d440e22686a0a203227439750ff8dde170a87ec51b07fa43e687c8834a1f722ac87cc8ad100543de2c781b2a1eb20d4879c8ad11391f4643c87d08ef721bc3bd4103857a1bb408182eca1e30d541ce41ef807208a40f750ef91361eca876c4a50a6143ae06781bca1d303fc07e86ec822b00dc15e8114823700dc08d505b8e12416a873c6df0dd613a2872c4d109ae1bb2871c5ab0bb6192a0f7c1dd03dd4386025835b07b60e6a86ec159079a437286fc3db0c954376024822d00e5436e07d8114a1b303ec0a88114a1af0f7c32550d5877a10cc24a50d380960f0403940a59efe1a7c7ba4003806a0292000c0070006000402a83850eea1fe644c87f888ff11fc03950d18ee6227439b50cf8d2a1d6a866c30d0d9614823b6c1eb065a1db2865c7250cd21bbc3a250c3879601ca85ec6190c3e42e636683092153220c44987e4a13303e408c476d86d6026c2d085bb10a61db4837c7c9100e420c31683fea0c7019c2875043901618bc3b8886aa06f126c80cc4f7098d3cae34b844a9d4705bc0b98028991b1294394906f0a6e0fa41ce47e3915a1f82249d06318de124c64d476f85760bec10082ea89272ae4646816f02e605d45e184930ede1f8c29385690e5215dc5088a0f1e563a8c5b64f2b86724072751c0c10d2e111c22583bd17ee3a8c03981cd054a11cc0d9828f0522152c173864505c20b941a3873f0dd93a8e10182a105212fde0e4812903651f8e2b487291422283c29784ab0052406419c8b6d01821a5c126820905251dbe55c8c8d09261ca438f8c290cfe1dbc3f18bf7089a3a8c29784a518a21bf427b90ca9d4705d45e1871f0a4e14f464c90bd113a227c3b9876b115621143a7857b0de61bf427a90a718a12fde64687e3185219fc0ba8bc302ba1c7c5fb853d19320cac85e889d0ee61f84455874f0d8a42a25fbcc29092605d45e1817302de1ca45088a0f0a5e1b7437584a5095600a41d190372032410c19c842516da3a8c10481a305e51f8e0ba8bc302ba1ca438f8525213222ac45787730ed622743f190bd193219b45fb90c30e952fde18f8b1b048a42e23b7cc290cfe15dc5fb848d089e0f4486681a50a4a42642b28f2b115622cc62887730ede210c40a857b098a109a866cbf7089e411a865c74f2193424c2bd5065915a210a296c76b115d124e2bb83df07ca14a42968bf71852113c821848d891a01ac2494c8d8e521c7c6468773101e20ac455909920ca14dc1e783df07ca2fdc614867f089e1d3c21586fd015a3144863c1330369419684c871f0932129462886fd09ee1d3c264867f0d0204746148b6d018206d2646c71f20ca2f0c44e90bd1932207c3eb90c316360c9c1598c8ca18b113c1e883fc991b044c16c81e503d632342d486690b920d8428084bea1871c7c44e90bd1932223440f87d70dde323437a850106460acc0898713097e16cc16c50bd86561cca832c71f163642f44558773113a43048328c98a1830cd483950bf8dd614da85ec7291422283c84c82b9063a1924129825520bb417429b50bb872600a285cc2b3061942de38f87e30fd21dac3b888af107a1d3c312851ea107198484150b58e3e0ce434082470eaa42ce843830aa0c7326c55c90630ee6207c859507d8b42196c83e50b38a021274858c113097142be15c90ad8e560cd43a290ab8c720c52854c30d048a2c6a831c8ab106a1c7c508849d0a361474312815d02c61d3c5e186f30dfa1cac15c8c51063a04cc1798253049e418a853c13309d942962d0865906d612fc16885baa14713dc2bd45c18b521702850c79711161e2a84fc70b0dd9427639483df0a69426e38f867f07aa1d3c361851aa1331c7c2b2856918a230a437e867f0e9d425e19681eb02263b4284ac2b90dd9424e8338842a1231c943a3508f8e5212942b083e50a5d423639484a50ac20f9429b508b8cbe0cbc39850898e560ae418a5087915e421645087e2a107026c134508185660c2283fc2b9049e0c5283ec1eb0b7541ee227857aa0f30f1c30950778e3e20d441b87730ed62274457872f0c2e1d3a83ac5e70e2941ce395817520e30ae418b506f87ca129429b506d8c5e22bc432c8a110c941ae393875ea0d31c8424e851aa0cf22b445550658cbe1cd41998ab8a0c70bb41168210a0c314d4375831aa0bf14d482ec4ab095a00a282dc5ab0d22083c2f2505986b60e8a82bc7050ec118361e88383084d182e30580710c19) (ReplayFast.packedGroup 6 0x49160259244885f012c21752358b5a48d2902c7272409480e2d59202a46311c4918522f8cce48ba90fc667243d472e02591ca8ebf1c9c3af51a38e4a468a3acc7270eb1497e0728002a2cb16a48b250f1809643c2891c697224544d63929134a4bb19fc89c513b8e5244ea876c72921d9436601b90d8a1b700dc86d4211809208421cfc04b073d0e8e02583a2873b012c1ce439b80960e6a1d0c04b0741416602590588ebb1c9c3ae475b8e4e1d6a3b0c7270ec114ce39485328a631ca429845378e5214da297c7290a5d14d63948534815300d405440a7806a029a0f1c5af03c50d7e2d6835e823300dc08c40c3808a030a2f2c5ab0bc9426601b9098815700d40554117806e045a2e1c5a90b85171e2d485c68bc716ac2f145e18b5617822efc5ab0bbd07b601c81ec83eb00e40fa41f1807207c20f9c03903e50dd601d837486e700ec1b9437980760de21bbc03b06ed0dee01d837a862b1cac18a43178e560c5a18cc72b06310c6e395831aa1171c7484545c58b5217122e4c5a90b911d2e392874a8e931c943a447458e4a1d123a1c7250e85490e38e9242a47b1c7491e51ab8e5246aa8b1c04922c5496e12f825b1c551d8e3b1800aa4b303641d4846aa4af022c32552559fca3f7c3888fcca4a70e7c2d6835d0dd9494637681092491493e322825504a61bb4926c4a7095200a2925cf69200a15e480452498c8a190c048913ea48f19e42e9442f885e49161ad839ca4871c843918baea483196c0f58262a47f0ae48b8523d8e421c7c63c523b8df61bf462950a78ab2429a7e0ce9504e63f0291ccf3f02fe38c291bc6810cf22dba91ac3bf078a0d7a919c17d03123842918c68907b6111a78acf150312395a917c68908e21aea916c68908fa1aea3f0c71d0fc148ae833884ea35f091c79ac3391e69227e8d7889ea4530c9419789109e6b1a0438e8f34a44f0a5435f52258cae1cc638e8730a4471f6c3e5c8790f9548867cc8ef305a23fa290fc0350076120c20f521d83063472399c71d0e6542061239080a4373b3c71181831e7548660f58f98a42f1a2423c86baa1e71a1435b50d18942147279ac731115743cc455481590f2205270cce0f1c32060c79a4e0f82fa062470747e1a1a21f8290ac2d510ab215443c87daa427098c908c85311261f22907c6410d7542a685486cca41b08546bb431d85020c72905c03b205d482634484790d69481e23886b4a40b1a1c3ad52038d0a178241ac835115a210c2bd52018d160a9c35b51ff85720baa8fec87910a947ee2ae859ca3f319e42e8477991161de402a446b88d6206640c8054a3ef214c44988a2a3eb052c03951f389aa47c626e81b28f2722643c951db82aa476a440c8a111021b328f7c1bf23c347843cb51ed864a2b6a8f5c055013a477c3bb51e98f6a071a877c0f302411e0e8778782a3cf122c03951e5808e012417948839126220c36651e38f621e1e44c8786a3c3222c3da48318dfe131c41885d0a3bf226c3c151dd82ae476e0748072a3b3207c25c48198ef2222c40c51d7808a0a4a505ca09141601ca8eac0e100e5474e0ac8072a3a30ab41558072a39f1a2c14751cd82760524264472f8e5e41a28e5c4a506ba0e6a8e4c2c1057e4522867c727219d471e3f587f5107d471639387010d1a1d6a832d0651069466631c86350c6244ae8cc875a905f224c41748638c5e1a848958862a38703b403950cd8e46058c86651c18fea1faa430c87910c146fe153828ea37b143427b904c915722ac3f087518e3e1d443628308a3771f8c44e51b98d460a5414551b78942146a8dac72b0e8a1b5c18a51b3866a1d1a8d8c805235f2284422480f915a203a887c5a3221d46b637d86790e9d46ae32186e70a6946a6127913ca34f0e0c2e850bf909642fa8d2c24f22f9468e3328744a18b198404d90c4a3430ae431e514d88e21112855c3c700e54186395905f0636418415f82c122991d1e39587470e921b5c855479f91321e7a8cfc7b70ef71dec02a505f8e561924129825520bd467625084c8a337176430847738ee61d3a8ccc6df0629465e339874ea32b1a2c35d486990d218ba8c9c53b0e8e1b5429747598e061d628c8c3832075452e39586eb057e0b048a58536a31f12ac014476b8ed6227a8c6c4510d4d443615c911a8ee722ac3b9889d2219462e395824f06314626127864aa30f452432551858182111a880c721109642fc8808834a28322b441a50bf8e42147c28e8625228105e6395817907d642fc8c147558e3e1d528c1c72b04aa05e418d51818732416a3afc6870ebd212e38e88ab115e1dcc3b5889d106e46023b8c771109541fe395907ea303147c397c61d0e5d45fe12a8171227945f619a9088a0e313dc26447358e5641c2288c65f0e691436286806f0a2145ee395831ca2f304cc0d750578e56415a8bbc72b0e061d728bac72b0ec145ce3958175227545c6385813305e545be41a877310e21a9a278c13309d713c436e84eaa2db0f9c1f18028a2d71c7c397911922d31c7c37d86790ea117562d185d4a2cf16ac34783990e0e17928b2c22f0452170a8b1c5ab0b5e08428b0d06d0e9d074e0e982fd0695457e1fe90fd10064576363915b8ee6218c31747378e6e18bc44e88ad10c54566405884d0f99455e153834c907b1dc441e51558cba454e38f872f22a322743b988351156)) (q (ReplayFast.packedGroup 6 0xb5a9bdc11305ad4de62278be0a6ef08843bd5375866a1cd29b9c33325294d9e15c936726d14dc632c934ea6df0f4c1ff536da2821e9a9b5c20f05e54da6382875aa6cf19048bd5365863e1cca9b1c067022d4d8634787070732177a9afc113158146660f585b68c7b0cd431e91990e894d7617a82eca6b71c1486753598dee220a9abc2bb04214d560f582d495cb197457253538cae197c58a5351893a14729a7c36b0b754d363b58730885b0f54341842ca6970c443765349a2da192a9a3c4b9268b20844575343893a4c3a9a0c46f07b64c0e3479302a67f18a428d533d89724cee410882ca67301fc01453378d022db299ac4f909914cce27c84b6a17f197494b5077a0ee42fa572c65f15c94cc638385e0a1031a0c840532f84aa0c62208c4110c954cb61988732a657210438b46198c32441a994c7b91139467e8cf81bca64f01c4992c06d0a2d41c624d9070a6470cc41918bc8a6431f7c366463d8d9e1b5c31e875aa63f0cc41968b20a63b01ac1ba531b80ce125a966c49b25994c66190830ca62f126c25b531589364c42989c4f70e66227c2be53119046210444184b9058a1c5a40cc3b7044e119e40c8466a61f1bd4397530d915e4c2e3b59106a613195c88353078106000a982c49d0e5d491e1ef9246a6070e6422053018dfa13dc97fd2fb0af90d661ac8372a5fb1c0497ac68d0ec11cbe39790770a3622bc97a52fb908a210c3b5906725f3441c30b874ea5ef419c28d92f58c4a1d3a979c83b23fa16d2978c36b0cb2126c25b8825103e47f440d85b5098e4bbe2f3837d0bbd4bb638b82f506954bae88c8730a5d307840f652e782260cc425e873125cb209c45352e386aa0e6a970d27b089e4b7e93288a6a5bb196427b849b06d612dc1fc92db9012209296cc4a109f24aea945c53f25154b5e1e685dea5ab17942ef822f0c2902d612880b5051d3dc67ba8f71084a39ca969c4b51e354b468a7851aa59f0cc439852cd89f2131a965c6690dde1d0a964c891258f1c4c962c82b11194b0e27b849b098e441c3b5882ca583218444852bf910222ba95ec24f05254a36334928ca5770dac94e52b98ed6223a39bc3d10e6d4ade23d859ca56b17ac38a52b38476184a958c84110714abe25084f920d24ab6263882f10711f563ea8776a557086c3bc52a982a2045a953c24f06294a9694b851ea54743a408b4f7f9efe3ddc3888f5ea5431ddc3ea829ea53f17ac87ec65921f94a768db8c8ca53711bc29f859aa533453c6465297a1ea1cc294ac65f0e611cbe8a7876b0e5d4a4e3b28788a5230484947c7930ed14a3637785c0a51719b43a152898c6e1d0a943c46f07b61102152c2a5054201ca942c69520d54a0e832857ca50316d493fc4b724fb209c42b527b8cba441a93cc66d0a7a1d0a93bd0f50e651836227860ca4eb0cd4865527389f24132938c65d24c649be87a9106a4db0f9429d852ea37746ec18551f987aa47e4834526b8cda1d12934c6930eb1499e280857aa4cb1dc42bd5263894249861e9851aa4b3179c1be85d0a48f14e429751f99076205421547378e3a091c19587368c1f08e430751db87aa146a8dbc4b7234f208c41c51938a021c4a8afc54d2257129429750fd86d616d2877c4fb0e250c3e123830ea1a308e430950cd8d261d8285ec813214f20bc2635081848221a2221c63f088541761aa839e9c1f13e43894c8d87a641a2456c72122bd2286021925891371c8487e48318b4620c2288c71d0a2122661e990cc8e5f1c7439748938e52417230dc61b2179224637f91a691171ca48c947278e4e44aa444c04b1919183633d860c910f168c92348858e16429a18ec72b063921fe0c58e0e90f31c8c8404877807e43ba437c5a323f121b611b91da90b71c7c86848518e4246da13ec67704f90c2e391830a8b6b16842da45d18b4617421b6c03306d9028601680a0813b00b404e409f805a027a051c02d0145048601f8120824b00fc0924123807e048a08fc03f023d02be01e80ae816300f405840b3807a02ca0fdc04103f507f602081fc83f301040fc41ff808207fa1c3c043070d0e260218388870b010c1c2438b80860e2a3a9c71f0ea5174e2d185d28f8f22843e347a991421ea2402c8a1100920864508820909b228442847b9915a1ee20edc8ad03b520ae456885a903722b4415400b90de002a3e0c86f0f811e36437878c8ffb21bc40d47fb90de1ff23b3c88b0ecd1efe44587be8f2f222c3cb47f591161fea3efc7f50fbd1f3e3fa87ce8f5f1fd43d74833909a20ca413c84d104d202e426880a8f5b21343d6486990f221a2429c87910ed210644988908fb3224c3ec48239126208a40ec89310a51fce3f9881c90031fcc40047f190821fc23eac8410fa91f0e42087c28ecb226c3b247f791361fda3d0c89b0f411d8e44c87628fdb22643f647bb91321eea366c8890d9921ae44386cc90cf221436647b990fe1b32317c86d0c5d1dfe435862e8efb219c31741db8f72076a02ac77f00a91dde3be80548eeb1ddc02a47698eea0152005c76900151d9e3b3800a8ecb1d94005475786721a0438f8163048e1d5a3f5c7eb0fea22dc8934837915e228441b852086131c8c184430f8e460c3a186c7230619147e390851e8a371c8428d451d8e421472290c7210a4116de2d085b68b7316842dc45bb8b4216ea3b6c6610ed9) (q (ReplayFast.packedGroup 6 0x4e4aa2ec0810631460e383918314aa158c97a51838dea0a6452585010dde293436b87071186231c19a9375222645f48c1817704a628a4014865b03d60e5c2ef85e728921c4aa2dc175062d516622b83d5084d515e52284a5289951561068028a5a740b4969904ca12b1cac84a5453916221043895451a0ce46b2a27c3df227551360ba93baa8970f942205449a81616daa23c54d248d511614c8a5289e315bc27854438e160bb2460d40b0e25116e38992c50ba10a66460845b14821d1c22d8a4105321bbc52688c1226a290c1b586590dae14ec524849d07a616e42dd884f228214840ae83168b7307ac514445b88b616e41908a2888b70a6415987230dde2934460913514860dac32c845b0b421cec29d8a49093a0f4c3dc884f0b6a17cca218a508b730a6415986ef149a230489a8a4306d6116c2d086d50e9219945148a51048a07ac2f99445109e16e2460c2990dde29342d086d5063e1cfc39e845b066a23045148a410cb609140f59445109e1f142db82630bce17cc2f5829514a243cc52754458e461f8c3dc830d093a126c0ae8a49148e1534298543fa24e189c184543b8e2a489e4208874895f041c25742c58e0e177a14cd28b1486116c14c8a510cca1d0c3a2853b063e2924390849d07a60b142f38335118228a45209443048a50fc52685c106c250ec33088090f960fe4131844d244d510e2f385a10cb20dac2f58867149e2024342944187f2113435a543f83ca07ac2e18a4c858b4a2c521829914a219943a1853b14920f4c24e87210e8a116c9798a4d058a161428d8839287a293c2d188c1110550f62fe94378d0a1ad2162d28b14860a6452886650e8614ec52492f3149a0f4c24e851b107a22d41628a4710b2295482a91ad0bfa293a162d28b14860a6452886650e8614ec52483d3093a4bcc526851b10722104411872108b613e494e84b90e320d842e085fd149e168c1628882a3e347c422154338396142c2ce52f387a6127432c836b25e52166343875885334a2c52186530532432c8488a4d0a7617cc524836b093a0f4c9794299a516290c329831f053219a45148a4d0be60cd45208245056607ac2db88590f9e1f7c13182d5052a0bd488e48c583d6219c8fe85b688b71bdca1b8a4e85330c7c94587430a76292422d82990be629342e085c303ca50cc514836114860f4c24e8245118a194c40487cb07f21a7c131543b8fb6209416a8711096d50e68ad87c485330a6451454378df21bd45238a55284f155c97e4299a516290c32987430a762924390849d07a6509c52782991189509e51488c10dee509c1229433866a2902a13c5a30ce23536434886688b74a2c52187430a7629241e9849d08b6231641d851a91830cd41598a4088b7179c9458a430e8614ec52483d30e4250cc527829914510a6e9cc91268533509c42983d30e42194c19a8a41048a21a4a1386530aee231446086a30d420a6414d844d08a2116c522855d03a216746a69391038634043da81110ef1509e33994268ab7156c97e542794aa19d4a1392fca86b4da452a54338ca6168c3388869066a505c52052b7839e4ada979d2f30a3550c68fe883aa85f202c42b542d8aa21d82a15c23503e950a61e3837aa84f156c5225425a52e476aa11c6930eb550861c18830a83f202c43d541da35a293aa0dc6730ca611743505419848a0c22a0bc245145150562f39413852a1a8aa08c7090dd95026a0488b2909b213443953b3a76622c2a07d40b0e2950362f985b4a8172134447487d8f9e21f2a04c8530d45501e08e82eca80b0c943985403a1261d3a896d12d0e9d50060a9850ea7ff44b435053fd89263202093c023003a049c9ce53fb841a0baa3c8c8010f214fe610593f78d220a2a20fc6310c7e106220bc41f0c6e105a9fac14f022d07ee2e781faa1bf0ddc1b9866b21bd4fce3c9811ea7e300b40698768a7df18e4324841a8f3b198c308444990021e72221c44308914fb60ef864aa7d703b424b53e981ce12529f3c11f001207e29f2c6310c7e106a9f1c1570a294f8634f9054a7bf01c40348494a7bb17a41b651318ca244c29edc3ad0ef14f66382875ca22b1c2c099911522e10bc63848691041e1782174c2f10dbe0ba29ebc4c502414f5621a80c2a7a721844334105820a1bb29e8c68f0e1217820f0c1e103e10b8e260850e85bf0b8c16f86eca79f0b9437653cd886613941cd53cb8102029a9e4c0770162027c9e3d1df0f114f1615e802888d311a43c547a381ee05ac09087970f451e0603c809d02d61e7c3c04751a0ce1f8c3a853c38dd21b6c17753c18e464efc43487e711661d429dfc6c10d924ef6893908706114eee1f285690a6d42ee926939d09d204bc85d53b9846207c2898d131220d42ae01d90aaa76f0ed42bc80d708d54ed6410888ea767210438a53b19066225a80cc6f920314ebe38b93ad8f7222329d5c0f7023d4ea606580c91ead4e9e03e80b0a74b035c0668e6c88d31e5c08f446388c6014c23453a38e1217929d0c3b51b954e7e0eb81fca73b4934276539b8dd613b282ec3bb20b94e6642088b0a72f33fc1698d64a72b00ec01a8418899f0df426753938e560ae484f539182a6046a9c7cc4d0eda2bea9c6d1190e654e2e27b81132713126c25c538781c602aa9c2c68f041a17929c1c0db01554e063409126a6ff1d04325537d8fb2) (ReplayFast.packedGroup 6 0x22829e7c0fb010244fa9e6c3d50a3d494e0768494a3371bbc3a54ea78d2615cc8354e9d8ce61d52670c3c119c10b9601f82e51cd13a6e3188639051d0b960218e9d05ca177475042e5a13239940218e9d096a3a6c1dd90991cca010c74e835505c93386117919a8b7f0d541bb42e585ca010474082e11d1a12d41688e9b1cf216fc1bb42e580863a7417285dd829a1374273c3bf0a25138e1f2844685cb0b94739819f1d4d0b960208e8100863a746708cdf05ca138c27393ce85cb3a842ee81b700823a040218e9d279a0b942ec8ea905c20d763888e8c85cf1ed40e242e580823a040218e9d19c2337c02382e705ca1bb4929835d077a47ec1d153cd9d4213e44dc45dd80823a040218e9d19c2337c2bc8e9f1d4e0ef421993cd09ca0e841ae85dd279d40660ee81ec9a77128480c4d2585721c241764cb39a4a32cc0c1817f19da4fd469d52ed8b9208d42e052c382a6436a8c7c0eb01da0d328bac5010dea500c2be45b98d621ab43254523808e01140da41778a4629442dc917502ee2952852c17502f3452ca2b4177a14a291c37e946114a61c742dc88c3118e126c9828a4902ee0c7c514865f252a51ec451862111060ac4a2b4177a14a291c37e946114a64c1452485b91186231c0bc92c320c205dc844864904a6463c29752c3a14a291c37e946114a64c1452485b9258614e4521865d220e13e4451904d1082163c97652c3a14a291c37e946114a64bec9828a490b72292c2a590a307be1134a44925d0e9e291430b866f25861102a44d4612916294aa30d0a5148e0a64a30546987be14e4299545782ea515c8bd514b8dd6452aa2bc64904a60954449532b8942148298ad32b116145d63439056a14b4c54525852314a245d452285b9214a11e434488c30cce0f6c918922f2412110411c80df2866434a852d457262a292c2918a5122ea291423c90a50b7207442a4859aa8af515c8bad17514aa522452786fb214a294ca349305149151a68528a5322ea2954a448a4f0df651a498a8a4b0b72491c521865d220e523ea28889ca8d312642529468a9134c54525917514aa4294529852314a252242528a4922aa454c521864d0cae120ca1e8a4ca9131c1c2d5917514aa429452985b91186231c395948f0dda522444e914120ce426c52481752295523e8ba8a55214a294c36b9489113a4504833909b28ce292288fd11f111952361ef852ea62b4294529948922ea2954451889d1082419c8d68a4f0dea14043a787130cfe179c9b08a44a2eb16e42918a510d0e1c0c8ba50a58b72148c52890a510b2295296fc23303e9429619a86f50532148c52885b9214a46b43a78a4f0cfe29149b0860323460e6438386d528da13cc0a68516a14b148c528866525be1bbc52690a50e914b7e29191a314a1460e36b83148de74b7c88345b9a306294ca45918314a61bcc52a86f5262a291c2918a51235a1d3c52786170cfe29149b085e70bfa293488388a523fa16e42db51838de6295437a871f262a291c2918a510532199452583352346432c3a486d7149a168428090a5235a1d3c527862523060c5c524815d093a147c9888838a14b0a6452585010b421bd438f88b3116247f4411884126221c5c24e90a5149214f4521548b915e1daca4453158a46294498a852b14a950d64468716a62b50d437e948714961d3c45888af0ed64c5418f948b0e66294aa45d487149650d437e874f116222bc3b58335262b1bf438f948914a6432c52685a109f64c52a44d4850e65521e2a99483149152161978a28a9070a64529947f8dfa4c1285fd0bf24c551ee975874ea86b50d452a8573238a291433d8a4ea86b19fc52285690aba2924337943509421cbc5299461949613042918a510cca0cd48da90cb04a6293428681f3145207ac27d8faaa86b1bf4a1a46bfa3a21af635f86310d79517e33384830d6922462d18890a5870df496146f38a462944295c68726d1148e379945f14921b74375946114aa230c46385230ec219040ba917a8a471bac291852b20be45eaa3bd0f52115517e379849928c22954a2f8a4528fe1944a37d10721ea476aa2fc6f30dba5184a118a54906b20d48ed5065a0ca499a957c6f907064aba960c6f909f645de88392b90e2541a6441883920d11bcea308a5528be294c3798a4922ee291c2508a29211622748a0851d02ba4d9a8bbd46114aa15c4a30917714a91bce96086f328c22954a3b8a470dfe293c346875aa58351dc960946f1496518452a8567148a115c523947b2145520691386a0a8f7518452a947b28ff18f4529547b908a1dac884546fa8f629141f2946ea8fb0df42268440a8f74b045259477148e13eca308a5525924bf452752c98cea168c2f692c8a583518452a8551258219bc33887610e02293a960d477148e518452a855125822914349906aa5831544835829914a619443468a4f0b4617b49609106a8f320ac44e52c1a5822292a3bd46114aa158c38181750a6e18fc3b05475914a214c350514b8a6e0fac8a55473894a13a2a38c253211151be0ba8536a8db0e6438384e8a8d7083417754698e5e29228f4c77923d1519e8b981750c9245eaa32c5f30e25518e339874f261b194498654618dea19cc3a788af0ed64424529945f866a18f452a86f50ce61d3c458884128be17cc8658a4ca8bf1bd414c91931495460e25285ab2306)))) (q (q (ReplayFast.packedGroup 6 0x530aaebc23b0c295026339864f1d3a17cca0455d584824902ae9d1a126d146e634882f1041e179c8dc55d1a0b60bc41e0839aa88f1294a2355cf87a64a92ae6c6312b971b3c3ad488b8e9218dc44555c1852e0904a1c8266a87750ec351545d86425702712c09b065a3892041c0a901065172ae4c32f04820a5c84595c7a48257163e788a8a3cf12248f355c383a20d32a0cc2b306425062ae0c2b3048a0c243f387e50f961f640f5924105aa0a5417a8348aa3b168ca8e551f8272547a85dc56f217522b61e988acab271624ac952c98dfe4b229dbc147276d493e395924e91370f4c44d55b38cd656ca8f7c0f723dd50468b19410aaef1bd4a3d554581ee5512aa5c1392a95049e0308126a77f18849df529d893a4a72a8ac40d2aed5436066950ca7af04f49eb54f781be53da9e4c0c7279107ee10d81faa8671564a1952b78aba4ada95ac6f72569076e2d381daa9bf0f1428952f58e024bd2a5ac5892a290a1e1f28286a81b193ca06543d82fe537a448c67b11214ea6331943ca70b1c249c253a5819a4ea29a9c0d927492b963288ae4a4db19449a948878a9e49b243bc6fb110d21be09b88768fa71bec437429f81960a7ca5a87d2948305dc520526980fe49a26eac14f21b5022606f808885cb00f417245bf877616fa06dc0db1ba956fe1e29498a5c70eec971442f877a10ba878c3bb21e156f634b80c1052556ee3f4883d0a4156e68e088a90e6556de0b1851eab6b54b42ef55b38bfa50f420485c0ab63471c18652f58ae24bd2ad7c3cd0a2d474e11b91d2ab5b08c40f655ab84721852ad4c3b501b21da2ad3c0e7015556961e48512ab470ef421983a0a4af037c061808924ad56862b784eaa8ab0124a2a559f8d121ae431b8446ab3b1a5c222559b82921de2accc0e52add565e320864908955656073840d2795564e26a8514ab230d5c1b9558f81c2030a861c23921855636047808d0c95562e0758496ab1310e4ac3c0e1091d561634483db0cce192aac1c65d07a60fe2ac0c703240955fe1e883f8aafb44bc3534469877a0e72148d3a701ee11a2144c2910c820a22abdc5a30ce2456aabcc55f0ae2300a8cdc66923351d5645b8754aaef1ca420780812356545a2c0d19721261602abac4a50ac614baab9c6d705d955c6071956f8102000aab6c6ff09f24b22ab5c651280955a60898eeaaacf000c20b55658d0a177aab1c535033614baab0d06724b9557e1c185eb106144ae2b2912aaabb15ac3ae555b86e654b41ab8440820b041c082555780ee555aaacc0fd2235555e063809eaa530d4ca94555583ae07e2aa9c033075e1deaa59d4b3013d55461df8072aa1b01f4a865545805a035c09c803f2a89553e02191e8aa9b200402a4d5981ce3562aa5c17d037d55262c7954782ae145aaa2c77b2a871e6408f5541824254fe2248388aa7b11a46fb54118046084415e9410aa7714942a25539a3c20712a9bc3c706ed54d620980a6aa6705641e68512aa63038c053552f81c6000aa96c35507760dcaa95c079013d54a61d48384a3df04e48f78120aa4f01dc06380b0a7b7010c9ed5525801e005c0395523801a0054039552180ce01ac28b551f807e467aa8ec88110ba1752002c005013d546e11d8610aa331a3c2f055178106021432555158792053426c850eaa2709ec057551184524062a87c7b50379543621280b0a4d3036c001456d8ada49a2143c5690a5d0a0614082870c95542e013839504215426036806f0bb2184a0fec7c303f9541e036807106ee009408b5505804e008c1bb950380de045aa80c031027a00fc1dc9376a9ff04e407b91ef023d418e035906285cf035417354fd892a123ca7dc667083902260448281018553e61dd843f25c5430e07690c2a9ef0a0c108801f018537de03e80ae90ff21fc6fb81811bfd53d637781f0a9e7131468c54f1810e44faa77cd2d0af234aa41ac49d106953b62bc8d94a9d7032466b54e999ca050c6a254e7826e03cc08f54e58db61ba417991e529c704b4924520d8db61ba40ce82f29aa335449068d64a9c3051c09f8cf6a7e74fcc0de54df819e01e404e54dd8b5216bc9dc54db82a6145aa6cc0d90196335aa6bc3c506ed535636d86e929a742641764d59881a029a6a8c22104363542693c03300623562677ccef031606046714cef99de05f469354d1819e035c65b54cf88260de2a66cdcb0af237626eac07f018535ae6b58d8b042e35da6b5c225043635aa6e4cdc90af23752a65ccf70af233caa64c159298f0efc28b54c59a8205f469554c390d21f9c18654c19bd652962d485ab294952fe2c88742a97b053c08d54bb81f60462a52d4a5297317b42f98ab0a96f031c3bd53cfa1b601649e754b58f0e02baa59c783037d4fce9f987b09b7b16a42d78dbca9631f8c3eb54af82720482a56c043007e343aa55c6db0dce16ac2d684ef09da10cc1ce54a99bd637743888d98a94f0f3430854a58b5216aca51cab90bd62acaa50c0b9088d527e8d384b8a50319641b59280a93b36dc25a8ddca937128428e54998b5216b41bb54979186231c03954959bba37342bc8d4ea92710241e18374a92308bc17553cf806e4f3aa45c6db0dd20bb2a44cd6519fe0b446cb546182a2046a11ec20304790b9e3bc82e6a8071f5414e53f582e605bc89f4dbd846607c268bcdbd1baa131468b48a1884a) (q (ReplayFast.packedGroup 6 0x5102ba6c83d19195d2e27c904aae933c6482584b520555d1e0ba8898ae8b3d340be8f18ae8714f43a5533f9106453c99f57398d1211c435c55ff8e3e5ce2a7ec66d05720f7cb6a81750a7a095412985330a6a15a436e84ab095a53f4aff571b8a8a412a8d5d1ab2e3614d2ba0c6f511462274420906722d2449c62186812e7f57a45a7573da0ce3a72901c70924055bae23896eb2e3142562d486ef21295cee29691daae734efc3668883238222c4a1f53bf8c564efab9bc5eb256a4b1443b573582263c62b99c1b3035e021c06155b9ab7221e28c4c68b23115cc68049001096a3bcab97cba717724d0c5dd572d878a145ab95c6d509e55aa6238856f23091b8e2d183d52d21129e27684eb0dc61b9c25484a700965aa2381c7030ac61d722b3c56721995ca6382955cae4f518478c57259ef63c640c48e58ae4715c43ae47598ac61d62835c56b20d55c86189864aae3f17f435c571d974e45145c65579986a4514abc571b895612b4b54d6a90c9553f6032803b006a017ca7e9394ae33199c238964eaaf315ccabc571786fa0e0c82d8c82ae2b05749a8571388e25c461ed8418ae1f15c4835566dab1a59b2706c18f1c194a0e9419350a0cb115c8329144ae1b179c2f682f118f559aead783cd2cd55c2e34685dea75b1be49d68e0eae130f141bd5043a08655fa3b0c7030d2a1d82b83c6ef2e0b19a42e457038a0259f42f996ff23fa1b0c44a871286030c0443447618ae21d82b80c03b00721722b7fc36b24fe59f295dc49d2575595624d9654a66b126c99a56fd8906199c29c83df08355bee09884a902115be638482eaadef17f417853598b464d62b7ac4f92de7383cb78d6d3096d5bbe36d82b9227a05c48f2816d227d5bb6385924eadd749a422256e9aa2e02a2b46c1752d195b9e37593baac9b593418656678a72599ab14c55d2c515b9634785deadc71c74b70c49b2cb95b7e2268596a82b082ca0a56dd8b660db2b6dc6d50a695b661b5957eadaf1a5c22356d582ea44f2b69c5e706c21702b14c46f2c515b461e888688e6f19743418736ad9f1a0c43456cd82c64f32b65c71309625032a39c71306fa51cab64c17d097151ce27a9472ad8f179c17856c58092012c2f247c183f21f043cc563d8ce258f2b61c15d2d155b061e983fcad7f05748d456bd82ea415ab5dc1dd04215ae633885ed0dee174aa39c70328e55ade1e8842888bf117c06786a70c4a0ff2b5ac033005a1002b59d1e3037d52ce03c80cf02fe52cab58c02f006612f2b57c5ed0dee1c52b56c66b0b89415e15c9056acbb168cb2e50e9a1d20462af1c2bb2bc55aae1fa86a6ad5309441268028ad4f1144abf56a587ca461293ed27d0b7558be329962f21f95a8e3128520ad4302dc077569f8cb616d2b4ec6f70ba14dbea17936ead3712dcb4cc82710d55a5e420877cad2b168c33d8868ad27129437656918cf6456ab47c2f522355a362a99468ad1715648bc5689804e0dc4af9568785625a160ae830cad07544415d9170a667126c99956658cea5992b40c62d061959fe34b83e50c9559f61b5940cacf702040bd5679841e0baab3bd5330b2d59d60b19636ace71d9404b8774abdb0bc4af6905aace30fd47844e0f8df2383a43ec87d0d4d59be06b91eeacdb04140bd566b80da1852b34c5530909599e2a99469090a3a8a9b6d63726da064a3f8c7f10f35599622886a0acc719d42f9864f06d61144b30d40d109b213435055b1ab6258dab2fd099035d597637f8882acb707dc17a82eaacb320743be56578b461bdcafb565589f212e2b29c3c506e5591e1e99646ac770f6cb1d53358df24cd2b28c3c706e5593e1ed841aac630dacb18564d8d9221a286bc66721ad592e04d866104cd59261e883feac8f42ccb1b56459dda38e40c48f62ac8719844345641831e3d8ab1fc3d50a41463633a918cac7b17b4351563b88de111a82bd17b0c82415ab1cc8530d4d58ae1b5962b2c6f1274b1a4e0783160634703563587a61482b19d517014d58c632785f3281a58be42686a2ac5b1ee4427562ba86216eab14c3db2309589e07280aaac4b18c4b11c63f08290d5e1ab8378ac43193c2f9849d06d60f4c2da94310a41587e33b86a2ac3b57ccafd8372ac3701543f98464ac33170c2e383bb06aa19ac1b956178df213e438b561580960e5c01456138572446c91f9611845a084296bc51309ce4b5ab07c63f0a6d5836073956ea7ef083c9fb536b8e124daab05c5ed192158260239607808a06ca976d52d0b820f0497650ff8dde19a4afd90d12b5a43fab02c6130b85580e1b992eda5da184c2e056018a2605340ac82e8abf757cc03883c72bf557fe8f28028abfb084417455fb83da170aafcc6f70ce217b42e992c50e2957de390849d110141e62e190790b9152462e185c9078e41e4959949082f305d42a98178abeb157406081b0abe7172497681ecabe3199c34483db2462110493485bf0831461634b91849133093c8bd462f87a618bc43491c110762262968d13909424b4445755ef810202a2af6c23b07821852af5cf9f04c2390aaf4c20f0e120bc417585e705ea1c52a0ac691051650542f055e78bce1a8aaf2c0b90885578e126820903c5578632b85b6abbf0f7c29955dd8a6214cc25683eb0051121625583e90a5d11fe242847eabb71a242a78446abb34ecc74e54c38e46) (ReplayFast.packedGroup 6 0x1d4c24d84f9214e22c277ac5451dea5c9ca5d9099023604648d48d2505d201b40118210a14f36c49884b0f8142307464586f505fe0acc5878aad064657fc24e94f718c52c3e05082b3183a322c37a8c47093657fc1908b0ea0af478409145d598424974b8b90a71161028682b85d52ede0284b9f849b09f25d04b02972eae830ae4ba38a3502ee197c1978c02ae7f0ae4547974706622bd45a796e78cbe300e340957681431754050849b09f2300cb738a5f2c0a4cb2b73c3392dce5dfcbc18a34adcf13e424d88a31046210470785e70972044c52582b305e25b8c554543f8cc61702601c0a109f25dbcbc440a1aede175437a905717362a3c195873311462274453884120ce1f8c3d6943f0672044c159977901420fbc2a59795049752ec78c40a1980605740c88193061a033c1258245038a1e0c050543f913a1f8c83386f52e820ac4a1f43e98dd64f141f4853698071bd43a791ad0cfe5cfcb738c02af2b1bd4bb28c032f2719fc3a757919146208c25c578ba9763c4abc4c50d202d5dbe82b96912edd5de628382f90e2d5dbe82b94f7a20a1594bb881332eb2012ca6483bf05d20aec15e851700da01845fb81c9035e05cc9e29615072653dcbafc337068d5cbe88387330cbe0cc451a45d5983a2c4455793731146208c2ea978d1891175660e90570baa2eecb48c2b928cd175660e85d51892126c27c8aaf06561cccb02c8a32af3208c85845d5983a27e482b870b155e0cac39988a51146227443088230fc644142b2977102660df427a94c9077e0bb4174851705620aec15e81f70392044c0d784b902ba05cc361830d2c2a189c2ea8c84a377168cb485057983a415c2a29579093a4c3c8dd55b98bd646628ddc50d0e3a2abc62484f90df246ec58855798a1a1c746328a9b186a1bd424d84f9160246ee6e7937321cf4c444515057a0ae30742a291bb093a4c3c87354d395024d8455454778cf21752873c2b921ce2aba8ddc2b91536439e08997272235415e82b91bb0dea4c1428690e7186946ee60e90570a1a3124873c4f92e353cd619482450cbe3cd282bcc1d2e5e439c24e8c1d261e415c0b18aaea1cf15145d38a9b064a0acc996811311461f6416b82f522360af408c8f18a0af2eec19282b30e6622748a087e32d02147a643c6270619307638291bb240a30742b3870321cd30768dd8c1d05721c142a28aad0226321c2868c4709f23c34a3094d2990f46ec60e8b0f155a044c2a28c630e421c149028c870caa15b461083d5228a20ec2b8928520ae2da4a5d8cf9210146ee382875d0ad646eaa39d07f28e208428ddc70524de15143ae8705240a143438e8ea72376194488388a3113a4504abc849b09f21be46e79310a6bb04749ae526f8e0a5c8a8ddcc61183e2c34a3b9144990749bc8a24c81a3761cca60ec705183a159c6409205190e320c873d6052ef1320e3828567184219d45568bb90ac65dbc3ac92fd16d218fc64182472ebe0c8c15986f70bda057418687e70fca218442094730ba1320660e87051902297c1988113240a1ccc5db88a511462184411884121ce59545cd50e78e0a159c5c686750ac64bf45da86f72d7217b4b5781f70ba21c4c17a82eb06fa13d48734c81983a58143828c1d0ace5e24902978b06561ccc451884110462294430935b20d619bc640978f2d7217b47079131169e09c4adc578f98865e3608996549903311464082b32dc55e2e5558a81151e0c94328956d0e622aa4451868d2f015e263818c1caf0b13b4a6484f2aefb1eecad4577385665d5e123830cae3b17cc63d56058d1a41aa60ed243183a318c5dc8aad093a058c191811326a250161598839107e20f441187d9238212e416b830d0e1e18ac4354c1d8e0a4814bc288a3113a208c8a08c1d174e297c24e8113097213e45cd856d2e39307638292052f0a22748a088a32486581460e868d2f0230d4547816326a130769218705240a5814bc2889d2282229443088a3280a3a9c24e88412ee65df460e81f72eae4d6417a82b105d5581697a9604af0f08fc8dc56058ada5e1444e9141114a218445187050ae204ccbb981f72c0a45c2bb9d773093a30741599358983b2aa4b668c1caf0b441cbc28651176d5e1688387330ca20cac555578386561ccaabac3df2ae95e0637c84f9093620bc42084c725de383abbfc329252956e619295b8aefb307c6228c81255f0f549575405974e318461a8c5f0ca2126c37c85a326530acc9949404aef743d49a85779990e3084623956d19055d5eb0b96af1885581637591152eae0ba2afdc1ed2bf65812bbbc22b29ed5dd611582aeaee73184b5c8c5eaee31c2c25281330aca13b2bb7c56325094f1615d93c4aedb55d431f8758aed71bbc2e147cd904e1f32bb4d5a72c4e1aeab9fd73f18855d961f29764aecf19943a157658ad214cabb1c56521d95d861e18440aebf12942b185369c6f13e471b4f6197e631fc3b68aae9e872b445bf8a5f013638dc05580a92bde4e1c033801d1e863d8408b817d1dd55d7633f83d127815d6e0ae908caeb312942b2870b0266446c8829757a99213b2baac0a92bde095489e55b58d0a56d2ba9d147191948ae74e922b2cf95d462fe9360ab6b17f4ada85c0ae9f030414453b5a76a12e2a20c65906d60f4c3438665191a20ec8fe8809288243f2a14d42906f60f0c35a54418bce))) (q (ReplayFast.packedGroup 6 0x1b5c52f8ad1022607ac29a852f297644ac0d28b9b0a1a0bcc27c81ef1da5262634484712dd616fc20a480d814220344f989ef15562c34193811329ee1db4621849917e205741ef853d0a6920b63369742901b1bd438f85a1014219944068c8b0e860c7c36a86d7183e20b408982b31312476460e8af49313044c3b68c43131626240ae85f70a62126c2b28bda905b028433287430dae1b543678c8b063e1bd438f85a107be14d40ae81130566310c8958af5093613e444087b9105a1f5c264935d05ad310e159824503d60c34a5882d8983f1c7c2d088e511d228d4a7b82450cb607ac24d8a8f211e2a0433f912b079e0f7c8ad8a71109e4d3a406cc1f0dea1c7c2d885a102260acc8ec8c43101a2bd2621c6f50e3e168408982b323b2028429e85b10eda20345ed4c1f8b6223944748a3529ee126c4068a8e8e8f100c2d880a11536044c3a38ba722fa4dd419a825329762c045a7c1f3165b07ac1968ed08e8f2a6c0508c610cca044c201832316020acc122865b03d60b643ed91fd0f9616dcadc92410bce317c14a90f28a0b100c2d880a12c0a2cb42828c890c7a2eda282c52b17760cd42828746965b0284bca85b10a562abc089832305662c4412281eb1ec20b641ef853d24f21f5c36a87e32d0a14d2282c53d1ec22c42201c0a11b3e0c7c19a8c850dea100c2828bb7155631f458686ef0cd2091408982b3165a2fc4b9f8c45093613e42e14b2d848a19a437783df0a7a44ac6228e370fca22c4186925d02ba5d9460f45058dea028419a831f0cca14145d98a5f15a21bbc089927916fe198404d89b71736126c27c84b9104a20242e1862d04820ff4596844d13730a9c8ca49b795a2297c05086ef24f22dfc04d81130b521c9438584a50dda0af415d81192c3a00840548e088a0b028433286f50e3e0c7c65e853d0e7e14145538b0b17de026c08982b3101a143462084f923b2168c65c976f18f52036bb891050aca04ccbac83bf29920aecaa4851705d20d3c0d781b300da019c67082a702e6030c9b082108a0b028433286f50e3e39149f6850d0a0a13e408982b323b233d408c802500465872366c3392701170e04d84b9104a20a441387cb0f5e225c841964b032a079414a81b70b860d3c2f382f50e31141628680a10cca1bd438f8bdb137226dc57a81130566091404d9539169e0a9c34596f70d765da4621844d0b4614147009461297a0d3a282c09b0226198428285072e82203436684b108015d0604d87af0f9e0654841964b03ce0b9a9f6c0a10cca16a439297409c8b028433297010dea1c945388a350cc2091415997470a1a2a3c24d84f911d616a438f8aad0672292c34596f7155259746d887e5079e0f44186864b15020574128824d0ad2224a65ec0a10cca1bd438f92cb0e862a9c58586d5048a044c15993ed079e18fc1f283df06ae5da460d8bef0cfe026c3308e031c8a32f43be9391110612c472953ed85662a9c08982450dea1c7c29a815d29760c348e0912b0a1a310424d84f919ea1b32201cc850142367c19a831f0e4a2e9c6308c5d0cca16a437792cb0a8654e45ad82a70d161aec20484030b924fb4af94c858142367c19a9605190a5e56b948c88990b0284392852b0cca2abc63f8bbb25961bbc3918113056614f4ba3850d189213e464297898df24762642cb11155e2fcc04d85a319723214bb7c6852ed15d1e2d497418e16129437682bb2be65b4ea969104ac0b31942958c609c6f13e424d8823108238dc25d553985661bd49dec3390d02091c9de4e37ada6383a6cfc0a11b3e54e4b02853d1c6e5cbe8608bb29c6f02842d486ef23462edc5558bf12e2e020c5868c450a1a026c1968e36ae2f12949c94d9f81425c5c37a87232a72581429e972f18fa2a9c8d186d702260c8c15997590a1a367c620572f8e461bd405086ef0cd2468c555811306460accb97973faee24414099952d25da53242e085d905d15cbe62297278a1a367e27c8d9f23b3126c27c87b923b15c5e8658c7f0a5631f2a2bc5f30c9e1bd445988b128ae47f442096cf8b6e0b0c38a5605a336322c63e553998c2317437791a2a9ef0c842fb51a78972469c28d54578be6168437a871f116622c48fe88412d96220a9a3c0c10d2e42e68c290a98c920a3a758c5e70bda0bc462f4db18e3e168c33c8d4c8bef0acc12286f50e3e168432d81eb10ce1b348fe87cb0fbe47048cc924104d20b5418485f70bea034417c83392541322e332874898c70c34607c7e3109d20c66308c5f181e30d41c185ed093613e44184c4784a20a4a610c8af210a506260ec4c1223604cca308341067e3ac47648ee10272048c06a9538977317f435b4b698d060f448ad4aad9b6242e24fbd2010bce174a3a9c1b7069d17561ea96ce81ff20e4b1b40a18142307464589f713ea2ab408980ff0baa2ee415c945728ce15a46238c21093613e49a3925c8bab03fc0508aad02261d4c60e8c8b0dea0bfc19c832329ee2da42868c47093613e42ea856901822fdc08d83371dd503fe0508aad0226307464586f50e3e318c2a290a717721cac15c97272236143462384f91e1a52ec84c811b023246a417682e900da03fc3679410a14f127408982b302c60c8ca0285210c5a18a4854830c9deb0a9c1444b0f818206ca3a9c0a1183a322c37a871f161e2ee415c8aad02263bd4bac850d188e) (q (ReplayFast.packedGroup 6 0xa5c771496b91d217dc40686f5080625ac41e88b5154e27ec5db4aa78dea465a4fdc5f711d2100c0508113093a20e441184bd06c219944fd831f15a22eec5d9865b03d62a9a5ddc6ef0b925a0caf949fb8cca432c3a28bb30dae446c8b8946103de2cb4568496b822625a44b2896712d61c2c260849d0e42451428e851b171a05740b0815f0c520f5c099856f035e06d4a5e80bd1d6604943ca876503aa0ad485d886b09ea262e41384b8901b17dc201849d0142262c406863d0a561c145cd91c50eb62edc27c8bb50cde1a4c2f694211719262e47480a10e16044c5dd917d0c7a0ae419a825504a627e44fd8b11249a42544c58c7e977717dc38597231775307e42d8aad8a5a44e2553c83b107247f441187d90b6e12e438882da93170c5ca3894bb169d23a62fb8403093a028452f863d26ea0ae419a92a7155e057452586f50d0223a4547914710b523a615c8335254e292c51a937502ba45f411f88eb11ce1c2c92786ef154e23a441d851c91d3196c2d0872123fa17548cc95b90bce534a2fbc4030bee262c39088e9183e2ab260ec67322712fc632d877e97b70fbc2a14aad8e42312437c90a691d3100c2fb81631316127439091c50a3a20e4411978f0dee429a2fbc98b151e1be427c82b30806127460e8aaf17b60284201849d13162a3c27c8c1d155e1be4159850d0bee2fc428c8543093a1c8437790cb2b660c7c5548a352cba091441c8aad228a0ce45408a4b11cb0a9c91745f791d2239434d8c8b25960c7c55385f714693076547852b0e0a1d748e2875b155615cc554866f150217b4a10498b880630744c54c1f8dea429a60ec163093a0c8c28e8163093a1c84089940493171c2cb918aaf13162fc655382b30806127437a8bdb11d2239434d94f714692e9eac6817a93171c2c201849d05665c8c55786f513160c7c51a8245174e2f6e55586730e952e9e05086ef0566100c24e87210a324b2c2a195b315524d643f288390612451419c8a8114960f6cb54474b8e421d3c458933f115d170e23895f08a0b0c9c12286552c99100e05084030b861d2c2828ba715ea1c7c2f9864f0b42126c27c8e0f13e6225444791fd104216dc16584b895eb16c45478b9b22fa4dd419a811304a652ec5a78af48a0b1d2c2e1850501422e9c406863d0e0a2e6c24d84f90ace47143ad8b8d17b62ed2406c80d155d2f6e337955e974f1c8c3a584030b8617cc32785a1174e044c19182b30e8e27cc57a4ba78e462a3c54dc2b313e7126c9d6474b8806170c2f985b10a0a27cc089874a93e714144f9969114bd27ce4f981130a0a170c2018a9b0dea17cca2b8e9d0672292cbb89105026613d41be94c905d21c4c1078895155221843e94b67a10e3a724f9c5050b8616c44f94b5b8b56182c6f54a9b8a0a170c2d88703155e044c4f9c4030be61d2a4f7c64f052e46644ebd211248126de38496e4916f126cb7a47cf810254c22e1c5050142170cb9785050806028437786690f9e1bd433988b7136e275c19a8b9b022638dc88849d7916e02848cd853d13ae430456849d782261434050832d13ae13e47a18eeb29764dd24ebcb9b17b64dd404d8083297637fa4dbc9ef014122de05086ef0cd216a4b8b89b68f9f028428284030d36275c3e79729101b14340508bbb16223124089832d26ea0cd427c94bb1dd51f3e33486ef24f25cfa2e1c50508061c8c2e18aa716160c9c08982b32e5231fc37a93bd16ce5c343a5850d1882126c27c8e0f111e376c440474b8e1612942b29771220a04ccbc2939105d2338478e45c38e46141420180a10dde19a42e186f513e62a6c406850d0f9e2bd408982b30e951f3e4c580a1080614143778669063e170c37a89f3153620342868723048a044c159874b17b6026c45b87af0f9e1f7c0ca964b05ae06dc586c29516030bd41a748b78ce622dc3a74a9b81421bbc93c850493e7100c2e186f5014219a437787230a0a1a6c15989f32e7e1434547849b09f2376c3dc881f111a5bca4f9c50524f202822e1c98b063e028433486ef0a0a100c34d89d713e65cfcb948b1117e631241228113093613e437c85c293e702844ecc6ef24f1275e05086690dde1414201869b155e1c142b392790e064714540848d14e214345478aa925da11441c184f92061262e86580a0901b1a6cb9f450581422a6c2828c5d101a2e9c8be9375066a094ca5d8b0103e6425a418c3391d392036201850518ba17cc3278a9b16020c9c08982b30e8f07ac8cc885505b1141654d89d713b202843778505174e45f49ba82b9066a5bb4a5d8b01186a1434089832d09f23baa2ded24d09dd141605085050a864b2a282c50518ca2a6c580832708061bd415993bd16b6044c38f80a10cd21bbc4eb89d90d365a242de8747186a14343a5c4f91bb647623a3c7470e964f1419f82dd01760a223a5c1330e8e0ba415d9165041e57ea2dec4031d622a6c0898b010a0a319437a871f0142275c4ec869b0b7a5c9c61a45bd8cd21bbc3a596890b521c9438590e91de21d1c15e82bb278a4524af98251082616f43258dff1da21a4487f825d1db91d1e099870b22e24daca8894908a0b100c34d87050eb6471433786932e4620c2201c4030a0a1d1c40680a1131627bc8608ad10eda2dfa4f7d0c114bd262e40680a1131653f45db498b814214f41ef85b1191649e419a86cf0daa) (ReplayFast.packedGroup 6 0x56841c6842f088e19241f3828f23ba4e72217c761178e19fc5c8897512e2030414681330ade06ccad0838d0e165f449188b810cde113423e842f00e62b540ab828f0d62129a146d7d10ec22f1c33f8b91018215bc9188b810cde0a8cacf844d15aa080c14657d3818215bc1f28ea307263caa56ac15d0ec22f1c33f8b91018215bc312861712e225d4126959715aa0e4c7518bab14c6026c28f90f92d815f463b08bc70cfe2e44060856f218d567e15180c1088e567c324822f051956862b795a108860f240ab847d00e55f3e0608444af9b0e649764af58ca22bd470757cb9c1e4e6489c57c9894a221a9f3c7970f7e4f9abe3c077015d041637681050a4e05eabe2c0c92a96478c6fb57c39fbe3b8c25a8fd6a6df3dbc7bb84b51d9d41be87e836b26dd262e04d866120dd1f764c587dc88cf035c23357c189f2223c44b914f10421dc49a8965502fa15f2bdfc0a92bde095418d5363803a4d8abdec58527515eee0728416abc35784bdcd1f726115ede3f4883d2ce95e8633397a0ad1b0f4c43455b98cb656e25adc5a916b51b8e39086e2a3131cac8c454fdad1a53f2b6ec3b32db959060c49640ad1319acb44567f8e5259fa86bc72921ad576e23c95da824f016409356438cc6590abdac6fd224d51de37d9476ae27199cb8956ef8c8a5bbab52c5692d49466632d9198af670f3495957b1a1a601cc0228442a81701a430a52158cb646640f59214a56b196c2f5919928164ad2bd7cb5716de0e0c5a4557fae66037c0d94f798cb255fa78acf151ef150b62a8853b2f5e1d0c62286cf0c7e50b2bd7c5510c6218dcbd6d42d0dba14babd5c67d1a991d7e2b5875eaf531c1c34293610d6e1ad42ef82ad0722123aa0bc247282d5c2e380970aaf4f120c20d841727ca0f74a9b945eaf4b154cbd1c3df0cda14f462257a189061aeabcfc839107e220c8e0862b06195e762388440af370c8459257998bce5c8a22fc0d508bd5e5e8628afeaf2b453c42856ed8a022204b76578f9046210445b576f893a126c61f570dae1a4c22bacc6692e0155d629e9574a36346c42bd557f86d655faba3c5fd0b895d0e033848ea53f17ac94f940b23255c362f5970ca8db153425283e5211e51b42c69302ae830304795504387a2410aabfc44f2afd5cfe327973b8be651949139722ae5f019c24854818ce217b4a405727adea20e2b91c67508ae1a82b8fc2452b615c5e03e87a2ae1b4ae48c956f58cd21bbc280882310825b92b79c3610bce4a32a40d48123255bc68b286bcaddb1ee4447881f2dcb5bc48c956df8aae2162184c24706114636329918ca69f1c1c9a7437586aa0dd2b68c689088941d683a9360ad97179c8c956a988ae1a9ab4dc45d0ca61a9ab41c6730d415986067919eac9b19fc20156438d0a5c7ab11c65d0cae29cab02d2fb0af54d26344934896d70a5c5b555f18cba5b42ad9c5a10cb21c8c340824710d1569639182450caa21a25e9c45708ba2f4aa7bc67f22e9534e23c855d0b3552c6289866709060f341e2962328bd5246b9d9126a867011c09591e6a8430c841918a3aa82b11e44dc488b8a76222a146c697051950160e895f4a7db0a9c88e524f8906493a9d6c5ed11210a36060828ca6fb199490b535d82c658d29a7c39909e5481e3448667240d4d1622b857aa513199490045318a6214cc36a9288a24f19fc89351958d0246529a0cef31d9e06040c68ebf27963822888c53922214cfe90881590b314c2e31b863f0d6d4bbe38386910bc1493e33389b8a4231664ad2859aa3b3061c71151958cfe2d228b2c5592866167428491d0a297180c383868522570e442ef51118906166a87fc2a72b8543b62d0836b2d3542562aa9340a0631c4c35084f52dbd0dc6335914906e200a27b0c37d099523a603388e89e8717b43e94ed3a68a59521b8c37108293b461968eb384820a5cb254eb18cda14f43a44965908216844b2498987b626224b2c96511050996120829704c939163f18878858b1a441624c45988a1d0a6cfd1192611350e089832305ad321600b8c8493d71a144f54cf586d6230265ec5e70bc532e62f99660991358542f24c8580b2045a63fc5a30cfa42ca63ec067055d31ee330964698cb097472c4c61808e01140d54c5fa6fa228a62ec49b09f25bfa610cc211d39311636a852e918b17ac32d88c4988317ac5dcc65b0e8d2ede1de848e91d304ac0e497328b4f044c3dc88e88b4b0f4435092ef084d070e2d285a71a86002c3db81c18382013c0e14b9ba23249725bfc4a50a6e2dfc8764b8d849a50525bfc3df0a952bd6985888e93d7198c5dc49698796123a4b2c5f32d9523062f988c12819246ea5d811905820c5a474c7d705ad20363918245080517de1ef853d2255100e1e8964282c305d42b2914b28cd02864748113014205849ba815d066a246c20185f7093a147441c8823097213e457a90cb1881058648d880d0dea100c47485f7093a1c84050896512d22e6c27c81130972207c413914120ce206c44b914510b6146c6468aa7233a2e340b0815f0c520f5c5bf8bb723b219b42388689056a1ad43b285e70f2a1c644b5c2f9023d246e47480a10e1625ac8be911326ea0ae419a92a70c72095412994bb23ca04cc91f816d2236584ca8882fd186a00ec48d8bbb02262cb44f54c35a49a585427795af0bbd2ece2f685d093f7))))) (q (q (q (ReplayFast.packedGroup 6 0x13e41b5927b25ca4c5a22dc5eb08b560168fb927a9ec304747b0540986725022c01c26901a2098ac00c0d901a6099abffc1d106955fe636b86d52ff15ff636b95e8a5ef450497b57fba28a14b4bc957f9a2360bd438b888589ea2214bfbc50101415fd61e992d0afe7196c8404d9f9b3e46b2593c67f0d022c9abf8c4f5089a167aaedc3e52bb556ce1e895b2a7331bd4553939928c95fbe1788b56a71313dc9c4530387324d3c9819385026245b2bf6c295051d410e1b59042afd7091c2ea5297a52e4512bf4c82110895f9e24e836b09795f9636a86cf0ab213cabf1c54b20895f8627b856920995f7e2df902ea16742cc8a257dd88ae441c44f90a2afb71b3ca1157d9a1fa47dc39857d789ee3f7abeac6cf2ab9583e22b90a2a0d741ac2b5960eacb7228c42088a510c21bdc36b86cf0ba6596c38a57d18d16435ab9ac6810e9d5c3ebc088b0ad570f0411a8614a1eb58dc87a927aacf31b5c36796788bbb4dac2ee905aa8f31a04455c24706720cac4559782a863010c0209476a7ff00bc01984bea7670e4c27952c7a57249ea43bc6f7258e21da97fc68b054e1ae296ec6f70ca217b48bb52998ca25ae4a3c9106a37f0f544b84bc78abe1d725dec6f527662a9a5a5c6750cee2d2a5dac44f07a24b725d5d457154d2e7e5538b9188ba43225c0cc8d28624dc2597c5010dea4bfa44dc3bf073d15ce33993ff232d0a369508223044a1c520c8c573176a0a3444d8b8103225e945d541918ae62ed4597855d03220f545c84b2f851a15cc5da889b170214fc82841918ae62ed40c88b9f0abe15745e38b9112e319fc968489b83222e7c24d828d09f2226c4b88bab096e0dac5de86690dde22dc56ad299111d298e1f2974092e30a342b98bb50a76154c29894bb2e6a298a44dc191173e15cc5da828d103e419c44d8bab0aa614eca168bc724ba2e4444386eb0dba431c0e892109137207c8a08c8c908f198404d889a8ae706445cf8971108e2e4456a86892d5615cc2b48bc717561bf4250926307a64b4441c91410d0220bc4218b2f01825c3c263857b06fa1134be78649237d5c3e0c884fb173d5aae2bb8191237a2e7a5e1c50d20992b564238b9103222e7c5e196ab15aa210ab55c971178611740c890a3173d59fe22790a2908f25c41e8844f03222e7c14684f725ba15ec5de88470cd22f16377978e95ab419c60e8ea7178d25c62bb8191173e126c4b88bc709ee2b5441388970a562f0c5318113051a06445cf850d0df2585c70794651e260bd42f38bbd023252f41a79125004656b24b8c97120ce0a345c0866d03222e7c37e925d0e9e465c5c88681178611c44dc8b2e92e306445cf84f70936207c56a428d978a0a345da8191173e13dc5e2828d176a59fc5e38191173e1bf497d857b089a5aac44e8970ad5759fc5e38191173e1bf48a0906724ba1d3c5c886250d02214459796a5175559fe5e2828d176a06445cf84fb1d4e14ac5c88bc30de7115c32886f2851b0a345e395a18abe4f62146c191173e1bf4146930517550a36531828d170249ec451882303225e345cf50c782520bf4176428d8aa614e482842018aa6491a0c8c191175608049378bc7228a20f445a828d12eb1bd43a7419192ea2ed486381912ee1431ebb1816f14c60464b9a4975a4de25d45e350b98bce4662858d14502261274a4f497584020a3437a874f115e453c4ba9145175525d6100828d0dea1d3c45a877112ea2f142fb8b81089e499a56ac4b90226298a4bac201051a49bc5e3897111462274411914120ce1d3c84d86c317565dc453184f5216125c69968a6290db0934b3f420184022e421c6d11924f50806099870b0ade25c44ba8201222a45c41c986eb057a0aec01484ed017a06d40d9815d1d4606dc5d5838d03a22ed21c6c4f525050806099870b0ade25c44ba838d045a080488d86eb057a13b427984f5072600a405e81b50366057475181b7175607449418bb4871b25d44b884f11d4e2f1c099856f051a084400f802305760e3488284eb15aa06dc436850922ea2ed256ac1330046007c2b7817b035d0e36385813305da25d44b8856f071a21b40d980b905fa01ca436c70b02660bb42b7815500e6073c06e81b502f6145cbb844f182661c2c2b786970182431c0d98ad521720824101959f273a13c4276808d071a1bac147886d05d9567e0ab8073077e4b4e1e48442a17315bc88a91712b7a0e4c12893c495ab030434b80eb01d242e20c8c1912dbe2f1c37a8ad51702511c29f8bab260a2f1256ac1912dbe2f1c2c685090a1613d41f792d315aa2eaa969c53b25a506465e1959f1702194c146819124de14ec5e389731755567e5e1853f178a19440c852d38dea25c44ba8bc50cba49ec45188410e26179c35f819095ab2e0414689738dea5d4a4b7d09925a506465e281d1178649bc5e385590e3e1bd4099968b036605740439107114622748a081911756127428f8629262213d4442842f895205ea0c8d10711462104bbc88a70f5a208c45288530aee0a344b9896f288e5dc45c08a6309ea0cc40898713097e06440c985fb0bf20b9cb55428d851a2f0c3398677178e1d84597428d8cde0a3459786812e1e2f1a146c761178e19fc5c8828d175610bcb52428dafa2146414684a7803e008c0bd428d851a1d845e3867f172203042b7866f12e225d438581330366) (q (ReplayFast.packedGroup 6 0x5a8c447888d229e419cbc98c2b09e256145b7923717f209041e996350cc24572c1cc56f185660e4c36570196360ae491f910d045a279c0ae9473063e277c17a870b23ca519c09990c7067e0d0439988a3113a210483386f52d4615bcc36907718255a8e0d987170e2a13d42f384eb0d7a03841de807296371d34886923f045a51cc15c89e721b20bd409996a319324ff455c833f0682156458d81b305b6044c9348e0904ba3b8ab51d10d247e08b4a3982b913ce057418f9467067e0d04a88969718e25a8c2b78aa7307230aab51cb1d026606cc9348fb11fc6097472d56978ce6588e3289576abaf19448a95477a35a450ca3b53b5a21a05440ac89df247e08b438582b923ca04cc8bd89e72df609542de52b59eaa388c12e8f588b7b1c2c10696150b7942567bd904b0af2411283ac11303d63b6a4fbcfdd1f52097472849e791320afc10849df8572519c46a876113ee279c099936b13be1bec33c8b2d13c641fc18f8511123127de5968133057223549b5876130ea05744fb88f312022424425c84b235927de5968133057223549b5907f0ec261d40ae801300ca443417a923f03ee1c2c19f834122460e7483a92b313ee61e449749f793ee07ac84a52b3806e00d401c8edb215f38ac0c48f54a12b281c37a9076a0eb00e401d806520ea4acc84a85c6a0eb198c84a970093ef286c51389b10dee4ad4845867b141257e44528a2510c2198c4fb4b2da34a235601b8011007248fc886822d05ea0ae4a33821125ea23544a088c312a6243c83a894f066a42bc3778113165a251a83ac6f50cbe422c8a988a3126e210483a539580c2017c01b803900ca242484b8a0a9b4715640e8973291ab4434008923f045a084497a987502ba0ae4a3388d5123224bc37a8da320ee24aa6d1c011247e4434116821125ea24bc37a88bd0572519c48c90af0daa2214089849d276a5fe246ad10d002248fc116821125ea00ec15c946702661c2c1208da3063e422431c832f272a42bc5dd909507320cb448488df11aa23b438f86810dea0f542d0865b2d2e5fe29cac32d1201368e1208011247e4434116821125ea458cc3a815d0572519cb11923d2bae279c513908b113a45049ca93931b461264b51539582661c2c9ca5623a21a004491f822d042200ec099870b09820cd48be8639177642bc84a8ce10732017c01b80350056003401c803b01860b947488ef31e523e648008e3f201e031c09b886f04420ecc94755d78d021c7c120910d247e0ae4a3381330e16368c9cac011045a084402f803900761bc484a85d90b8a19ac3318549055e319284ac6d500c2019427797e50a2d368e008923f221a08b4108805f0572519c099987d1b460cfc6328545212a1522632c03500723ebc6328fe0a12b156484a97329b4748fc886822d22c64e4c008821130ea057402f80650572519c099870b2112468431c864930f65c04aeb8da30a8a152424193949b4700dc01a803b2c8a10746d1890111be2344b119646b0fb0d040e88545201561ee2ef936109c25ccac3ad10d057204cc44c83170682017c006985530e950d637a97f725ee50d2c3cc91f2e6e249ac3bd7f70e2d61d606181aa98bf317c398509fa78a427ac39c65d0bda51d493d548d894a5232c38c6fb260961be3b5927aa29b1a24025804507b64532932d265112d61b633f8974b0d71a3438096c4b0d30f549685741877e0f242205185a30a60d4ba058678d120f94c32c569088157762428ea32bb9618e1989826ac2704cc2b7913d057e0954b09924d269d618619a888aa53f1bdc94f585f866a4a9ac2ec1131c11616e023804b09e561061b59840b0b31c2c15d86ecb0af04f43d158558ade06baaa8c04b2aa1614e07280ed27dd460e19a918310596146286904a9e1f044c787584f857246a40d2936ab09b1c84a1286c70ba9612e3618520b0930accad845a78e4212742d358478566350c17a9845866e0d2ac21c55320a161060898efcb07f1b7437590c6ae5f166c90883c92e5d60f62ab93d8b07714942a05839915e453c9e6563f894258fab6bc3db2dad21f63298677052e21f4b255837a10e0c32bb5c5fd2ed560d61de839ea21f1bfc88755ff89361bf4aff5833a832421cbda5831893a220ac17c3e7017a112a3f0c297231910063f0830c87f7100430e83fab05b16ac2d48610b05747f48cc5829a38a0842c13c6510e612fc62d08723048a2fc23bfc5a10cb20f443bf582582ba5d5a15fc2bf04a645eac11d51724bd57deafb88ae85b70cb49b9811311461f6416d510f8cf6443ac10c6fd28f530d615c81330e16584c8638c34b03f044c16c581d8cba4b3ab49c08100511fae3949692861f1b2c36183390fd60c3ac0dc1af010e06ca239c47329415aae0f785e52d561782c0cc15d22824f32263c4c7233a0e1c224811eaabf19ecaaf5817af8243babcec3db2f395cfe2958c748beb1bdcb9f436986d217d42da58158bd6224222dc6f9070619ec22d50ef8df243bac09c67d0ba15fce2d097f2ae1b1bdcb865811a1fa47f444a850123261b0c940580f83be095abdcc6572f7216d220ac66709060f7c29c8414b01b12749405805b00a43f2c05c6b50d6e03b42475809aa2e000a966c6f92599601e27c86f925e14ae695c87308a0f179c1be970a821f141c08784be91135dc488283bf1111440e8819184a62f) (ReplayFast.packedGroup 6 0x3e6a7180ad1b6e18ec32185a90b560df407c9503310611146e58a85150617a4c448a869a9716a42d683791b8e0fbc2099557196d1e3e3e1878e8c1f16a42d5860e8dc30eacacd460f8d66183a07cc37d29c602b431d8643089a111407c8db70b5216b4a9b85ab150a16a454185eb1a9503e66db98851b6e538c321837d0c7602b4226844501f256fc0cd86db0dce13a40cb8d1714f903e66db837d0c8618ec056844d088a235c01d924901f21b6c05686e70da6235c374803b0dc249442d485ad06f256fc1f7819f09d229f427c989081f30df436d86e70b5216b4adf80f909de29f468b988f0b0e0de454083ef09ee62469e48cbab11f37442628d14b10f126c25e58818bd21ad454354e39b6e6204a7198871a8e62362d485ad299d621e2d485ad1956355cadf8d4528c254dc69c87111a95538ec408db70b5216b4c4395bf29c654dca3094a8a8e737aca398dcca9c736dc056803b0db61b9c37486e10da6538c928805d2931538e056803b008e538ac45c5a90b7d622631d86330d69621e6db988581c6379420980aa878f18ec2d486330b56182c1e386bab10362046f4531d8b5216b40408413263a54d2b49c04702025a4ac41c3c3293162060cd8d4eaa0716a42d6953681f703eca819498813b4f1c04e587f8db61b9c023804b09dd4ce60229338a9b70f24a6d587d81f244fac1ac633306961e620695a6b06b1b4c3a15493808a524abf2c5ab0b5a60d2b49c5af0b5a00d4b49579b84560a0c8b156ef911e1c4ab51c07f24bd582e10c81f8a24318ec31997e52242582c35b51218c6648044dc822f2241475e351912f304d36966d280490c7619148eb8da58dd23692a49c0370b5e16b404380fb00514f3e0be8c5ea76f1ec40de51eda3da5e6c5e653a19a1634642e78d0e8d871b0c51f4f959f2a34fa9cbd39707720edc6e15397a742376290ec5a90b5a524a7cacd350b9e352a6bccdeb1af2173c6e04da59b3a22626d0cdeb1b6e16cc6b44d9d82da05c489f46c38d862f341998a688d870ca41938ac286371b4c361831b23463674c3c823b22424e5a6cec63b0c661adc9e797b2981f466460794189b37548c0014d6f879a0f1a6abd21d1a4f06240bf8ce299a308ec89043c7847260b218dd879063608ec361869b0db618ec32286e90b5218cc2d5861122420f1c6de83c1079a349c9cb90891f2a47b46ab8d9d1b42366c02189b90d76582c1a28d6f05e634f410a93b7084a33440d48da4a72f18ec319833f0d753e56c3c8dbd0c8a16a484496ee863761e47ca86c306364f3c9cb8da6863761e4361831b279f18ec319833f0d6d0c6ec3c8f950c8a1ba42d48da71b7a3594c3e93cf06365a8c8f6c32f23d961f67ca98791b7a35946d3864519820984592908923d94e5e6de9396878f16a42d5823b078e1842becc6572fb15276a4e8d02a5734ae438a587b845e084290ed21d19c961e636197b330f15bbeb778bccb0f31b0c36d86e905d618ec2d486330b561aec35b83cb045e1842bf2c5ab0b5e5f92116c2a704595f9615582a7042148fe153834e9f2b3e5491f86c32f671b6c37482ab054e458c175577b8db61ba488d90c70a295cde2f58b1e9f2b3e5491fc5e70c661b0c31d86b69f2b0bd4b9b86c30b5216ac14a833f247e3e5458c832f1b553e562f58191163e0cbc7ca57378b52325c2d585eb19395bbeb518b250642355ab51cc9703d62c92a78c2d11ac11b0e36194f116b558d6338867518595856159832505a9584e6b48d8f04ba3312b05c22f22c557e622e8b10a9e317cc2d485ab2c1551ce34f8d8e9f2b0acc12281eb2482488c16a46c38b5616a430586c2992b0404a7846c38b5232542d58c9b0bd637aa24fc2cf05a23e521b6c841104612e425f86c3093e0db438b87f705ee1dd2a28c3312aed4ed6a9083c909294e4e089890893df09044f7512b8c0644aa91fc2fb0c66191431d9089067e1adc35d9121879660b2886cab70bd62af261ac11315852c6e2ab875c93cf2af42f68ac08b7b033c09f818903790cf630997b307961672116c68b224104968bf923f024a08b415c813326d6277c886870b23ca0cf418b961306825a2c0d580c300d616f408d96fa8b7b145c2de433d824a05b419e45a79df23b8c13a8e64867b277cb77923f041a1c2c15c91e5249a4e4c09996152fca00a42de822d26d630d428b863f246908b64ef870b05724794886923f026605649da817102da16f2092d23f221a08b4a39833502490b6e37a97fa824b2c6c886923f045a51cc15c89e721b2057418f82f528ce0cfc092926f0e66229c3d6977b16122a9408982db1dc609740c94125a47e4434116947324de2c6c15c89e721b20c7c17a94670266130417f8c9d18f22b0c2d186f70226169c75a8ef9056e04943f8833c96370ae491f910d045a279c0b89473063e277c17a81f70e1647940998b1b0df658d4b9b95f9291e514438b871509ea179cb5186d5249a07743998c932c325fdc2ac84eab0eb151482858398df619e4b80c65128f54a3e437803f251d5a8e277837d28ed58d658d82b9247e4434116947313be0bd438591e528a2431c19f86fb0e2a179c38b86bd23ce5fdaa28cb1b23ab5144446515d8792475258dc71f057248fc886822d13ce0574a39831313be5bbc17a870b23ca519c099872b16365c0463890c7067e0d0437a8b1d3072))) (q (ReplayFast.packedGroup 6 0x164468a4ca19a8a16446e84c6780020d843218633083a16446a747bd81a2031c02680010b5216ac3de8ccb1a6e34fc307979b098a3e545ef836b18951ef62c88de488cb331418ec0d1018e034c026831c8893331406880c701a60134bf2831d9a82335c9068d8283f70ef4a5541f1868a522a026c0530002033c06481f1009a5344650860f2f36330465780f1196a0d4c2e7831d194e319c65480f703f611941c48449295d11960788cb50982131465f8cbb0b120f24a0041fb809a033c18e8ca700a653440648ca103e25e6c657860f198203c465a85cf08ca00041a98045018a32943de84c519760f240fd4c67834e32fa3ded53f10dd119600085a90b5600e44ff85b319590c7602680cf019232840d48cbe809b07c402696a329d50136064804d19bd07ee8e9948a81e310d4666404d809a1b6cb4981f10dd25e6c179404d808a00d403f913f03e25e6c30785af0b524ee402680c50dd2119465880c304d60c7465b8ccd025a03c400086430dce16ac6828d091a16343c9d08d5903ae0d4c0fd81910a6a319c3de4ccd8b5616b42344cb783e201fc23280350c1e3464c3e8cff0b5e16a49dc8d6505a6522419f8da6996301fc0228035227e10e40db812d035d319e00080330b5216ac0eb85b30eca059c633460f8796183a232c1f100fe011401a913f0b5e16a49dc80f11ab211923e0c353070911960f8979b009e01440628d631aea075c23280c304d61f0408f4465887237820f8c0d51b1d03ee1d4877a81f30eb43bd40019b6e56fc6db85a90b5a54dc6db8de50b5216b4a67800103e2119407d800101f208840f88213044a32dc02882e1196132de6de8d52996316ac2d7821104d65e6c6de8ce7195a342466697c72142539a232cdbd1aa103e607d800103e236dc6f2921d01f2533467f8dbd00a203e46db8d512cde3594135821d05c2362c68c979b29ce33743cc97c50f1a34bcbe3931d198103ee00081f11b6e379490e80f90b5216b4a678dbd02a216fc6a890db05c2119465894cd198203eca814cb19b7a35441708051044262046568d5b1a12347c2bc817f23dd11966ec82211ac100060f88db71bca48749cb80f90b5216b40008dc308ca533c0a88cbb21b634b4aa290991a25119600098851b7632c407c8db71bca48746e180d71bb216a42d694e119ee00bc9ed87b506f2104c2328cba996336dc6f2921d01f206dca4a40019b6e379490e80f919b203e400081f11b6e379490e9397310a33ac65881470b5216b4671802f0eea477c1bc8db71bca487407c85791b92051c1f78413196e0624a779557034e335a671c0f9000215e40f88db71bca48749cb988519d6051c17a85a90b5a532ca67815106f2364c6918cb707de32563ba91df1a9500066db85a90b5a538c6db8de5243a03e466c8de51b6e48749cb81f1310a000467580f9028e0bd464a8d111a4633143ba91df1a96338c67890d91a51338e90e8ce302a2436c6984ce399e6338c2128cc7034e33f2688d88d1b6d32566f28db7243a4e5c0f8988519d603e40a385a90b5a00bc3bc87b508ca533c662446581f206240e3400199d603e40a382f51b6e487401d85a90b5a52641bc805d00de104ca688d230eea01548ef87f308ca36e465b8d4b1b2634ac0c4809f2aae000466b84c5192a34426a5c17f2a55348e018802d310533ae6b882e12959336606294eb29a201fca9a4cb19b6e16a42df80f91b6e379490e8dcb01ae53340a393971b7e010c6588cc1005a03ec8f44cb19b6e62346f241f19b6e37942d485ad19b207c465894cf198132c66db8de519b207c42d485ad06f2104c65d87111961336666c8225044e08846bd94dd1aa933666cb8223043e362ca6e8d6483e3352c07c96b31b6e379490e939703e203ec07c80cf005a36dc2d485bf2a9e36fa07dc0f91b6e06240bf8cff01f634ba0f8c0f91b6e07c466c818902fe33ac07d8d2299b336dc6f2921d03e2352c07c80cf005a5acc9cb988b2a9e36420f8c0f9019e00b4b598db70b5216b40f8871119ee52641bc85bf00de0fbc6dd90db27b634b43c2817f19b1364e67990db1a5507c638881f09a9703e46db8de5243a5334a7694cb1a9636540f8cdb70b5216bca4c807103e253c26a5c0f91b6e379490e94cd29da532c0c480cf005a5acc01d85791b26089ca7798851b724f6c3c28d4b2932335c02e8c9529156216c458db6a9df03e40c48db71bca487406794ef310a622c6dc588580f200b42d485ad27b61e14a71809ea9db03e4067802d2d6636dc6f2921d0b5216b4a4c83790b7e01bc1f790db29de01e40bf809f0f0a53b49ed8dbb0af236e2a76d881044e53b2051c7830145524e11d90aa99b3027caab807919b2524c6964d5b9b7a35446ad84c505c23422c41ccad1b7a32c2c40c2270442364c6de8d5eb0fb011cc3e4d71808601046b856b3828e05146ca566f8426458c6a8559bad6637daa75c0d729d5540e6978dcb1a3259bca79cdd929e636fa906d79b2419538e1f78378a4a35e6c36d86e905e503e607c8d4f19be06846f44dc78d6a530207cd4e301f236dca4c83c30b56108487885ad0b5254dc9288dc69973193c65c5251b11252926e3cdcb084a36fa2f4c63b0c6633441a286b6888b35e44e040f9a9c603e46db98831b6e16a42d69537015a18ec321988b088a36fc31d85a90c6616ac54298811505) (q (ReplayFast.packedGroup 6 0x51ea657c5ed13fd32b616982d12571329e33185c8994316844414c6783d63892620c65d2b9d2f1e32897dc976f0cb40b18c42965f00dc01a80391c06097476a48cd86d626623a3d35b119a2cbc4c182b3066e0c7c2fa8a09272624bc32d8c410e8e5b1c50d4b2fa6b6233452fc98314be00dc9c98ef2963737fc761817f1d71297e190892e899b030426649d792da17d44bf496f8dee17b48c948cda6b641fc18f824f22fa289c4979393252a232645188232caa277c4e8409d80ee031c04e97c691333a6c4dc48598b42456c3e292408f7b00e401d866b0f791ffe8cc832113ad1ef630985c48e774b1c70746e386d641f2368c76d125d17d637797588bd3012402386eb0dba0bca2dfc049008a192431f8292899b1a5cacb829285c70d4c02a880105c60e12233c0df2ee90dd61dd837488cb05b41608898889300b401e94b684b31a7c1db92a083fb08ac17441fb82724fca078d1e103790316847856102665dc406090f680a303c452f81fd14d207ec52d825914b2112453386ef00a2298484797f714ba4aec0628a568893112422dc8af0ed6422c515444983fa29a437a81fb14b6096452c874f235a1a040c8918114810db637a88b11082464a0fdc0f114be13dc0fe8a690dfa096452c81fb14ca3074458884127321c4c53085ed03221a3c1b641fb8d3607f453486fd01e2297c12c88c9119a07ec0c891ad116222bc45a88410ed61dc438987170bd617c42f782f914c21bbc533927b2146119c59741fb81e2096452c868909820db453081fb2612299c028985083f707f453486fd0dae228c44e884120ce1d3c34081fa86db07f453486fd0d9e1bbc5339781063b228c45892f884b303c452f825914b613ec224831d14ca0db40c8444981e2297c0fe8a6930da22d43b882592c1e296a1b6c1fd14d2096452d86fd01e2297c27d986d1162210438985e70e2e0bd441786d70d9e1a142ef837d280e133212cc25903fa29a436b86f530da22c4420968f0e2d0c760788a5f03fa29a446488cd0df661b445888af116a21043b587710e2e1c4c17c85eb0bde29843778a67165e4b84399857b01ae0b3c1b6425981e25fda0fec0f114be14ac53297d514ba5f6c8328a5881e31b3c0788bc714d104260e8866308f2459490b40f181e229843778a6703fa296c37a930514ba511c52b927b11462104bfc40f183fa296c36785b10de201440848a65145603c432d863f0d121a2c342915f14b20a640c88a5d048256e4371884e83fb13e412c81fd14c1096627c849b04b21bd438f86d70daa1b3c3778a6728fe29749238a5724f6228c44e882f10824c4483396171c1e168c92e82f50bce064452c89b71ec20bb212cc6f50ab2296c27c81fd14c21bbc53393050aa629720fec5b127321bc453280f10d121a1452c845b032107eeaf48a4083e3608cbd041098be628ac8cc884f23fa419c44a8e0f14b62c6c5538a6881e31bbc5308a2b0cb607ac38f86650b4203c435d86b7242e5e8424585e72856296452b9429015643f433f83d106d6213c7138f8704b2456a078c6ef14c20144515865b03d619943a4831f0da61b4414a9823054e5e9c14c8a570482484c9b8405180a2297c39d86ef14c21b3c0788a5d0a7a295cc0885e70bd617cc0c88a650d0a601c2ef86b70d6a296c1cc80ed176d03c6bfb8a5f0a32150c24e87210b421b3c0628a6901e2296c37c931110724514a118a5881e31274390856d14b2451441c93110dee47140c840c5893a1bd49cc97fb25ee299452c888d2d96481a028c6ef14c214ec29f8a5d14ae014496c8c8d14b620f42aa8557116a2964c368a6880a31bbc530853f14ae0dac39d86d50d9e0314028810901e25f7c274410994c2295c1b585eb0be606445328685285240b2028c0c50e761bbc53084f50212163402885eb0be60644a1b8a64821313d4062873b0dde29843678a5f0a1a042453486f520aa17ac2f9819114ca4d84342912b14b2602cbfd853d14b9042697e8859219a064453285f514b103163778a610daa1b3c2f380f1018a29a437a810909ea0f3402895af00da0534389861109e622341cc90672f262962084c6ef0bce03c436a86cf09d213b42df896e81e31bbc5308a5b093613e49408a570a7e2f0a062d2fd10b2182a028c53b0a7e2974c068a56809f0f24bbd4009a916002402795a7081a49a402883451b0e032c66d404fa916014400480c5009e0d14a6c8ccf019a360a062c009018a00740014051809a01446a080cd01b2332c9288d3680a30024028804d2b2a351a028c00900a2013c0d5405388663332028c051009a002400e8d591a8d014602680090dce1ba46a080cd1996013c08494612915013e01a85af0b5a4ce2004ccc5001203440638ccf009a34dc0d08d888013522c66280c7009a0024bcd834519950026a4581f10c1e03c40fd97e5009a013c029805100020c741a28d451a6a3e5469f8353098a0e24aa087ff001207f218ed48b009a0d1468341fb8db61b9c0fd84ee83e3331406880d3009a35040f88d8281e333140698dcd063a03141e4844901e212542f4948a81e3119466280d1018e333c078844902ae0f2418e86db0dce10e4279850e88cb07c4224c04d1a9d0c76662804d08920c742c9858d1a8d112666280d30db61b9c22484ef09da15546668dcc88933314026844908ca319c65087bd1a0e) (ReplayFast.packedGroup 6 0x24421b4c00f121e003c146894f0bea251c01b803920ea230a146c00f051a243c84588a310820da449d894686d300dc01c81eb1db6003c08988c2851b0a341fa89370ce60da414b91310bce572445c891313b651fc67b4913807200ecb5648b986d224dc3288673052e0fd41469109114a214c353844d006a00ec1ef84190c725b521b4c937261a24dc1b489df051b24dc328828d1172278c48848b9851a003c487428d926e1944007802b122622e449983292efe229445191fd0f96210449d828d128d24ee00783f5007200ec335897f0b8a179c37a97f91c1e24ea489c3f5126e1944339803900763cd414b908b2b9222944b688530cd6579c2e243f5926e259c34d800f00be00dc03183f512260abc4d689fa87eb24dc4b3927b114a214c3e586510ce61a6c38f800f00be00ec031895f055e22f41208297065e1a9c13383f107ea35fc434495f926e259c93d88a50f96044c768895f24f6228c41189df2caa245a4fad08b2b8a3b424b3c95f0572003c49a927b1146208c396806100be00dc01a806300ca243ca4b809b0226380cb2a854928ce24ea4afc9370ca219cc007895f1266258e192957692bf24dc32889e3153627d44b3896312be49ec45188232f1a232a4b1c1d124f6228c420968b02ba43d44b186f514292a6e49b8651196527d649b8651001e4c344fa8a9b126a32ce4f18956953724dc02f80650d3615dc24b872d001e01840318a9b0a9632cca4b4a9b926e4c344fa805f00ca1a6c2bb84970e5a2a6c2a588cb1967044c66d4a9b926e19444f149f5926e003c60e89f513be24ea4fac937183a19443398125130a49ec22e88a510a61a9c14b891693c70c948d7493793c627d437a89369393198c4e449f5915e1dac93d89f52116244a4fac8b50ee222bc3b580350076199c399831f245242243248419089a120c93380a0926f27d4b9a800f006a00ec49a971330da24da4fad73513e92856007806100be0044031806502661294bb888850a2e1c5c6d1946d05ea57f24fad27b113a450445187d91046003c030805f0022018c03288c30226595449d88d5026624ccb3a82b31282350cbb882f50a2e0ba46d1946d0421278e494865f065e003c601894c939300e401d974691e7044c47949ad8226234225ec36b0979268e09982e8932324ac2fa891e92ff00e401d866b0b91259608988fa924f19cc3514915939204944bf4747849e4fda25ed08b23ee41f21b4cc1d122d003e48a84bd0e8e003c01a803b135a367c452889d23fa419c553986d06d2179c1788a0f134e5c4c371899086d31d1c00786f5135a228c42088a523fa24546cf85a1097a1cb438f969f0e2612c444182b12bd23332146c3691082091437a871f056607ac920977912ca600c14649158e8e26b444e9067235a1d1c4d6889d20ce61b455388a310821bd449389150bce1c4c4d186632dee269ca0a97f693471d1c4d6889d20ce2a9c48a85e730da228c42089ff1346383c8c089ba935b003c84584bc924f1d1c37a871f154e1d3cc368915141e18844d485e7196e46044bc8a9b1385245601c803b05e2283c4ff86630b8912f63a3800f0dea12f445e932d114622744209067057246b4af48926897b003c25e8325122112f63a3800f0dea12f448a89958ce65c0248ac00f0e8e1bd498280350076244c48c892907be199c927841901425fdc2269604897b1d1c007865d2aee19cc33f8679122a24a465a8926801f265400784bd12261d1c37a871f234a339c48c8911214e22f24cac92b001f336425e89950e8e003c45889ac801f336425e89950e8e1bd401c803b00c6019440e8841001e0ac4af48a152b72281c3de866b0b8a493c4fa400f99b212f44ca800f12fe2104659890102260c7c3ec824f0e8e1bd4031806505b207ac15c8a07135a57a42d487bd115e285434590d72cae278a659ccd9097a2654007907f12fd003e3a386f50e3e00dc01a800f05fe091419082b3135a22c44579085061a057448083371966044c85388831dde278c24d8565139127d62f3919313e926b601a803b154e61b451097131359339e3368035007633aa66cc5f5097a1d1c38f8035007633644c686f50cda339c19a88ed12da429c4ed8ceb87be14f420e4ce7897a33642fa898d20fe25b4190913500c2019428b97f7201133663a38061007201940f58cd911a22eac47d924f0a2e5fdc7d54cd9806e00e483a44bd99b217d43a3871f19ce1bd425e8ce70bea33ac4ed876d123133ae3a386f50bea1c7c6468839104633ac853811312da595467bc9df137533ae64688391046044cbf344bd91da237c2d0836b093a32345c088391046220c16584bc99cf339c03080650a76145c01b97f719d6044c7894ceb8bea00ec476836b204d339e2fa8037007200ec673836b1f423bf40f581131179339e01b8035123e23b4671c09b0226380a66dc037006a00ec70196711df9336666d8cd91255336e030806507de00d466d85172fee337e2a58e5299b700dc01a803b19b613e44e48cdf1c0a12d47234cdf8e8e1bd42aa854d135a278c66ec67f2ea5336e66d8061006a019472b8e530ab2144a66dc0351caa00d42c18e5a99b3026c4804cd7807e4a421c6c38d30d9333e01a803b1cba40bc1fa9048999b28544938cc183d6578265fd07b1977424cc364cb7849e083cade4cb5841e030477a4cb18cfe)))) (q (q (ReplayFast.packedGroup 6 0x2422030c02b0bea3a9c51286d100c227e449780130056289c328800f12a619dc84595c9114a282442986a70d4611742f3891313311b46015800f12a618be14b892e80c3004c0158ea7144e003c4a9806100be00d401d806300ca18bc4cc846f07b61064497866b065e090484595c7141518be01585f51d4e2894009802b144e003c4a9892f13ea242230ac70523fd17d62fa802b0a5624bc4848013144e4e4c46493728beb17d400983368beb14ac2fa8039005600ec031892f0c2a422431c85c9272918560158a5e8beb14ac2fa802b130624bc01589090566004c513832f0cbe1b5c37889c927264dcc50d8c5f11465b8c17a911b13a117d601c852b005624bc0098a27001e254c030805f0076018c03290890c7217d450589c90b8a286c2f3867d1212596c9b945f5807200ac4978013144e0cbc90c43f1919a32ba009c0130bea018401c80650a2e0fc447688e7117a14040f58faa87e3004c03080650a2e004c050803707e115b62f989ee87e3044c2808f12851b044c2808f0c84ef3de487c9144802717d4396802b00c2017c031806504ee282c4768013051a5b7c4c689bb0a2613e41f8809b13210fc601b803502263802009c5f504ee00ac031806100be019450588ed07e2263430a8a03001e251c01a856d055e247c0098297013627fc2f68e2e8adb17d4007805f00c60abc632891e87e309dc2fa8a0300c6017c476800f128e00dc29f82af123e044c14b8ee084ef17d4007806100be00dc031806504ee525c1f886150ada24d429f82af121e044c5978ee08adb003c1f8894d0056254ca1689410be6193c01b803b2c4241bc1b581831dfd0fc6007802b12a650b44a0828d288224d213bc02b04ee24241f8828d0da226621f8c02b0bea00dc01d806300ca185451285f307e221649c98efe87e300ac01b853f27263c5a13bc5f511960dac13b9441285a230c46f427786d619641f7800f00be00dc01a800d002200ec03180650c2a18bc2b685570186124497e8211119a43f477f8db51c923a648128fc3109e259447983f104ee55ea466c5f30bd6283a317c06300ca18541b58061006e00ec28988cd0be6259431789c2919b0dac90548cba4de018c03285f51196185401b88cd138623644c285f3022614fc78b48cd80ca018428980630bea232c30a84f9119a19b401d80350a7e107431f95cb2515233601b8993135a17cc78848cba85a0a34b6f88d1130e261431e87210df2429c4ab48c380c200dc01d8065285a5b7c28989b3022618be27c8efa8ab71c8431740138bea004c032855b0d1a1c0497e85570b0a0e6c96a88bb8cca1aea42cc02b119912ce32d885887eb1a2423c854f28950fce1ea90b286d30ce443c428d8a7e487a015c3f507e60a3419a8063005601942fa86150dea0da4340800f00be00e415788bb1186247c2598f85065a23b2259c28d07e60da434086f500c600ac03285f50c2a0cd41fa805f001e0abc45d88c3123e00dc01d88cb1dba35f42598fce919700dc01a826105a637f2461c0390c9e17cc7c5943b059a3f4245dc8bb07e50fd61f9828d07ea22ee9ba815d00560da4340800f11aa05d44e18c1f13c10fd61f9828d06d21a04007829726ea057446a8175122e307c48c428d80c600ac03283f30bea185437a8369051a00dc01c88bb07ea0a5c4c889110be60ce445c95d9059a0b3c76c48bb8dea00ac1b4897911720c8c47d43f580560da4146800f00be018c15783f51322502448843f580c600ac03283f30bea18541b4828d07ea275c2dcc33918410fd601c85f303d63e2a1f9c3f507e600ac007805f0072018c1578f8c87eb0a340158a2107ea0da21f9c28d005628841b483f307eb0a5c49543f3851a00dc01a83f31dc638c449582611fa60b442dc8fcc87e700ac007805f00c60aba015c28d006e00d41fa802b07e6240445d825d30b922ee1f9828d118624021f9c02b07ea0da4146803507e622ec12e8e3f066a07ac4eb83391c8522ee1fa802b07e600e47cc83351176230e01c803702263b6a45dc3692a72232a1f9c0350072496a015c3f500560c8419688cb07ea00ac196831f06d200d401c88bb07e61cd4af588c305a63e3471583451eaa04fc87587b10f26539c79182e11f0209ec0d18e78918700dc01a80391db6098470448bb806e00e416682cf1db50fce01b80391f260b4c774402b86d21a04146800f002200e401d806307e600ac50386631392171437a85c90422179c36786d711720bac17a8715111a419c89c89148b7300dc4808113067e3b8a015c28d07e622ec1b483f5048200dc01a802b007207ac92087c9103a41f48cc83b30b723e3476d8e2b067e0d0c7c992b31eaa050411396608b7300e47cc43f3806e00e401d83f31b523e64779900109671c7c16882cb0dea12d425993ae87e70da4146833507e654e44eb43f38e3e0da434083f504820cd401a80390076196c2dc88c303d6216471583f31f4516e60078011001a0fd438f83690d020904332833504ae1c9432d8035007200ec0f588591f1a35a41e785b90831230e1b482410d02255c92083390ea21f121fac6f5051a26442d088c312220fd41b4892b0d021c7c8d186d728b624cc89c8b2d122d24ce45888411232127498884f92ff2245a461c36905661bd49de832311790fd614683f5125522e615993bc87eb0c7c1b483352a72) (q (ReplayFast.packedGroup 6 0x43bc4de9575131e11741fd47a78f4e23c23d5d42f20f91e9e3d3832d12491e9e016802f0f56187c30e8c890322058c0c987a722821f8c2908cad8d960c32644c7ab124a2524509865b24ea27f23d5c02d005e32240c987ab1046325624e96b0991305740b181911292284c0168031005e0cd418b83190562249411f8c8185b2488c1344949924a197c4788333005a00c439888a50f9609a41208949048a064445387ad005e5afc0c94c65afee4ffa62fc02d00665922132c02d00620992621c53d1915109e07b816882131bfc1c1867b07aa128485e8426801b00340844c21801a45725ddc00d1b492d2e0068d9c965f0034aa84b2d801a427a54dc00d2bb9298e00696f094bf00349814a27801a5f4a35fc00d0d7d2896006959e94430034bd84a1b801a4d2250ac00d2865283e0068c88941700348b24371801a0dc2504c00d2149281e00693c4940700347514161801a05821f4c00d07d127fe00691aa93f70034b334179801a05e223fc00d08fd27e600691e693ef0034a2a49f5801a474a4f8c00d2185278600693f493bf0034a7249db801a42ea4ebc00d27392746006924c854b003415249c9801a49224e1c00d23b926ee00691c89367003482f49b1801a47424d6c00d20c126a6006916c934f00348a44893801a224a4ccc00d21b9264e00690d2805300340144073801a01ca4c8ce3f04ba3e621f6c08f07d913c600684f0931b12ac25283a293134d6cc144987801a0f248e149858aee50d222fc65308bd24de33b893681f7010c07d49838e4260c20fdc0f703f51b8602186e092ff1964b6c49798ce65f2a4b6c7212fd524be344892e8fff09143ff4967867e5eca4b2c5af30b10c3e340830e88e70f6c23948898aca22224afc32118851f0632c962a87cf0e9c3e0403987ce00e2233c28308cd255e10a955492a715a4531494f819237da4a6c6731695252e06397c6928f0af4b7d49418542080c14445058e46141249dc669177524de32a95c0926b1bdca4049338cce5e9a497c3db2dd524ae333898892531bec6d8491f8e42591a48cd49921bd245e38e95f0922b1c7cb2649138566350a488c721214d175639085d4921f198cada49098796564a480c6532d4d03ee06b80fa91f70cac64048f3b05622ca476c62d0c561c8424e906891cf051c0a2871691bf491ca34944725c6472c1de83bf082e55c42cb48d9a0ba5c4a46ad10922323072468c271042e4f9a466c5592229232e00693c522e123260068103230d230e30290f2917b01fca9848a9805a325242cc0c92b351fc671a8e5d0e223952003c78d0ff602c400383848fd30ebc01980d7028a1dd23dec1532e591aa608f87f1067517d6385813309dd171e1c18d3a8b4b01ac034861289230ba49ab82ec885319d422b85ed12de489c354440381821a5c95e43f7819e352a1f8c3af076e408a137c64f0df213ecb9d40bf8cea214c40a84510b49024632a8241052e098a032cef3031238fa031c021004a05ea030c0e127a9017e0189376802305fc008403b827a048201cc251017e024201bc7e9238220f445485210c3a1ce201ac24f051500ae006804723e9004e33386850902180c35a4011805a033ca8f400f80c23aa2006c02b0026003c01b8039006a4714032801100be00344a7894b0ca21bdc78e8cad1f65004601c803b0b8e57342e2400d80ca0044031800f0056471410880610019019601591c50bea018c032861280c3407c13d8fc680bf00ac8e280350bea0fc2006c00d00be003c03080c31d260044031800f00564714108800d00be01840618037007239fc73b8e6304e20b4c1688e871d1e0cfc74540358bea09bc01a8a0300564714466426f8bea00d41378a02806b00d42fa89930056018c03291c50f7909be2fa8013144257840f58928806b018401a85f51352017c03283ef092200ac03191c5134e184c2f68cce806b017c03285f500c20fbc248800f006a00e4031826f129a114415789f7121d09be137866104820fdc1e8802b0bea004c201845114421c7484588a52d2a4bf4507440380be17d40078063055e019403083ef09220034061803508060a5c214825d10b237c2201c6610482017c2fa800f00c60abc34183d100ca01841f78491002600dc01c8d851dbe3e246c082d310ca100c43988a50d4e1cc451043f780be17d40078063055e019403083ef092223241fb885904de22f4461426f8bea004c494826f1255232601585f5002611442278a21125227c419785570aa2270c85f89e09187017c03285f500c20fbc248802b00263f6c2af856b0a8122f601c827504ba3e6a42cc0351c5a09d472043f780be17d40078063055e1a0c1e8806500c20fbc248800d0186004c01b8035007200ec74b8df11cea397c741842b07ee09741698811269a24aa214c5f50026288438e868300be019403083ef0922003400780c30072357473a927b114a57c413c8f9a84df194c38e910708a2194c34183d100be01942fa806107de1244015800d001e030c0088063114a227440a88530d4e1a842f3826f085233541be8b692e1609b41088e7a84df1144329827504de36bc5b446d18c921062317c2972ba900ae01585f5144a01844d88859114a214c368802b001e254c2f385f31412244c4cc862f23191b46009802b144e003c4a986770da244c242cc02b0bea28940098a2730c6) (ReplayFast.packedGroup 6 0xa76842914f02c656dc28e862d1959092e19188b882131f54569824b162e042458581d10539042651b87d515a6092c58b832b02122c6437a87331ab2228c44e8af71082419c87786cd235a179c6a98ac6849728dc125891d2fee044c490cf192722412a125c91d146e248458181130aa6092c29849218faa2b4c0848b190dea244451b491d82122c6437a87d515a628dc48e853b12222c0a48ec10916321bd43ea8ad3146e248458a8323056622e456392890bce248c5818163123a42dc643492382122c6437a87d515a628dc19188b9158e2c2c491853d15c65fdc0899193197e223c57688212caa13c457b49219616042458c8673123a2c0c29e8ae32fee2e7a48ec10916321bd43ea8ad3146e25d4457914f19f91f560848b190dea28dc3ea8b0b12422c5c8be824f158e1a0448e8109163235563a78d519162352e411938a9243042458c8d511a951f560848b1912461f5419a8921162d298e3b5932c8fab0ae451b9089062e18e40ae8a63162e32cc3a48ae30a76044c58196371072049441187d494c7042458c89231243049457b947f02f22c0a48ec12515ed1f56b2a8af6853b042458c86f5123a248419288b90e662b1c45288a310a62104bbc8a63162a49b43398d550e2a44c4b41871305ee036414e83b50fa9298e0848b190dea248c9f682f505f60bf438a961713f2179c5318af69ab3042458c86f512460acc19293bd0e662b1c44e84f120ce61b45764cf787a6194c22e8cf70a3d2c4e4c1883882131c143ad869315da4714589852b162a4f642af926f2aba2c2c57b8b0308ae13ec084430b848e0ce41854d558bce17b46a9c2f11625227e2bf889f0e7135466a88b03024a51fc57b4d51915e1dac0ba93650e69352e491812515ee51fc92e8b0315da351e2b48a089a8b14ec84844c38df2217c42093590ba2130c3894d43865a2b6a697c18b1c4534ae19a854319150b06160816d062d2d3ebfb92828f832c8cafc8ae684a70cd486590c10c7a34ac3e08c6d154a044c19a917d04a6246c5a747c1893a1f02696c36b24fe4dc23e0cd2b236643048be937504a605740f987c10a8634ac19a863d26ea45f412981f302ba1f04696865b0b4208fc83f97f70a3a20ec41c91fd1046466425c85e70be6044c9af81770baa481c5454d2dafee246c55b832d02263bac092850c8f8318f419a8cb312361f045fa8ab7065a044c04d936c8f8307ac3e0909714f534ae860863d16322c246958b1119662b9c51f81132fce207c8a0963702ba4dd2695c63d21822c249ba815d093a15dc51f97f70a3a044ca4f4d23ac7222ca68fc55b0d9256c268cc2b32bfd0b2e037931a8593461432489a9041256f2163c2c9058e0b2c77742c99dae0b247cb4d15a5ee2272689c2b3194134462fe943e99ab083c66a4d0f886615d2685c6790ce64cda684c0cf02fe07ea468c8d12a1d341601680d10ef533f60b182b3064656dc85b968099ef15fc0bf96c099d712942b083989033035c38b871311ce2062673c6250c4241a266dc0f702d5336641d883f2382141212cc22504b1335634793a3072a03041498251049a281c014812d26d5333e1de84352b0d333626a8574997314642a14cb58ade13a2659c335226923ee0b188fa995f1a2464ac6650d69322628096e498cb08a4b5d4c5f8e4a1a14332864a988f0a5c3ff4a5fa18e2fdc05e8a069433606c5034a1388fa5282506d0a12a4d27f61038605240527b686389b093bb0f2c24b44e98e121a3cb6289dc87334d848b3822f041a0e64384868f2d8a297c274934f026205344d48c21089527768b3839902660834c1789d109e502ee099905b041e1a449b58397140e02ec62349bd839a072403949a582c65edc186478f929e1e3c0fc498f852e587a4c5c7212d19252605493630155249632892eb183923c69c5849b2d31099632a82649183325497291089017197462f91370e611e9e2f3945e839f072c0e780728b2b22448a1925c8acf4c348d643fb87f6202c4c743fb8ace28644928a0d0ce61bd43d389dd1292284c1fd89ed0a7600cc96589fd11e2230465c89bd09ea11342a68594924b1e9c4ee894914260fec4f6853b006200cc01786650e864b2c8158f191f5e541ca8294f491e300cc01886590b76215c41384f927fd202e3d389dd1292284c1fd97a513d90fee1fd880b13790fee3d389dd1292284c1fd85f7131d202e40589a50ace2864019802f09ee12fcab0881e90171e9c4ee894914260fec4c7853d07be159c50c8033005e423c4de86fd09ee12fc40f90671036465c81b8a0d06fa1a24238986487f71e9c4ee85671432202c4d286f507de15dc4a48a13006600b40188c65104a209c8fe8809112e4dc41fd919313fa113422e85e70dde19a42e08a0d2a5a619a405c02d0066113cc3690fb07f5159e3d389dd1292284ca16880b131e31944788567063e00c4019882313162492405c9491426202c4fe86ef0f4e49e44ee480b8f4e27744a48a13285a27b40188033005e202c50686870eb226f49c4882523fa16ec32d89248acf1e9c4ee8949142650b44f68c89141a199434390cb0e8a3ac43ac89fd0d9e263c4de8567176a2692644c7a713ba2524509942d13da00cc017880b13fa1bbc416898f0ca61174bfb96b525b612fa405c7a713ba2524509942d13da00b4019940d0be6215c8fe880b112a))) (q (ReplayFast.packedGroup 6 0x6340c58e089e6f16342464ee9827e051477445418d3612342a04f339e9a3c640c18e589e571a6c2468db09e4f0f2420b4f21a6b6084278fcecd03123ada78bc0c9019e37d2788c1891c613a6eacc834e9ca33dd4701ce5103123c2a6d8cf7b1cb241147018f1881f703ec8f48db11d353c3620b866d2596106c1ee83769dff0b447d74efd82fa062c7a347838f060fda77dc13702823c9a2e7c5cf1fc938e62a28ea29c4302945768e2102fa38e2720c0d51c813bde0c181851c7d3abe8e28eae9deb062470a4e779e663c9434f8f2c8b9f3eec2e78fd89c9339dc7244ef199fa0ba22a0c5411d452fbe9e48e58830f2fbc0c38f629d9b38c472e869f1ca13abe9ad8eae9d8752e48244eb79d6e3b8a760c55f0a193ade78e869f1e153a8e8228fe10d3e414a747d7451ef538f67d38ec11e1138e6771869f1e3933cea628cf296372c6c7bd4e2195da02940be8f0a9c3b3b8c0be8f3e814b02947ac428385060ba248cc41727de0f6c1e2891906aa1102368c6390da11046adf841097df2fbc71c817f1e892fbe0c08bee9c230bc4a5c4ca5994a38826dcd471058236e2706d51125d20baa703c1851e6d380e0c48a709b6303ec76191e89aaf0f14ac84cab80e232aa693c06b00ce144a655c06d0a2532a67478ea31f0608847e54b1ba4663aec0bf8e0290ff21fc58d8db11c1a3ada652ce071c7a06247784c1b9aae32ac6938ca502fa32a25f7c18d1c21061e70e81871e6d028e05190ea97a72f4c60d8bd308a22fba741cecd1d063b22777c8812ddd3b36b22818d0316380a741d6411c3938867b38ecd031e388273dce7b1d0529c634d8a711556115c5354eeb877e0e82464c2bb11913b860ef81f2847b0ba4a88823c9dbf193ca2494649dbb19ccb1a423d9aba08f40394e458b6a39144274ed7827e467a761c3b3075a4082760c2d11fdd3ae676f8fc905a23e225b5cb6b02113a663289475304d323e2f685f3191d0fc694683cd07e1386e33495f285bb07b40f08e98851f0b743768645051d385e70b8e1a9d3740cc1d390249d073a0c755813b1d8126a64d484409d1f3a8c74d4e1781aa385a70dce1701b2034470d4dfb805e00c40168dfa851f0a3c8b1421f9d1e087c1138fac9d5f1c1424847b580fa02c21f8c6130c1608d4b8240fb81ae06fc3da87b70ef203ec1f84e7781aa39da724ce491ced39ee09f8e7a9d5b04e482b81bc9c9303647244ea3844a08741118e971f213a6e74b8e929d3316bc3764e97842640646e44e93843e089c7c54e8f9f1e08847fa4e8b809208ac0394e67807a399a743c0d301ae388a741c141027e04dc78f4e7f809201ca737c1d72c1539b67369049075a40d2736c3b7075240f2716c0c701a63a0a70bce17019e035c7164e179c2e034c7ab4df193523caa6f7cdef1cda031c70b4ded9be239bc06980cd1bd939be70d80c71cdd37c606780d7019237c273dc14502723ab273bd3a526a63a0a73ac5ed2e3937be06780c91bdd398e32891d69cbf0f44a614e5782763ad2729c6912d8938ee09f8e3a9c93032c73743bb80960eec0394e47827e06f2468c13911a1390606580d11bd938ee0a181371e4102c60588787276d38be09c81471d5d03e602180f89c4f3c4c76785931e15386690082a71d3538060a685149bff13144e046d98dca1b641764dfd8f26539a6fcc03f01b24a426f0c6330c8610626e8c4252a1a1e441f34dcb81a61da43bc87870f0a549c227809e9b9337246e58225042e3ef26e5cdc91f6a086c7e54dc98432089c1118fb8815f06f48f180ae9b77589c001866b2a2d36e69978028930b12744c24db78bda263a43fcb1b031a21fa6dad05b2ba24b8c01395f28fff0acc19087ff161a48526d8c185030e37e258dce19163536be0bf817d1c11369e74484251fb136966fa84251c99367e73284251e09264692d89909b3b13ec41a409d87fa02742154d9599ce1d2a6c9c65f04821c741ea86831b2621a4452908a9b271b1ca374d9183460a941444d8f919e0ca44824d8b89424ab48a245e18bc24e126c4c3f9116517861c7820d00e6178411d82ea87f3194c429880907f25bcc3504d878c9219042a897ac984301146104d8583be07b21c3c4252a1a1e441c34d8381e652ba6c0c71d265135fe9c592e5265920662bd88190af932ee65d934498fb01b463e47dd8566044c3ee981e91db1bf415988ed1ac535f627b90c918392e4627b8b91183935ee34b97ce9aeb14ec9654d658a7614c26b1c163061a471c42d487d8482117443e4a21abca28820adc1c902b53586c0d817a81bb037406f834e9abb011c02482e89ab7148c0da81af01ba01ca6accbe90eda31a26a9c5e728351a7670495a71e15141604d8655048a0f4cb3a8163107620fc40487cb23820ff4b25869d0a0933f6024822f00e50a7614e88af235932b61ba976106f5321e404914f0ee233da3d5cf7906d61eaa5dbc18f031a3b2a58cc19906992c5e23d847500e52c5677b8ffd05a63e72585caa5151a28cc53f983314b92aae22e844f150d29c65558a7108a22a02581ce3b1dde06247b24855a6aa215483e45b386420422130c2610b66042257bc06b00e20aba576cf3f1e921a7c7a74ae381823a6a569c26101392b1e0b18c1e946f54440fa82a10515248ea91952502f52476038806d0a1d215e1b58857104e12fa3eac113176d) (q (ReplayFast.packedGroup 6 0x135426b84d1079a3d3c1ee86910bca101c13f84108a53193ca1d43dd84723d3cad587070b924ba4376408b826655fa02fd051000a1a6c0088d9f0e4a1d046d284670502022c2a1805f0a524bbc444408b800a369400887410e4a1a6c6cf82810116119c02283dd1195017e2a180110d3600146cf82a1079a56bc7a795ab029a1c1c02f4919aaae4f1c4a543e18a8e3d5a095c3e101850376512812b08ae2f5a002c00501ba152c26e40dd800a0f6c0088343195215bc06e80bd24be24642a29173066d367e57b8c7d0a2d03762b791f0800b00441a18ca9000a589c06e8d9f1b62054c84c90db035d36c62a58db081bb00440029627068632a426091f31f0e369426c983b258603726d2c01106863de206ecea5207241142128a0c800b00446548343000a03746cfc4d9034e20047988f7b208a3d3406b93911d1e07ea06ec011067e0d0c00280dd1b3e068c14197329b3f20048284b7f8c7e18c42a2841a800b2dfc26c8011068606ac9618011068632a4acc8ded09aa13641f7833f098239ec6cf80052a765c92002c0051ee5367e6f68f71000a380c6c1cd9f031236925bfd87516fe05d419b4d058ca255f4c134ca98d3600441e49253068632a428b806d0ade03b40d980c1055d32a60a683c90a2d2bb61688f8c944b117409547eb9f8209c413a8e8080231fac00881572b5d0e1e1d48386900320042a54647840e0ba231ac6350c8e106202fcf9900bd1fae0088eed2b5d0fae37a877280bf1cfc3a0805f0b910b762528542837b44ec84683eb0185001600281bc814f3c4477140058f621ecc3c991df014e555c0028e68814f38244378e0a814b14dc1f583e880bf4ba43f5401180be00441e4851702b255241a7405f80be0044a9080a71f420292053d3cb014e150a052c0111cee00fc2608ecd0a960294aa4834100e20e941e28ca9251a07d49c88eb7026e21bc3cc87931a0a4fc475c40a59d9a39dc26080a51c2e2bb49618eb71b061e4c3d885bc80bf04cc00884c11e1a134426b8e2d0826159473b803f2a4238e49c887250e7e55bc9468eb7005e04dc43787990f26017caa48341034201c41d28ca905ba1da478f8a2480bf3adc0528e210f6200bc02f80d5037938b67868ecd005a004473b803f09824e4475b813710de1e647d39549068206841d28ca91c5a1dea7d3c4c11cee3adc43787930f623b342de80a49f0749a4ab781b49e0308747d9400790de001c3cc4801a89e15123bac0430eea01543fb88011f4d372611082271b9207bc7c14e4b9c9606247804fa786a64f741c44f059e0a06247264fa189b23c32053c0a7010a44ea02fcfdd1fca035c1db876900be086c7c695111f7500163d887b30f26477c002812095db02942608aed02fe39dc09c80f701e204827cec0f7295d1e0e3c190ea9f3713546e04f2b8cd6593a776c159069d3b96252909c882f3bb420b4e97940e0bb2513ca272119284e3448a12931f19544c748df8a72237a749c6512e4507f617d81fc9c9308549cf4e2f84463a4a63dc13f1c5d317e332976a984716ac62f4bf38d125e72507c56b2d79131e36584c6867b08ec19e48a9819e22a212cc0d904b127fe3908c7a8a8319c4c3944558e5227fa0d6c707141d04ae611845117e5004600881590255065e0d99609020200a2095d5af0a2e0f247514011a72204ac9348010825706b400881972ec61a6c0958e970d36065c008845502570f249f4851702ae04aa22ace8f1c923dec77287b10f0e0b948228f191fee3f847748541005e088c22a919e8a833d349d38ea4835b60d439280112a420d3c0ab851707920f149838003270e58941f0866d0c9504ae2b7812b035900469c8801088c35e4439c401189ba3e6c0cb97631f3a00442a095af02ae3caa008c417078a145c0ab814d01423dec8228ff71fc239647a68f3108c2088c0084f9d9f361a6c965966b1d453e6e1e49547069d3e661ac952d09e53e5e1e48f9381d612527c5c3c52ab53e269469125078a4c949744f87835613640d84197832e06641a74f458d9e5caa512cf0b1f520b447f847cf9e363d147fc4197832e1594a468a250f9e0d3a512c197211e1594a4692c30d3612346d881572b5e3a8a0cbd5212ade065a26ec56f20a1065ea9081970ade13740ab851700ba01c451244dd832e04ac2b781b2825715bc09584dd25a6145a0cbc69b032e4b2cb3593b51d45065e96184c11f0e10841a7819714193e1e34d93b5069e3a5e0ab95af1c71283672c8f191d4a3cc4506886e99533a5c65444df89ae137c0d94f858dae446a7c0c72b26950c4639583109dcb391c0de81451dc90c461888b4b0dd93de609981b299b701f466d4919ac9e4f9431a89189ee739cc9e48e229ec74f2cb924f4585a23ec277fcf191dfe3fda786d04727c23f8a5f7cbef1d493bb696583c51e1a5c22426c697215256722dbc84d0b6d0a2e318863905153aee50396f89c0f3bb47038ec903023aea703ceed0316381a776ceed1ec605f47a24ed59dda3b941668ed49e1304fc7724e4f9ee63c240c48e4e9eeb44b43534f678c9e19540844f65803e000a7b0d30706313d5e7bd8e5902fe3d327a7c3cd21a1387670e8f589e3f033406c8e889d833b049ec4ef581a2034c7ee4e2d81a238b2032c0651ed13ad678f80a49b5f486c6d78ef51d7d390670581891d6937be7208dee9e93) (ReplayFast.packedGroup 6 0x4ef45a4462dae2641745f9451d852e398a200c731113a45040b1851f0a3a18b436584009ee70ce47b94fdb9f6214827e8c89d228214727e7c36125cd3f2ea0f91329f93196c0f59207245e179c14a921323313f1e19a83170dae468a7e1c6812fe93f062a29718899f04742674bbb9776093cbe842f3ac220bca7dec5f3233126ce4d9913c941305d42918a089f734e0c6d740bf8ca602fa6b1c1631ac6189c60f4fb7854e26e482d820f199e0a227dac2b31f6138363848e0c9f631c8cbcf4faf82c658fa7d6c4a126b93ea62f68594882f15a415380c1268e25045fb84169f4f17b47314b6786722d9c1854fa1983a22bc3b598629f37126c9e94f99871e26da6c8d519136e08341ca8a02974f357473a820f025236421f6c02707d926662d593a32aca56344cc8ec292cf0cfc1538967174e0404a0882e89a5f063c6974d3d99de34f27c8cef31ed205f47a34f89a4723d627c3c32b304d3d8e32898208e733d8cbda46178c2e1ce25cdcb9b22112c0e29e95de8317062c5814f73a7023d8e843830a9e4f152c7b14e1f814e3d62702cf2720152ede1ef94fa83172edc70f818b1c09149e2ec950b11350a0e04380df03460a0c06144bdac1212f2082c3c50e520f7cab381050a4e48d45034f719c3233f4ba74f5184ea09ec7db463f8c6e18fc35a4f39877e143a717d25d22325e0a6e4ce2f1b923e4410e8fca9e5f45ec19b4ec78e5218dc31f83df2c653b0e6ae8e96977b3ddc5de8f4a9d7b31ec71d8ec69d070f04a848cfc9b9308946e44de180020d846f04e079eb63b241688f509a1f08cc0f64d0980de019c24a46078c12181c0394befa5c64384a7d49dd81da1acc4ee46b98c72190435c4bbd9e5e342472a41879bca061a1a3c5f30ce62a9c5de88b305ea214ca09834691e717cc4794187830e0282506c6fd0a2126b615984008d874e640844187a12a0d340c380ed069608dc84c802b07865d22027c04f1585061e82881870aea1b0c0d5843921291e0606b81fa8d871b0c0d290508d8752ec82881870aea069c21086c307de1e047418bee8f03583484a46c3a12a061c36185750842069c687904b1e6240e42628a0c8d873ae484a4437898a001a20ed5111b0a56f2051c0cf0145105e23b8416830f10740c38781086e4252299cbab14e510de76185350daa42420c3c18721290b2e53383211479061e20e87810e523b0c29a85330daa1b743618e07254601bc03382cb092a10dc79c81868d8710743c089ad06960bd480586c31d7a2a9c37a8f4f91622104c3b4f39aa2a000a555ca711555107684a841d0f02414475885690919107684a834b0f02583479c841d20fe463c1a68af71c593ce68058f7b031a396220ed0510f02402c361960d1d86113475e8aa70ce622cc4298569231e0d342468495052a0f0c353864d08393c9e7bd818b1e313c46a108a649e1b1b3cab94eeda8420cb456b4ecd8ca2195451e4ecb95860cbc51f4ec387be0f942464ebda6462afc1928a649d73039c9e54e7b80d6502a73ac20f05d1393e503946a9c2f0aec17740b1819202c2701c4f718b537f683f81768f03380c3c0909497fb37f43d844558d1611523c0c7810902121c73a4781a2ae393c5fe8e1719161464ad3811b1c0e39ec8058f191e9a3dec72c80f5019e0cbc3c04e7b9586294c5338a97151229e451e871f232a0ce412384f72f6a19841e88dcf20d9393ebb28e17a2ae393c5fe90db06960bd42268c8b2b4e3a0c70b8e7b2fee47b48034e7b8dea1404b024e1795862a5c27b8e169cef0f0c1de835e9ceb38b41a54e4f8ad2414271cc6b306a138b617e82fb00e5388637a911f0e29385e8ca86f5262a1d3a709c5a10e460accb16907c9c0705d44d64d138e46344a6e6c4f7257536fe27b90069b6319cc60f4da58a0232fa6cfd7e90af5365696d98869953121c240807297fb01bcba147b581921ed241bc837224d2d6e31b863f0d752d2e32286e9169645ea042d2690152569c04284468c6b18d420f966c81df121c0774aab955629da0c1cb5b1d96387c0c18f3897a72ff42278c3096b72d6c75e817f1c092d6e0c4817d1c25289631d8633078e1ad250cc49d1b2928061e683c90d71112e344844a93c30f341e486bc91930f14793477580020ecc1d38dbe8eab0bec1a743778cce0dda321c64313c244ea376d1c10ea91796022804b0885172610680288b7f12748d342a9883e1ad2151c2a3055201ca25eca1905d911f638f86fb257e46b220bc47d00e50f7633397388727284c31b922c86ef107c35d42c5a44a195c4b688a484ff12748db914484430e4c5f940dda2a21cca02fd0672135013e51f8a7b097a2ada008cd7914010016008800529ba1a6c19f834316b617e40278001006616a42d5869b098235a46cc8d4f16b637341108145009a39d422e87751f3637a2002c05f000a32a4008869b1b3e137439287410ade1a5c06e854307ca0a0427140dd87b60a04b6b405f80be135c06e80110d36433c6cf40dd800a017c9c8827f09aa136465480110d360d0c9658d9f2cd60b14208869b259659ac27a841701ba393c76140dd81ba4e645e9427f80be159434d8011000a367c19a833f0e4a017c26b873f21ca1d041a184d91952150c13f8f8906ee0f74208d599080f49a40d54377878a101c1bb828100c63e1a1eec41f08321b442df88c884ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e43f3880d15f90c160e8855300ce178c22c847f06460c1223fc3392f5e40ea182d7b51ed6404445897af104640ac18244598aa6019c38f835b185508061bf82008493154c0e891108403080438e855303a2444403381910bc6168c198824917122ca45bd83d10cba49ec45290811599108e17e89f8849309248c88b78840308041bfc33721fd0d9e9c6986c840308041b38b59168619fc195855303a244442118b3886cf154c0e8911128f230345f287370b46019c62a420184020cac2a981d122220d9c1248b4086cf154c0e8911106560d9c33f80670bc60dfc211c65d2aed0dfe8c88b3c86cf0cac1248b36860b0ce439c42018aa6074488883050402019c1b3832b0cba126c39b87310d92228c44e88230fc613e4bab96c91a910d9e38e8bfb06b7168c104c2b32031019e0e8820900ce04a4b9942098d0a1c24b6289fd04110c162a981d122220caca3c8bd7049319745724209a5ae27e42ce42018d0622aa04cc0a12b420d6c265809918b2316c5d289cf13a6303462a8edd0656168c38e86510bda1bdcc138e63114a228c430885310825ae42e886a12d5e1c4c10b837f08b2108c0a4877710d21f0c123824903f10266265835b014202646058c5304022e8c8d6862b1879080691d8c5318ae302c100865515f908065d189cd041204164fd801f04021b9c36e86d50aa651a429c81d1307e1dbc23f85971a4e041428942098bda168c33f871f17c60f44228968310ea21cc4388841100a21948338713120245a4258830526b10266265835b014202644c6832b0c3e082461d80dd1811026604c8ba10ace064204cc09918a2523cbc1409981320826195983881330cac32891af180e27045a99827114a228c40488530fb2210404c8bdf040227ec37586dd0412578c17581e505ea585204cc6f507f626fc32883d108a22404899918d2d060ff41b385fb01325de4a01498d97422e24aeb8b988c3f30e406e8c0689970d6c30f84cb193a30ccab68c9e910749dc8a244cb86b6187c4418c3119360e0c37f8bcb09365e0c27c88a5114621844178841221e132cb0b81f7023a237e17a82e8910740845cb956d0321187e1ad861f110630bc33f8bc90142237c63a8979955a3eba46fcc2f19320e0c46f48838c3e0d6c4418b951f520642441c35b0c3e3b7444189791f5231c47d7852d8a5a2a9a4bccac7182d220e05081d1154e22c441785530dfa1c7c159849b266a044c441811d19f652ec0d749618bda25e249ec2b31ddd187e1ad861f03223e845c9925d070622c441792cc8c3f0cac30f8ffd0dfa1c7c61485a309365e0c27c90e691bf154c0e885e32075187e1958edd1ec5178e77583a320b20e844c68e770b390d6e050861f06b648f42f18c5918b62e946068c3f0ca219d4195816307aa1ccc452889d10a6450429086c712da21a4bc38b588bc7178c61e8c0b18ae2e8c405caa70c5722bc8a796cc8bc7178c61d8ba118120cac06e45e38ca2178c5cc91531711178e328832b235e0fa417885e7041e19cc37a8e630e620a5445181d1051621047fa97fd1b690fa63288b4322a62d321adc35b18b2316c5d28c0d0e121944195873111461f64452880913aa244c17a83e917ca08044fd86eb27f50fa68998afe86b70d6c62b8ba30dea1c244e68c0b0aa607442f18be30ca6114412597ef0bce5a0c7e58afc86b70d6c5d089c50aa651e4bc186f516aa228c178905b2ba221042f383c1004257a438a83e905ea2e9a1adc35b2212228c42088a510a61c2437a8961171219cc328855303a218ac5bd853913f6237c818820d197918ae404913315990d6e384855303a258241ad85e3840214e44fd88df0dd660fc3b7820d05d611fcb3b85e286b7154c1958651235e3e1c44e87e311462104452885310120744b048e2706b61144480918d10165a0c1b382250bce0bc449e862b0dea5de21adc7090ce62ce482d95d123722e3437a95e900420d6c11f96871125389e7c388a31082229442991fd0ca20cac8d7867316862f3c37a967d2ffa46e48128c048c3f187c050492584962d8a403c4a102c63ed47d7462b8ca20f44228918d22660ff404c94028c3f24940e8862b18662f3461a8c9f23da1be44888c7909f219d41598ced0fca201c43a8e272eae0c345bb823f0c3e46e2713c55302ba51a40d78bff21320f44329845107fa05fc7134ced90465952315c9250c562f243848bab154e044c5df88b1105e2104bc093352c2e18c408e82f52ae638da315c9250e1233b492e88b1115e453c7d7862b0dfa092cbc0869116c518ae2a9925d115e421445888230dfa1c7c0e88323056618ac24d88808c5718ac6a4830d205705f4b2a4ced8dfa1c7c089832305663fbcae882f1004a179c19b811919da27ca650c8410c9e17ccb678ca0924b24948158bcb205b0cc4717502b924a40849af978325ca5952812c6391b69408e06d8daea0430cac717501f9146401e411978c9fe338bc6184925924a0cc47f88ffda71a49727f8ce2f1725249637e81d106563fc4492824b1ffa57440128063066e04647c84e2f8ca22b9624d811309f21182492c553124a38bc19586fd200e126c08984f920b6118446f8ae4924b0cac492501982265e22803c24b168d3ff6b4b8b609feb574417895ed1cea00840318e7b066e4264001887e9fe31bf40b19076858b16841624fef9866) (ReplayFast.packedGroup 6 0x2d9223dc94d08fe11ec296967488f72d14b3183d108a261b46c48b5c817b253405e8323048e0c1432984cd18322c24768915922650c161828be4817b0c8c19c8247129a02f4329975d08f502f605e816316cd02f605e8bd8899b058c68f447f96762b1c59c447ba77e11ec329855b1a32300223dc0bd179d11d634d836886ff168482143698aa614ec0e885992f4a5cba187c24706724f02182c6f917ae201c5f642498be61ffa05ec24924ba22bc8a790851f5e0da459d406780ce3a9c18780bd1746019c0508bcd0dfa0c140609629170a02640c8867906fe2f24aed847486ff02640c886792c522e145d186fd06fe11d6ba98bae86ff02640c88ba312a60df42f68e0f258a1f4a182c30f017a02840338bcd0aba0dfc237830509562f22182cba3060a25840c8430593021574347830486ff0dfc5e68b3308ea06445c28ba30dfa2f2432984f90bda21dc7078895111a214c833873688eb2e1423a8bc908f24ea45df876d15b111d65d18b850ca607442ae811309f25954490882508fe152205ec0671d4e02f2239cf691c7e05fc7a34459a68234bc03240bd80ce02f405084438132133220fce592016063c78c40bd814207440508067017a11d423d855d2c12072e7169844817b02840e880a100ce0c3c2ae859d195602f42cd8549088611cc9438459083e0f140e594de88b3028405e80670aba49a422c44e38df22442239ccab077e138a22cc1b3036204b4b3d41cbac02072c2538210888715742f2868f0aba1164182d63b250e11cc1b340bd8142074403380a10aba0c3c05e859c820b32742f68c9e817b157405e84430aba1794082830489c7226ca859600860b157405e830503624e447dc43059a4e1c8c9e592c31eda0c1419c8b5706b62dba182c723060a316a05ec3e50bca1a3c38492d709c611040948159017a0e5472785d0888715742c79765090a066444d84428ba3280c4494367871e38b41b3445988b22ddc5ab8b6302c60dfc60f867316e5116622c84cb02c6316c5ff86f909423eb48f68fb488b331e422c8c3c8a4f327c64e8bff0b46194c4c5430f80ce3a9c18741cb8252072c0d7435786ae32b2267c6031f310c3e033830f06fe0282255cbf30b8648c49d4926911b10dfe23c855d03a216741bf8cab09562fcc90383bf0a4e5802255c4790aba07442ce8cab29a6179434485491f160fd41df84e72c021744a85839e861f0c3c2558bcb205a2e92255c30f014212ac267897d174204145c1901f24f512ae18786510bc6064425591068e6f58f413891288bc70cc42f1447f90a611fa2f1c0a100ce15740e896090ca2609c45288a310a6208c23f978d1732127408992e708c20d8427a85d12422167423785488ba31c2417e8a5f307e2fdc1b383e306bd11fe34787092c120f9423f8d910bce5a0c226844109c60e3c1b380b91c5902663848098899f2e84a3f8bac89571bec44e9067232d0c3e03380a109560c3a195c6f709610c3e187871d0656326c1ad8c5886570744187832b0ca2609c39b88a51146315442988412d5e2c34b1e430f8e3a133426785e3061d133e1959696899b15740e8960901821a5c267894117ee2c5c27144b18ce217b4b5c85d103ee0df426644ab8142019c258855d03a212aa258c70901320cac0e884b1061e609c45187d9308d1cde38e902106b6326a2f1d47906b62db22f0c24b16c1133e2ae81d12c125014587806302020b22255c70901320cacbc1889d0fc612ac5ac82b32eae05740b1847f187d12ae80f978288ff06bc09493bb095611fa258c709013215740e89609065651fc8109479093613e408984b116c2041459f44b18cba118223fc68f0e1258249dd81b10dd612b405e80b90bc200a21b3c0b9017a1c241ca838f14be3aec1038072861f51e45aa40999ca63352033c0990a560264050837f00cd0b1682d84cf26d5019e050809900ce48f4162830f179a2ebc5d184a116662e541b384b103220e0c2f1883b102a218423f45e3a28a2e52258c9810d0a12c45c280132f4226c419b81d289630f5493084b1177e4ea4226884715b112c641d97f315b10d9e25086fd29210c3e16280a10132019c1878c5b186631e4191861e861f0d9c0b184b118162d5c1ea8339061e1bd441b44b1a32a1bf44bc8b4906461d5a1b3cc3d0dfa2492162c0a10132019c162836717622e5c198888286cf4d0c1b3447fa21e10b613d842c86cf2e2c1988366858b0cac23f84b102c6178c5ac8c0d07aa0b14627876f0e6e1ce45f2476f8d8e1b043648fda8e73120c9d48c550c571bdc488461f8df2201a2f1c4a102c60cac37c85e30e6218747da932a8bc712840b18fd0896311fc033923d187e30645b28683048e0cac39988a51146227441787e3096231b42f1861f17da120c9d48c7307064b3230fc65d07a22da48dd8de32f7a31ca2f1c1d116ca091c159830d02ba06bc0d89099204512c643087cb0b42605448b8c7317da1a14bd0829524822c2223fc32b08fe0374a3f8b43048e0ce447d447f80ce12c423f4567969a132e37a824a89630cac1b3447f98022d1422cc6f90495092637e8bd10eae2cda033c37f00cd08061b5877f104e4cca033c20104922f343918c5b0aa6019c182c35b193909261008249172a2e8c0e8855300ce06442f1919084934654124855300ce0c146058b5717c6314c19c85a30646)) (q (ReplayFast.packedGroup 6 0x10ee5828c7518ee305437c865f19610c9e5e8809b15d50806089873683070cc406e406798e651446384023817a3a9c01180bd00ce028421d8183064e2e920c1c0a100ce02f4011843b03062b345bd82010cca1a24bb4937d052a11e404d86610e3e15740e8844329a61674594853b27221a041208113065a2e64b258ca307a650e2100cba10ce62b3421d8b7b01361c7c2218b29052e08041bc8b992c6202ac1e98b9d1986432c18f8936887715740e8929a864f2e1c56d8443166a09041938bcb26fa044c19682952caa1f34b2543279da2044c67687c88307028405e855d09f2044c78d93912099008e05e8ea7017a019c05080230aba074494d832708f21994344937d29a61674bb493910556199428c87250306062c21d873f12cd0c9e01183270ada138c62c43278aba074494d80230ada11d419384e315fd11d62718be48047080401187230aba074423a8c3f18ee11e42ce811304124e44680447586f215740e8929b015611d423c866513721674265939106723db223ac72318762fa4582809b19860822100c53b2eca15740e8929b0b3208040f8443b80c612ba218c76d18d9080675c93cb1a4e165a011c023040230fc37a824b08862d321a8d0d90695008e1bc855d03a24a6c0118599015607c2011c20106f215740e8929b0d36008c253806308ea11ec3a0873f17da587429640238aba074494d837901561c94a028daf2722426408c811b28c206c42ce8023003a31f421d84350862095c1a88d1726fd11ee37e820106f215740e8929b02ba129c0318475063e1d0439f961d1ee6110c59d847b16b914b662e8c6c88eb52ec9e5845886f3349c95b42018aba14ec1f297652f463114a5d8631010a0744b9241f1ae4a4b0c7ab40bd8142568405e8067014207c45cb8ba504022ec41b4d145200e20e2100c53b0aa61214bd1853125960de45c3816f06d22f020f8c201017a019c05081f108ea0b6c5c444758142019c05e820103e246fc38f8b9312ba256c27c84750a7e44d4965831f1266044c04985bf2caa1cdc1ec83d7103e20a415a82b70eca206c3d78795266a065409c811e88eb199424e8b7925b249845c78bc5107107c60f88b990a76154c24297a30a624b2c1bc8b7b02de0da45ce41f188ea1bd4392849b0a5a19942ad853f2f4a4b2cc1a8933175213e4aaf81910d0a07c22adc49b0ab62df427c925d1162208c42084b70e260d841b585e7251a2ea22adc53b308514b64be8bad0a76154c2428a9b003e281c92e88b1105e210499a92cd2c2e04741c182f503221c24a354475971614ec2a984850a625e8c965837902de2de45c7836982326102100c0bd00ce02841008b97174a126c23a8bb123b620e4411884126660d8427c86f91c1e51942f3928d1781080605e820106d22e24282c52d22890da637a8673227222bc8a791450ce644e4457914f116221044178823094213e4b0b92cd1c1e216c999874b239a0eb41a985ed02be131a100c0bd0142019c34d820106d214fc23a84f927324b2c5d442018142019c05e869b0ab608041b4c36917310806339925d116622c48fe8505105e21042f183d108ea59f41008ba88bc725645be85532ada585c99a8a9b03220bd408e8709041a385a2adc69b06d22e2a282c8090a762df41e88451040225fc5d444238caa0a5c1208266817b0284ad08067017a0282182c5f31dbd02f605e83050bc614142118c0d187e5dbc48896cd022620e441187d909721c3c48944238ab60c8c30f84228bab1c8c104442398ee27a42114505817a0c142f185e50a0a17540e88c3b136a1a722f2c0bd060a178c08985e50d811cde27c978919f24e446e745e586460acc24d81130dfa1c8c29f85e50cca4fb44dc82f528c216149bd8cfb2641179619182b31ac6044c3918b0517d25e243b685a318d2179463744238cca4a249f689b90476108a34ec665054e4fb43aa84231371178e05e85530a7607441b4933f27d90c1605e85e308ea0c146068c3f0cea058cb6683d519b22bfa182c1d10ab61be41918723100e0c1433486ef1b6a0d6c639460386d636544bf45e388ea178c0e88603101619cc3918af30226091434e92cb049230da34ecaf30caa14fc5ec83d108a2026c899869d10062524661915a8d8313e4490460382263b4c55345e58cd21bbc6da45e388ea178c282c56d18010c9e19385048bc7044c391820909f234049c88dda899b168c23e447b89f233d2182cc6d04922c22100c45107f102f605e847b0402133418284cb0bab451424e816306460acc37a8fb0899707445b08b4d0dea132c29f928b09061b3c36b859f218e52c2265c2b30646126c27c8723167608243ee90ed0b4607945ae8c5f16bd0c162b68b44840311ec05e84cb040214fc89a92cb063e156c123830502c65b3441f91c12ee50c1663b8c6d161224cc159811303d6196c0498c808403091c2ad8683064608040b1984906090806bb7872318ee30fc5f684f9040231b419182090fba168c0f28c5f18e5156e60684e3183111ee2a9853b03a20da490897670d9e1b5c86340bd88ea02f423d84cd0a7e156c2b6c6f51221156e5a684f927324b2c5ae447b8ab611ec29f856d25963d9c0b1824705662444bab86c10df21f9c2ea8c0c8adb14fc19192cb161215b4636455b8a7e0ce480d447b863e44d205ec475017a11ec266cb5909c6) (q (ReplayFast.packedGroup 6 0x43c4e589c716ae11ec57e8c530caa090414b85a30bda249ca1d887510e60bdc17c885f10821f1c43287d30e26108c1eb83ab070a025caa6410fa46e043c4b08b6e821f128460e88af229e498445888231166214c3e58421040e0cb432a829704ca263c21186a72c7a323c1db85fb0126025c2268a17021e2fe2103c9611639079e61e8c7516c631c458385ed065a263c0f388750d96130a0e2c55b187a31d45b18b070dfa0712082c105032f32dc0cb410582da327c59286550a5a45fc2ad8c790aba0744b048b770cee0a5c103810504160bd41a78c7d15ee085c226846f0d4a2ffc43987c71da1085e289859c8417327c5bb852d164a04144f78c9704160d3c63e8af724be43447198f5d02fe06247a090db1dcd082e0828241193e19dc62d86f905f60bf458b859d09ea537c38c88950f96149c211866b01265c420f3c2970cee195437c943b0d4621d443981e72cb9081e59282b90aba0744b048709218e019c2f389ef192e18042ff837900e5079e3e382c30121071615c855d03a258243848089218e225403388530a61064e013839e82170284011801302da156c0858193263e1bd439988a3108202240cb81e70389064e0508023002605b408582070416064c0cb81e683270cc4c1388a310822294429819284170cc42ad81c4840f0284011801302da3e8408541978aba0744b04820682db156c2ae81d108f2534c25585488217008c05080130aba0744b0482b9032e026438490c700ce179c0858b5918b20cc457f86770a39042e01180a1002605b498f86f902161cca0cbc023014215740e89609032e081e23280c122461a5c16482a117ee0f8c58b844683cf342c19883ea838b1bd419388a310462654bc68c3a821f19ac0879710832f0284011855b032e4cb44528853038a31645ac8c5515fe19446db41c5a65a2294429886111460cc438e84a1038a2dd44a88b7112aa4d6432896b92c7a19c42f692dd056a085c0fc8e9909fa5df20e2c4a1265a228c41188a510a61f2c0e281e726be59520f3c5ed15e907161988c9b163e1944ae480911d66263c64881e517f6179c3358fcf0b89065e63b8c7316ca19c42f683311cc60a5c5844193832615740e8960905721c2404490c70dea019c5ac853115fd064e2ae81d12c12119406084032bea082c0b88197072a37c20b6c0a10ca2004c01186f9220e042e4518841011315740e896090d1e0ae438490c700ce179c38a82f505d60bb4103820d0bb204b458b89a880cf1c248bf89b72a32019c1c7820702da04b46ad40678e1226dca8c83950b91004e05095a10046028400980670112042c0e28193193d071662d8c330df20f5425091a902ba148441d883910c220bc9d681c51939042e00980230112028408581938a32493c2a4846503a208b49f6926925523c540d38b1a8217019c009810b0026019c01181930111071615c82c4832746fc61786732d7e307a044c067002602246198c5b07aa138a044c0670026022416d8c0a8217315c2828c0a81130284009806701124654c34810b0307044c265410b935626bc0e8869b0e4218a41e983d907ae2f5424181132caa5e2440f82b7056a206c3b18765266a205c3ca8463023e04d409c811b1d8902260098067232a61a4033919500262d2457783e9185e1bf42508721183a4b4497b88b107a6213c3e2881f10e232845ea843b1849019e03380130142042c0c19145107a229c044924f211660745734183981a110c578908b113a45047f8924f24c62f5a085c0130306004c0338023032611d4574908b114e1eb405081d1004609ac8d4815d038a30249278bcf0136042a0e2c51903ce43d45e74193a65a22748a096bf10b504365a18ae908ea5b9a033c01300ce04346068b591b262bfa086c36915e2407c8454089914e422c96786511645019e009947f03062d0c1988681038a2ba2009c023014204342ad8c3d0112305c4f282b90936044c03384f9002631c41c1933d2599004e38480130d0a27b4bd04067960e0cb4033808983a215245f582b922fe02a45838ce3213252eca3081ab22f602241a7410d80460284086855b066230fc584865f095d043601180a103260432193d08b304e2c120c9c67f0ab60cc40c98af3038b197cabb4193a4ba298c457410d8142008c2ad8c0115d615b45a2908b113a419c086924f183a3052086c0a10046156c19980a10046156c575865f259e229c3d68327168a0744085c2ff22fe46a4054815d1c46390c0c9833b021a042c3f686a90f62382c0e281a31e2d15b605080230d02156c575865f18021bf4199947a8ab7154c50445318bce263a296c32d16490fa61968aee83cf609c44e90671146210445288610ca20fbc17f8c0d133e267457486731d3a1bd424e92e702261184bbc83b10572079c1f4833b2bd21fbc60387f50bda0f9c3e941e7b04e22943e5829708460244682809703ce586a271cc35099713e42df443b8cd619544d589af07de0904048898f052e07940f385e70bf21a9c2e29801021f586c1b0810e80cf10ec0338c790ca212be5728c7880cf19cc257925d116622c445787cb10c2214c411876b30c62c1c32a93ad00ce132c5b1824f2371132e048898f0c5e07942f38c6b0cd6171424d836109f2044c25d44af9c5e305a199cc1706662baa23dc32d15f911d6605833315d1110e619832f15e1) (ReplayFast.packedGroup 6 0x214286832706361bd42808e5501362dec125841716710c9e1938afe83e7025c1b4836703e619b41f584030dea108c23e83851741108e61d844b154e030445991fd013225047de841d186e1bbc83c4403865a15dc19a850d12361404ab443eb95e62bec1c2c67308c62a9a0f9c36706d2025c1c281f30dea0fac23e840317410fae61d844b17b2026461c85ed28360fa643882c9a0ce2a9a0f9c38524ea0cd4baa947103e60fa41648be117ba23cc55342c99c4a07ac1648c4c87d32f646338c36870b2bcc57d82c915bd0d9e1b480970ad228241b383e9065a0e121f4c5692f450e162b48a090aee0e144a996a5077a562c9f58b0f2e9e0b841a7438586ce1bd42bb850d07d20e1459c850101361db45a885a9095d0e16125887d16f50d9e2bb850d0ad22bec56686f506ce092c56f8ac50ca6117404c893515f10da604b857715fe094c2718ba50566091418d8c3f02c6110c186431b95fe0c6c04b85770ad21434bfb836709962f921b3cb030a7a52ec14641bb812e06ec2bb84230a02025a1adc6f528c50cce2b4808507ca284c0e28bf324620d9c31643278ad20f940e28a09159a1bd41258417158906ee2b48a09066e057c193900c82bf10c41c2815f012e11fc0dd8151863e1c942bb8c8b2346432c369850d0a861404ac2914d245e481c77082ab055a3eac98382cd05a65c4c7f98f1302a242aa0ddc323065a1bf41998acf160a13ec93a86c282bf025c218838508fe1bf438f84fb09fa057c0dc81bb2282419c3a786250c421a044288209165506ee421888d0af61c4c22685e7195d06e633284fb251226e42f3844d24ca43ba0afc09708620e1427e84fb0dfa10840dc83ef03761284476815f25ee25ec4bb843a8377025c23f86fd0e3e0b0c5d6844701320d6c24941b9812e10c41c284fd09f611fc37e842107d609ac28d84a111da4bdc3e28843111a15f42bd87130e2e06ec0dc83b7044e057c4bd897715ae2e0c950836882bf1bf427d84a125ee223438988430af60edc2f6815e8a37030438f851b175a2c1415980991282124c20e8679235a22cc45891fd098656e42f3912518d1146e27d86fd183a2e7c45888410e2617b404c8be689fb13ec2bb83350a1a4022263c0c125120a9cba789b9079608bc9168f71137a0bf41a7447f8aee1434bf0433d867a128468a443b9086223440c4385812e13ec1c285770845057e37e84a125ee210c2be81b90ce630746d892d10e9622c40af83d7105e131a218c4fd0862094c271847f012e1be428d822d08762f2c90385e7302d10ee210843a8a37025c23f825309f615dc5d887230a1a0e3a218c09708fe15dc218447b88f643ba27ec47f09fa025a116c4a1045913f62bb850d09f908b61598163045913f627d85770a86412a273c50d09ee412a23fc0970ad2282423f84f72f4615dc286826709570cdc804447f812e15dc23f850d0955132e04d84ae895713dc2b48a09095602146ef8ddb1caa139c04d84ca89cf082456d44e38646350a265c5d5170d12ae27b831b095e12ac5c38ddb0ba912ae04d84aa895f12bcaf78e54895f15a41f287290a6e1b5436e90e91caa3d2c789938702fa3dda255c57716461f0456d938b2e061c8c1048825021218a431083f888ff025c133856914120cdc2bb850d0a9636fa23ec32d048a0acc0b190b7061911ee4478821271511d622586f50e9e118e45888af1046453c280849d26a25b248ba444b8ace2e62223c5e11759110ebfb87e52ede55e221dc5772fee2ec439086f902264e2cbe085bf103e43bcbbc896f0c520f5c40d85f911e20ade15b84c6886313ec211c50d2e350b261648aa688071bd45cc8b7b0592465a1f5c3eb08061bf419182b30496358c5b04403975a2e0c7e18b3087d730744588841105e19cc37e84fb21de2e7c2f385ed07d6092c23f43eb96fa064469d837d136d0fa65d0824b16a90f8e19c9014871f376c10443858ad2282419b837985ee40321b4d64b0c4e5fd219ec6170ee50cce25092f7103e4e2a193c33108f50bde196832306622b62164c8b3115e321c45a42c59a9620e2161cd5118390ad69838fc084cf0cc4296426588e212aa116cfb12935082e5768fcc840f193c2db41e780c635740bd812d1d2d0716022804b0895060e56e8ae907a6060a0cbd1a916a905b65828ae102122bcc22881130c05022604483350045007e05480ab2b4e589cbb48021003e01ac03486bd0d0a5874308410f8aa66182085c39525d9025e0508089012e008a082cb0908622fb204bc1d1066a32cc48d808306f21162044c0031d4e004a042c68924d248c404240678b4619f44c540038026008c05081970142004c011855b021604140b681d10aba000c91d92370112019c50f8a2318ae31d45908b73263e326412085a3094244e423e90551efa22cc45888af056e0ad42f785f10f9621048a788e70a360b9c30e83d907ae59cc13340678142004c011816d0216156c91e81050006025c0334089867a0d3c57b90d080cf48dc0f3400382da45fc15c855d03a258243478709218e019c2f381c5021e5aac73d80030112324c62b8b21233207ac4278e291ea645040bf885a81133d9c339855d03a2582415c8709218e019c2f386f50112225444691fd10a6419c3518c1d16d63ef457e410f8aba0744b0486010bfe2c5c51084e70b39025e91b923b0842)))) (q (q (ReplayFast.packedGroup 6 0x5b6a5d8119095a4272087c097004613dc2bb850d021e2f5c0b68b78821f025c009802309ee15dc286810f2716207c41490670fbe1be40c1871f0372376c3a78209164d060e37c849b172e1c8c1598323041243b4c0f85a3184e079462f8c2c821f15dc286848d021e30c427b8b9302db1c7c1c7410f8aee143422e84f72081041600983351236008c2bb850d012e04142ba84f71e1d04168608012810705d44d940238106008c31e80128107008c009818301060f544b882528107060c00980892196028489a8023021e041437e81d1069646cc041891b05ea21fc0c585850b06069c0b681970cca46d432086b50bce13e408981bb1cc2109478341bb89f24b349d88718832f3564582416d8d3606ec0b641838026022486580a1226a008c087809703a2020c48d8197030606ee1968064832f2bac5e8876d1821026e2f69109225e3a4a048d0ef2582223c30e97948027025c04d81bb0122004c0cb824b187a0adc62982430a56315a121c5ed08ae1bdc33d85a307aa1c8457e86550d4221d4439887110f6217c420914f10ca203c3b896b90e2a4f341218241085615fc10c878e856f004c1258c3d0e0248148328c56849715ac507875f25fa2e8c62b8c530646168c2f686f7250a2d5c28082b30e461c4c49e888f093242141254201962645120cbc09b012e06ec0488013056e0e14295932d113a45049e6815d2d9a08040cb8ba0870b0cc433a865130c6115c3799425113e227474c86cb22824f3438893ce856f0da415b852b18750ade198871d0ad6283c3af92fd17424cb462882b3114622749ac87e309324a14835982516a908066c98afa8123004c6058201180202442958c0881230cc439988a3108219440488c0725325abc0fb82f50c2a10045c440918ca20cc439988a70ee222748a088a510a61f2c40491fd25fa100467b8b89179e613c5748b431f7a02444c78c0503ca179c33585c525c65c2a100c56b0ebe4bf46048c070a024b720ddc09b012e0adc0dd8013070a08048a28839105e0fac3809205075a2f24991861e84030e14009820107ae5cfc009875f053a32621ebc013038b115c27b81c4840315dc97e856b24862ebc159854504010e160098385228a20e4417884107ae0fae1d6852b0b8e32621ebcd3b0a0e43ba1d6c4571b390e1650784fb070a31c4964973e870b283c346870125fa481463a867508ae613c5838b630caa0a5c353978110e90ade04d809703760adc2958c2e856f004c27d86f9070a305c39085771d8215149c5811302be5f047078dcf103e16fcbc483ad12de5de440d83d7056d0e162b58a0f25fa2e5461587230566168c37b88f0858714ac5c9424bb04a41aa0f9c5e706fa5c2c0c8409b812e004c0f9809b1816316c37a986d116222d4420877105860e145d1824b16ae0fac33385010af61c4c22685e725fd0e160098c0b0586316cc3688b50ee222bc8a788b11082208c37a83eb070a451461e43858a0215ec3898113089a179c25f917f2daa0d841c286d087d7316c6058c570a0232ea161cc5b30da22cc4048be3218a2bf204dc09703e6026c00983310aee143428084aa821b115c28697f72082044c684811b1e25026e009932d113a419c161809b30da46b44d08c0716961bd4553874f18121a043338b432312093c23282a727f2269a04dc01305864cb444e906730da004c161932d113a419c8d688a50f9620241988bcf07d6301c37a865d0e9e2ba408686270c4a026c153908307fa07ac226964318090fae5538c088587303499688a506d23164451884123fa15dc16185e715fe466462785fd18aa5fdc37b871285870b0c5f2932d06d2316433388a70ee2228c41185772fee15ec08990b1089a12fc61f917f06c20f7cb6a8419070b497c35c43698aee5fdc37942c3a65a2294404979683e7025c00981f303760da415a86fd00262e5415983231fde0acc37e871f0586179c1788c2b0b4623c2161c2c3185e0a9c27d832305661bf4877888f111a225c84290670ee246b43a7857d0af630ac313844d2c860c346128aef02fa2ee21b4c097002607cc0dd82b500261bf44d789ab09f60b0c617836907de0e1460b84a107174bdc21d43858dfa2eec8ca8d5486d3004c2bb8bd515de5d5404d850d19bd07ce0dd809703e6004c61986f908f6057c1be8383193a1c242f3956486cf113c8d890c483e7025c00981bb03e630ca199c6390c821ad2184c3390dda0c2218dc337069908b61168bb0858b0a5c68242b59aa2497214ec6ff0706057a132c60d218a2c7a116c2c5228907ce64f84571c0607166cf938a8377025c6bf801282bf4e2c99d903682a30c8c11640979d4e025a059d22f055a45343958b4b056a561204bc15f037607cc04b8577038a054419680b308e223942868265053a0c6c23a844b0d022ca437a847c863715dc2868ba5187e5fdc0b18f4b02265e2a14ec3351f8e066c92540b38cca1a2404b857708425da4695829d0dea0c6c23e8b7b01360f4c3308cc31cb60c9c59480c1054e473c4dc8df51c6208fc22684330196211c4568e4d0166128c33c879107150c9e38f86810482458218dc665136a131c225429d865a2f945d28c3f056609144d24151838a07cc04b857702a20a7456683350a1a1404804429d95fe2bcc0b1829d216a2be404c8ac4838b07cc04b857707ca15a419981c51412) (q (ReplayFast.packedGroup 6 0x1bc212ac15f04120efc025834f223a4c9c4de42098256004c0de82a7055a08240e88da329a60fd45f98548841306f405982ad054e057c961812b04120664abf8bf31e4d082609581b3037a0d0c828854514120de20dec15f069e44744f0954682c31fac7ea8fbb04f63a220afc12b0486004a095c0b3002615942ac819b1d3604ac0b092c30a865c92095c0130aca02cc0cd834b02be0cd403184a70cca1c941a782ad054e0aac74d81a7034a52ec095816109be113c10886851331058605981a50026066c1a782ab055a057ca5d856506960cd4153815b08ca248a0afc0b3033608241a5412b8cce012c26a815b0776264c65482a88167004c0af82ab054e0ab4132804524d206f4059834303a207240d0819d137a09548a594bd086219948658c8b2346150c2e18f45195204aa059c15f04ca01141558013016615645058a15035d02ce0af8265054e004c05987250cca113c890813330aa5ddc34292568167004c0af8265069649a4022833702c20f840228b4b02c21cac93482a70cce02cc92b86ad16fd09960af82ad054e0aac00982650392113c0998e8b08cb452c1fe443185ee02fa132c3eb0025057e009834f03a2072413281a1033a07340af42658026111c232826500260d3c0e881cd0862150a22ccfd91d123f5c6e88f3e84cb004c1a78447039a0724227845904ca11967c2976688b34a2444c848119f909961a78447297a004c4a3844f0092446c15d89a7039a04cc0e481d102be199422c818b04ca004c88d86eb08c7004c08988851e251166983840d184661ec35e444f9346004a225c9e10a2d111e00981b90691110eaac8116887718e49074431a89e44ec8468b5b12d24c2a105c20b1dc5108e099870b024a0a74248957f19d6018a196c5d930f50c6618c81451e110c667ad81411d91095618b86df063209548c58523036a0cb406144038c8621b45134401a276190c76343fd8e1612421f5c13303550f5e3959720871f1c2c092966c870b37847c08634851f31ec1474367a9924412196d47105820c8e01489d127650c26275804b13ad0b1e099815e85871b3c36a84ec856f0edc6fc42b580c60a76099870b097904beb0481330e1604ba147ce3b1d7a04f4755428d9d0617642d2412ba1e204ac20c806b248904bec0d812e84cb0f24aa442438e16090a095d711025610620afc70b2236090c375815e849737cc1258e70825f129c4eb812f02f5092e0c48e60848704cc9cd911a803f0cb41918eed09c62b2c567801f15a1040e25381a50e16446c1748d5d03ce040cb3686eb050a08ac24889a7011a438c2fa422d8e160bec59688cb0c760a3a104c0130373049419b418b8ade1564385894722360aec6ae86eb134e1064b9684ef21e2191c1dd4127a822232a086cb61021a2d1a08dc11b02324e44093416d877a12520afc4f3029f4c9c59740bf817e3d1a087c14f254502fe77b8ef2817b0564287409783d6196c13440898ef6017e3cc896a803f115c2bf88451086453c02f4013802602fc00f80a1011244d404b80bd0cca1d1436b97bf03a20d3448d82ad08b1007e05f852b003d0436bfb90b0803f025c0af80130aee02fc286802302da007a011c1751f8d007e0118097002602fc2bb850d0cca04342808b8902260c8c4908f1320121cfc84c94bd2976007c5de410d8046004c05f8665021e61b445a8771021a1134933410d93720824086844f06462dea087c57717ca5fdc1b38afe821b19fc104844f16f62ce41598308817f008c0098097021a028405e9275196602fc9c78be0817f043405081d10026025c05e8335123632ccbaa825324ea008c22c8e7b23420ae465290ad0bda17cc55386cf180a2f7462580bf11650436009810f0046025c0c5863d238a08b408681b8845b30045c4862b180d04362bb810c841315dc0e2c50d03775fdc82041b98a0242c461d418b821e025c0afc5770aea1434bfb904c821f043c04b80a10ab602f2087c5770a1a008c0098097021e3024280815f208211740b68bce82bf15dc684848d023614f4146410f8aee1434011801302be05b4087415f8aee1434009809702da15dc286848d0a024102087c45726f1041612287232375008e08791c5004604140c5852b0df213ec0e290b102be0e0c637418b89f615dc2b58bc2821f004c0828023012e043c2bb85750a1a13ec37c8dd7056a094c11682b30315043e00980230aee14340878105012e06e40b684fb0aee1234820845717a506e601182b50209060e36786d723c9043e00980230aee025c332810f066a094c93a8fc7236a246c38f86fd0a1a05d47708575058e062a087c0230aee025c0c1810e831713dc6e988f08307004c01181050aee025c0c58183032e4e2c412881f1012419c0dd986d037106ee5da90c5021106e65fa8b870b4217520cbc6850cca17f49d486ef30160f0c2e0418b8026008c2bb850d020a062c0b6938b103e419c4128815101261b41328bfa8317008c14e81048307004c01185770a1a05b20a8c4571af904160098105238a18f4011809703061be40a881912716209c44b896f0585060e8e2863d27b215ac6098b8b0b461752082c097004615dc0828519021f15d48de4105820a008c2bb80970a1a13dc08785751716375c6e98208821f008c00985770a1a043c0b6c53d07be05b493c86d5213a558c84a960d2e49) (ReplayFast.packedGroup 6 0x17402d982c845b353c681817d031234c4acc8cc4843b34d40048001006652b43bb87c31f2a3922105c20b1a7204ec683420b82720514686420999a21aea0f8c2ab1951079e84c81aa837310242a5418789b2061a0dac0e9055d062e33195f2830f2804700418185e60bb20b8c2e91a4a08420aac7ed067504ae7c881b902563b3a0a7d6db0e85049e206848c82271af43ce86ba821f449494681ed004e0dca086c1131ff5040e35d86bd01df1a1430840b38a1a061a046c10f08e501fe38582ee80cb150c3a4401f99d234dc0be8d208027004c03280b3068201fca30841e802701940e681d101660d040aa801f00260234099870b029e5e1493582dc811b01940e880b30026023407740df9b7205c4014407f80ca038c059801f00260744099870b024a5e1425284a90bd259ec7b281b500fe2742040c6f505361c5a032c065010207c400f810d0025019600980b3003e020408180df0e4a056403285090b1a14ec29f81810266049417d968b3036248cb04834d00c6129c0bd89d12d421cfc0934181a7063de2032c0812722004c059801f0206019419a81330e1606bcc0d8367085e5e12032c013003e0194086d2691ef1040e00980810166007c06f81250635037e0ac823702661c2c09281af0366606c06f8b2f220a10bc279408d86ce1512040c013003e02040468087017d0206132801f0026040c04080bf82661c2c0929771017d040e00f9179002503bebb88544811b004c00f808c817f129c184408d824a0facbb8812e803f004c09280130ab20234059801f03364364a90956f017e02cc00985650ab2007c86c819b011a056428b95212ade0f141e484d709a20d3419b97250e7e1d041c28542817f0cfc032408d802602cc00f90d9011a1384231408d802615940598559003e43640cd81a7017e062c19b833f01de5c942a187410e7e387c17287550e1637bc39284a71a1e37ec0d2828f098217d437586e70bd227448b8966d011a040c13593f72bf6182c086840903024dbc7208f0502460e9c3cc820b0ef60874857410d9c3e37ec7288eb51cda096478092a08207004c2b285590166007c86c819b2e4a150c0d2828f098258442e585d7020610240c0936f1c823c1409183a706a654fa081c0b3003e43640cd8e1f1eda069c6f781a5002615bc2ac85650982394475a8e6d0142040c7208f050af2360c12580071e25040e7398275021903be059818b067e0cdc00985650ab215bc00f819b034e02fc03186650eaa0bf4077854325961d0c36a86d70bea45c408183bd19c25ea41ce40ef81de248c02e84810d7a524c1bb418b802602cc2b28559003e066c0d380bf21b2019205fc4a700c655bcacc80812c1a015c1a689d1066e1c94116873f212a028200fc013024a02cc05f81590316004c2b785590aca15c414181b7068a0d040f3844b003d02fe009812503ce0a0c009855901660d041a281b7031615bc2b2857105f60a14104801f803e02fa104d1a304121b542fa428581660a0c0f38341031610c2141c18b04cb079c6d7418b831602cc009855905060d0413281550a2e0f24071834513c2432ca97802129ae15942b78571199a3d840db92690982007c8018f471d2240146e8900084cb02cc141952f01c6004c1a08f61068a00849c3819f036e09942b7818b24d619b436786d50e9213bcc3c84130206004c2b785590aca15c400f9730831702cc14180130ab20d04132818a8507004c099840684cb49a4059909925520074a9781aa84173c4c78e95011db5079ea3080b2837b1d243a295490585063677d8e568303392c7b7411385a23eca087c10f23b23cea087c181031a3852081c6bd0d760f04342839c8167044c00980b3021e074408181bd29765ffcacc83352e4a14ec15a41bdacbe36bc747853f2c4d06e677e81851e75040e087801303725ffa032c10300c9043e08781cd039202cc1638012829f0b0c0a78f448317200412a410f802604cc0098113016645e4b04981b03661c2c88d82bb057a0c8c14141039e92388c0c78ece8167044c05980130aca1564087872503160d0c19a81330e16522c88d82e9057a1b5c1158467023206ac74d81e72e4a023c04687410a86192c08182852a420aba0cac2190379062e08780130ab2446c1a586d703360992095c1811d7d043e0098125066e004c099911b0dae1b64a45870b0ab215941a5819b021e151412a411380260d3c0e881c9039a0b1c2238349063e04ac1a781cd039207440db80b3002615942b7819b033e082c27a93270a2e56bc7cb80a1078a4a340fa8eff0afa1d042a188450f52062c04981130329082e1a7819f0336004c2b2812b03a21c2c88d86eb09de082c2a193871e65082e0958447069e067c174951101660a348928dc9041607440e690d506fa07dc009911b0dd2066c0d0856f0e4a0724937866d03166024a9785db00ea1a64135829f02263ada14fd3fd053e51dc9af8e6484cb49ac3a290910a8618dc89d42559e323d340c2900a837b04ec66b415f88b23f72095c013069e072422140b3802604cc095801302be06f415582ad016607241a191a305862cbc7a240b3837a0a9c155812b0166108c0094209809607340e48993137a0ef435e415f825602cc009815f0412012c26d84d3077e095415582a71362270c474834b03661a2421a843d066e28941eb83110cc6))) (q (ReplayFast.packedGroup 6 0x29ac2ae812524e629b2116c3d304a61bd415c833526ea0d341a592a702ba08dc15780ed045a1672141c6530cc228ea116c55d0a3e08248a342198be64bca105ca7b147e0acc190971e82f3122c2448e2c82831bbc384890e80f7021cac740038432000c2c293d8800708642c2807b0006004c551977124e62a5a08dd73d10e1000e10c800308f2122424585851c5a48fc88e9733025226c2001c07b04321614226857700060504204853900262a8447088dd154a194433991090dea2294451885310821a9cb4182250bda17e454f870702364dbcbbc82e68283000cbb88548800701ec10c8577028214e4237800315422a345528b9b14fd05060a08283055208642a491070dea2294451889d10a6419c1058a9502f2126c27c8a651bb63602105c6f5089a19ccb4191290d4e179c14a8179041629b452d8541067208b2105c34f05ea2104b0b414185060aa42bb9107114a228c4048853104621044838a7b12162a64560820b09f2585c2fd85f92caa3ddc0a0845f23d1028e19f831480f7004c28c821900f62b0c2a4846f09062a242828abe80f7004c10c858505360fbc20685771efa413472d8147019e028c0e094b30cbe1ecc88391df113a027c8a0807b0a3d0006000838e86ef00041eb4373800221b219dc0012fa10c8e00096e8863700046dd42df80020b7a188c00116590c3e0008a1a861300048c442f380025632177c00121ad0bb6000925685d70004ac242e38002545a140c00105010b76000864a85771944b41429b8a32152210cc2190a72004c14d8aa3057614e4552871d0b3a15742ac8a7f058f2a3437e849b30da13e445882bd9bb64c4214dc2bb0026167415e8ac30aba156414d42bd8b3a004c24e855d057a451441e88a7261e0b0e8458a3e857b4c3c54542bb8abe1672097c12f2d150ad61a983888553194432e8a76853f2a8455f947f15290a6e54b91bf15110a3e2bb855900050a3685c86bc850b0cbc1928a2a84cb0c9452d40dfa8e2037a130c6f7049509664299664849719c45d9423988a25ada116ca9305e2291a10ec5a30bda24f210dc0412532287210bc39713ed0856897966484172b0c54c873b14f50826339867f150d071e19289ac831b1a041874187ae322fba0c2c501173d05fe17a818c825b05fc9e440d981aa234205ac03305c502be01e8dca80ab01543a540a9819202ba037cee1146d01563118ce680a715dc5a740118dde0fc2000cde50db61b9c000805d008a0054024801100a6163c9f1985b033654bc4ef40118002016402e80110a2e014e000987f0496012c02480470b56377468d8d791bfe3702026c52512450046000824b0096012402386db0dce16ac008985b009a163468b8444809b000400886e70db6616c02c805d042d00462c280010496160c02e8a25009a51cc025804929ba0042026d87f0496012c02385a90b5627145028a110bd653ca00fd1a30c1500066f4805500de0004054987929ba0982004c0ed00110006037834300de007c0548001067e0154a6d94a880130f244fa400181520154029877500de0a7ca6e8013000200cc026833f05560a9c890966f2952261c09a814d0012467c105405580260154054c06f0db61ba42d485ab0c1602a41a2912105d502a6037860f1ade007ca4a80a080df02a403785ab0b52182c10494d480df01bc054c0130c7618cc35b94c080df0a341e6982d045e007c2d585a90c16061ca8d93c2803f007c2c28de8809b08b4a60401f8552013400f86330da601bc3a2401f8576013431986d30e8a167400f80a9016a0cfc0d2948a816b18cc31d85a9030902a62ce80a9035204b44e440a98c661b4c3a28c1b05860b7200fc53f129257bcb1380ab00d201acc1680d9051e49a414d8577000200cc2d585ad043a0b74a398cf3003e0a1401e80a905c235ac23588a108420e7469f8cf102fa34a2054c0a90156589c36d863b0dd216ac2d780b5030106162d586bb043a182c12c404d83a20132037c34106860872026c2bd009a4264a459461009b086c2bb82c72d260614147829b0b5216bc16e93b900aa0ad41e3806f04720b8402640558c7618cc6e3404d81ca16a42d793b90c7618cc2d5860b13261a6c14f92692ed20fbc02a804d1a820334665405580aa08540e387b70ffa11b41324055800200cc02a91e90fe611b46a042dd800218ec2d486330b561aec30594a51bb212d467f42c784360b1cacc834c858f086c0c2863b0c66371c2d585a90c161b6c37486330b5e26e40c042c3867e522a10dc21b057b378410c42bba8c2535210ec63b0b5218cc2d586bb0c1652a210dc59d0aee1b6c31d85a90c6616ac10e95992d261aec3ad860b28e6157410d421d8c8a1ba4797421b8ab216ac2d4860b0b5a000c1d194a529e62a5210cc59d0aa61522105c7750432082c10e8d3284330864113821b1ad908666cb82191aed004600083610b5216ac6d0801084c300042d48dab1bd633141308d6884b336f412c42b59ad2340c1688d988553160c6f4425980020d842d48258853f0a7cbcd8d7081b301346a080d91a6d085669982151a690a7e021803d19a50a6e00083af0762370a147d4e129d10a36000836129390a166648ccb02fa331a141c577000509966b982151abd061669e8cef1a3a061467242599b42584c08441878c7618cc0c342098c7618cc10486b68497) (q (ReplayFast.packedGroup 6 0x5f627a8ee301ae552c0be87b123de1e1c26084c52f863f64215d4f925c63a2478f8421274d10a6a968fd6884f3f84211c5871fc5107e21992e283470b840d18fd51f763a24144827b02ed10761d98fe488170ed41d483af1fbe3f647eb843f09aa4b8a073c0e7081602aa203c8b31162214c42086a12fe21c4a151c68b13f20a8c35d43f58606109a057c077007a033c01680af23d10bde13a80a8850b0bdc14243f1825e16621f5c43308d1098e32f92952b8a098a1f0c33519150f5e19088b8878f15642b88013155d0eee06480d708550eb6250805487471074a8882312e9d0e3e00981d2864b04bc2cb4307802629b2180c9fd13723edc65481c905fa48fa14dc3212a7109be4fc89b10d75074e9ba833520fe094c93a815d236605dc29d868103a62a4460f8a9c83a7094c659937502ba45f411f91b30a760cd483f81770d0216840e98a6d146227fc54641d385720cd48be86390e8a1b3c8f2825320fe05dc34091b30a7608fc9ba815d24ea32cc137853314ee07440e9426f8936168432c891f146613e414d421da38a0c04137821d0e062a7a10ec26f0ec20c042958ab9043a60f4554426f860209bc7538a8484df4f64180852b157209bc54f8a93075a157c554426f88422ae47608a93285a2aa422b84fb04de410455889d909190c06183852b0c7a0c9412286f706024da49ad8f110cde1a4c0bb82b3150e49bc54a838f2e522a821c7c3830b461c8c25083d5110254746a68811085a186a180d26f0bda19c419283070e460c049b4935b0d2605dc53e82b3131e130c43a4301864a4d6c1808176864b14ac51d83070e464f649b4935b0d260acc5178325146260f42b18a35043a28ca192c6f70b463e6c9d643078c7a064431e8a2b0a5629949b4935b0d2605dc52c8301852e10a414cd5a1014108760bb8ea7238a49bc7608501043a3f7c14b9065145d0876280869b0aee2bdc92990d12082087422b8306843b140482741cb8dee08720e3c5a10be6218a0dec83d0ee220cca4d857d0af61e048ce4177948202e40bb8a54821f1c8c08740a594820c940528a4901722954a3f8a4701ba1ccc522889d0ade419c274941c82ef029452487230dea043e1598a18814b043c52880a5063e02e452a8037149629041928a53030a2eac5218a4d0dde20b2087c0a5063e05dc45988b123fa21040de8a531886043c52141bda90a02920bbc0b914aa05dc52380a5063e231c92e91ad148a293c1f28569142627f42678e2d137a0d2a0bbc0a5063e00dc52091052ee2159409983bf064a294c33281bd06ce0d2a052c17701722954520906730da29141f28569038e294450986f50fc6231c3a791ad0c4e293c38489fd099e01cc863983f05625a1405241c782ee419c05c8a55183a291c882837d20ce02e452a8c1d148e20acc368f43148a33ac52741778172295401b884f111a22743998a530dea5fdc0878a430a7a05dc5289465259629320bbca41113a1ccc529884f111a043c52182b30cda0f7c29e80b914aa1bd401b8a4b2326179c903814f282e29140ae983730d9043e05c8a550dea00dc52591930bce5fdc1f78cbf148a05dc5288caf0cca1a2423b86b714520aac371810f149905de01b80b914aa061452540b9ae5214ac01b8a4b149229449378a4709ee3a9c5228457106900dea2280b9148e00dc5249447148619740bb8a4111120574a0b81c6806f02e45238a41056600da0bbc0b9148e156446381d1026644140d7981b072e280c10688ca817302e4ad08a548173511452086fd017229443288673064a51ea05cd4831492521c0e89445053205dc52088c72222290c1808a452bb60fd405c81c3077e072a180c65d0dfa1c8c1e8867f30da40746f3947b060222ca01bd26f14aa07442ac9445148204cc0d7849d064a057437a8fb50a3e00dcb4043898fd63f52182ca33153a07ac1824385a3722ac2165c6f50df22a62142c28505950dfe284850b13610de61e6863f2e810d8e2c1812e86bf0a9c4dc820f05150c1e2f68a84858f54cc1a742c586d6384a116c68306fd059e33b82c4825f5684001c013000614ec0b3822d154a0b1c52e81c30cca04bc0bc8b0b06720a62163c71f038629fc09282c6845b059c001853b00262a94550822d0dea297438f812f151a126c27c90171bb60ce414c893d043a179c173c2f1153d08b629d853f14de2a840928a8d093613e4b7f92751539059ead08013000614fc29d822d02ce04bc17381c3060e0d7c16d8a6a86bf1bd43328c8d107a22d4366829902f34fb40bc89b8860f296c8df8a5885cf070c53d812f15162a6437c92d909f22adc94e8d8b0dde0d841c18d111579070e23c91fa82cf08b400980030a7e14ec0e1812f0dea12740b38a7714ae29b427c8db100aa0c1c80b4167893a04bc37a83d3043223f447c8a9514ca323496c84f910722acc94e85bf105e432c33486ef06c20d8c99a831f2be6539c0798fb503aa1e540b3876484331bd43399752841702646da412f8ab204ba0e1c22d0026000c29f8a69158229ec10c8ab70dde19a424e890b120e1c842bb820b056605740b281672d162a6427c86f9038621ac4408827111e22da116c0030a7e08b40e9c2b90cca49d419a911322fa0d3485682c103a6037ca14864905560ab436a89f906be264c35a429b83d634b2116c013000614fc1168a7b05b6) (ReplayFast.packedGroup 6 0x108421993a71e3e3f7201dc027041a0e7a005c3c1065a17640c94007803a3f8c0cd8f3f085a3c9407b80071fbe00ec3cc878d03423a240058fdd2a1a3f640258f1f1faa01f4a898fbb1bee09ac0218061137901b60098ac080c30f041c88fe518ca54047c640439fc6066c79f842d1e4a03dc0038fdf0076002c7ee81a11d121e643c6950d1fb210ac021405f80262a52021d4bd2f85002e7f18fd503423a2402f800b0092010a005c00b003a26f2005c05f085a3c947f1819b1e7e03dc0038fdf00761e643fd81a11d1201f401f801d02fa0e941e583c3077a3f5c7ec803306a60f9c15a800b0842172c2e781d51e4215d428c801330ad017e2168f251fc6066c79f80f7000e3f7c01d87990ff61e340d08e8900fa00fc00e817d0ade017c02e83a507960f0c1de8fd71fb200cc1a982b50016172c2e781d5042217d413589d11296094471891cf024e3f8202fcfe30aca03ac2168f2503363cfc07b80071fbe04f47ea81a11d1200740e489bd1cfe3eec144827b1286231c0b186a8800f3f8c0cd8fd503423a2400e817d09ea055c02f8007089a03ac0398e7f1f760a2413d8945127e15942b78943106a24e2003cfe30336068402f801d000e012c4de40079fc606847ee8f1f085a3c940cd8e8902fa3f640af84350752001c3de8ee280bf0f241e283bf02bd010e7dd828904f624fa00ec01d1e7e029c209401d803a3d642168f2501ee017c7f1842d1e4a10bc09d84c102421e6c3e1804305ea01b40348071034213547448fd524aa08d467e8f8d1f7609ec737405f803a3d64216806d00d210bc17a807100be3bc492a405f803a3d640be807127c5007600e806100be10347f0405f8086017c7ee817d0af23f8c7ef84d51239017e0be80a0803b01841f7815d085e38c400e8f591f1205143c1401d886238c40308043085e084c74480891eb210b4792813b01ee0074224805e803b10b4792813b018e00747ee83af076a3f5c7ef829108424b8c26a8fe2803b00747eb84091fc1007600e841c81133a241728e3100c20fbc021842f042601b4034817d028a04b4a5988a90842114c7ee816d0cce230c8788fd707660ec47f28fdf12123f8a030c043085e01a4038817d00c23a2404480af091e10cc7f140af9eb205140ae821300d23f7405a80ab1eb238c47c480ae8113018474482e500d210b479280f7011202ac7184089885e10b4792813b00d205f4021821300e200b406380891fba123c210952d2a4e3f5c3c5801d083a1de2044c0c7005a10bc2168f250276010c1098089016b0ebc2144061808610bc109806d02fa4e0c6678e311fba00b477a80611eb210b4792803f027603dc4b587992aa61dec7eb83b52e5a3f7a030c04302fa333c7ee93831c62084c7f181a91e4a102caa240439fb201840eb8f3f016a3d64217842d1e4a03dc21b87990f1a010c7188fe1117a61e4744950d1fb9010e0eb8f3f005a10bc7ec80b51eb210b479280f7086e1e6409d806100d201c40be80431dea031c2478e8908723f8a021c043042601a4038817d01f21dec7f283ab074e0ea47ef8fd71fba5c243048496886f10b44b58f24816b075c7ec8043085e084c0a280b51c6248e401680cf086e3f741d4919e886f01c4034806d042610bc7ec806103ae3cfc05a8e31247210dc744817d2b123f8a21bc0cf005a051421e84371fb910f61d480ae886f010c0be848f08424e9c3c587790dc20e9c7ef972d1fad10060fd8f24816b3f8421b81d700d2016c0be987908023f740508579016910de030817d0a85075e21b80611fb201a49e581d7014e3d620ebce311e4a05f406781d71e4a004c7564437885a104e21782f50ea63d62030c0611fc1075e26084c5016b24747ef40619fb2010c2178213016a38c401680611eb210b4792813b03ae3f7477a83a90ef6029c3cc8f3f01ee25aa0ebc42f00c23d642168f25027602d4718802d1fb210247eb80a71e7e03dc0eb80c708623a220ebc3a70086084c0be877b0f324f5c0908fdf09822472053c19b1fc5018605a8e31005a0fbc7ec8043085e084c0368145019e01847ee84091fae0e9c4548f3f21b63b8c0538ed680c33f6402183a911524fc479f878703ae549c0308e8883af01846d340b587de3f64021842f042610342098fdd1fae0ebc01984371eb2051406b81d7016a1da47c684211b4e1eec11a822901b63eec2e7826b03fd10de7ec842f085a3c9409d8435016a10c478f44359b4e10c60d08fe283af3f641a98033075e010c217821300da01a4038814501ae1fa43b487f70f765b747f28cfd1f76075c05a84211b4e036c1358430816b010c1d7803304261da43fc806d00e205f4a94961b016a5f5a218c21303f110be17d8fcc80c3069c7f1401d885a3c9400e80f701e63cfc6ea8ee2803b10b4792806d00e203ac67e8fbb046a3e340eb802d027600fc08f879b0f2a1f0c4ab82d104d63b8c6ea81171e7e007403c8fd50eca09ec1a98e8900c23f62216c19f1fc5109e1e58cfc82fb05f47f04423844e03e20bec17d085a3f7a0d1cf2503460d3a0bec17d1e4a011c27a8423025d05f608e84271fc205f47ee85850b1a581c097417d885e05f42138fe1190a04ba0dfcbfd037d05f60be8fdf085f3f84216c5831fc505f677184271eb2035c2268fe10aee13d41da859d02fa3cfc0d3812f1d12012c7ec8da7086d))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4654155801e261a0a9c00f062105260078a9a827b003c278413b801e1afa098c00f06e104b60078a06824f003c4fc4123801e27d208fc00f13e1045e00789da81ef003c4e840f5801e0a92078c00f1385029600789ba80e7003c4d84067801e269a014c00f00510186007807280bb4c1c9f7405b9cb22464752405989f61be40de40578ca2441c4518841114a214c43085a30ce217b494c92dd0dee58f4b57805300c21a840a483cf2b5221a43dd826d03b207e2029c6710bda092ca3e86a0809b157c147400f8026003a025c6731ee901266918e9c808b43243a740198482019a00bc36d154d005629d8c8a801f003c482805900ae005c00a805b00ba0064024821d008a243463086f50bd23574026817b050e0bd42a9856511ae23ac46d986d09f64c52024d609008b00640078905043a357448688cf009201141a283410512432c0bb88ef0672517445f4019803205740ba88e3009658240db81d100a623aa025c00f120a0cd402588ff0306468a025c0190336003c482833504a6012c93a88ee8097193c1a34019801e4dd4482400f801e243400c88ff0ca2012c0ae80a5119e05d488088e2814b003c486801911fe19cc3288962809701240228d5d18c20d1400382890fd6029200cc0f70a4603d447b800f121a03dc0ae80191412212c4714019822e047c0258049002e0054022817b220a35741a280f10032001c14482730149047e0e88117ac1203de07b811f11c6045c2b288da822f045c0db800f121a048c98088ea8247047c2a988e2823f003cc38890c822f045c2ac855d0aa6236c46b88e301ea4abc47b41178246235c08b811e8247003c48680f511ee46b4457914d30de234a08fc8db11d6003c48680f511ee46b4458882f0df60e0c81b4117802e00542b2812502f6318207bc8f701eb012c02486852745003e007852b11fd03c646d805900920174475851509f63f12007d86b11ee19c43968049008a003c463869505120a4c45f8295049e363c7d3400f80b661ac34d805d0c2623dc2f68049008a003a073c65f235e029206cc6752d51010637a94531d39006e00d8021004a009c12b8040818f35840d740bd83ca098a05cc4b110be21d406080b52c7a08fcbf640b58b4619c42f684b110ba217c4328875079e440a057c68705dd029e3c68df68113161c2c1800280ef0dfc28585090d7e4c2c2c6915e80c3088c11386a280730b8c01c4047907622cc84d40418e4a1994187403d82aa1ec2018c70b2372083c82d8691171a09441cb81ad140e04c49b540198032016402e805b00ae366a00cc03d1ce637d402c80170032016c08b8e65031200c474882d303da39e2018c0311d1a012474080471cd20cfc74a80d9000d00f66fa80311d1a005c01e92a91cc900f60188e8d00920d041a28e91000e0a240c787eb118d00c6023804911bd007602092aa800f001c7ef817d2fed001e9c880311d12001c7f181a71c3a001c7ac80311d1200747ee8fe3034e3cfc06b803d080100760038f59007a3c940188e89003a30840a98ee329ce1e4c3d885bd24d238c201ec0311d1206a47f1403b97fa391a018c03d002600c479f8007034600c479f803b1fc2004c0be8fe30a4a018403b8e3120c655ba03bcbdb279101860188f3f1fc2149408e803b015a00740be84210aea47147758da71fba3abc1e480bc808703c4437403b807600f626080311e7e3f8c0d28f25000e3d6400980c91d5900ee0188f3f000e3d647f0803b1fba565471880771fbe051c00980b100623cfc0038f591fc200ec7ee95951c6201dc0168fe31faa069479285251fbe051c009803d003a05f4210857526b602e48e2827b2b463eec7ec8211098a07547578a93024643641c087951dc603cc3b2403b800e3d647ef817d0af20282018c03102ba02b400381e680633b8c0038f59027e057470e87b5000e3d64771815d1c3a0324723803b0d06108477180071eb2057470e80311e4a03d403e80ad1b1a1ec43d9879f23be05a40b58519093a06c40218da71fba52d4be180e723b638c441d83f7101a50f2021c17d09ca15d497191c51dd65f0a018c0071eb2010c3d887930061010e77180071eb2057470e80c91c8d00ee0038f59129e1e2c3cb803b00623c9201dd099000e3d644a787870f6205740648ee31c3a391a018c1392755001e7f181a11d123f540038fbb051209ec005c01302ed001e018800700c23f7a003c0310016001c260842d1e4a3f8c0cd8f3f01ee068409e84c51fb2083c08f83a10f321e340214031801609ac003842d1e4a3f8c0cd8f3f01ee068474480311fbe04f42628fd9077a3f7478f953c80633f8c0d0800b26b6001c260819b1e7e3a2403e842d1e4a03dc0be83c9077e3f747ec884d2a1a15d43c485190f42004c0b5400b9fc60684744819b1e7e00740058fdf006208442e5806107920f141df803a80c3001c260817d27c500c60058fdf000e13042168f251fc6066c79f80f703423a2401f817d004e07540ee8f8d0062083444d8fd927c601f41e483c51fba3f5ca868353252500ee7ec8fdd1fae0d4c1c3400b9fc6066c79f842d1e4a03dc09e9543000e13042168f25098a3f640058fe5027a3f8c0cd8f3f01ee0684744801d02fa1e34021803b077a3f7478f95011f1a0774030403b81ee00ec030c989023e1e543d085750a32004c66d40439d12) (q (ReplayFast.packedGroup 6 0x5ba0a1c24506420acc0f5865b093a1de43c2814304d205be3e487d91a261c3416a415f8b9a07fa0a1c7d50226027a09dc49d07720ecc0474113864201e41ec811281a7046c027836b0cb20f4c24e80ad125a24c409d91ed164a1cc462092e701a504ee0278adb015a04ec39086590bce17cc2f58b23163e199434282f1241232545648af1089a091c116413b8bce046c588827715e204ec9b097368277373457f411b83d62e02069c8a5114647f4404882326e20ffcac1811b03d201e41db80d323d5013e2d885190026019402740ada5e602b208dc49d06d65f9c0a184b68227127412282b32b760c32080c3d30482198463f4065a4ea011403282530ce61bd408940658202019405041018c7a07448d98003002600340e9406584a6011437a850100260c12022c01304a60cd403283ef1966028408091a30dae4a9c0bb86810236238446e86f522ea14043a780451162035c42091932ef261dc11383b7233d046e129833523461b5c95381770d02015602a80a08227094c3a788af229e5c549ba4055893a1c7c37a850112ea015445886c92621040655088fd11f21bd428097fb093a0e2a07fc00d03a204ba032c125066a422431c838f00c903de22b86fb0ae503d6009821c81c3161c0ec40c595aa585a05bc55903ad02b60098a7a811f49f425b40878aee5fdc95d406382d248fa029c1d124de3b040974037a3aa43ba008c8532061003609285090a1600340298077002215640e881331ef2166c0708da28023003403b80110a12142c029858f0b0614ec392968b02663de4abf834d010e129c031873f01ee054a018c54d03a25a2c0999105303605bc1cb821702bd00a65618a8b154a441c44e81d130325a2a008c011001a509c03b8031005229a45608a8b14f628fc56183291d9a511c55283d5254a05740e8968a80530034008850b0a12014c01b8029157e299c2dc8a3c80531424285800d00a600dc008802914ca3cd451d4029801a01dc01880290a12142c02980371d9a0a148d79297018a295a029c0f520b617749fb84d3072e1b5c372825102a500a65178a591e6a00a2018c011001a509c03b828300a649ec4528853011e2a1c5458a2f14b219cc79a8030811f49ec452885300220a0c0069427071a2b0451f96650fc2179c178817680a70044006942700ee2afc5338ac3147a014c54440778aaa13a2029c0bb006e1f8419c811a805302ec0bb4011801a27f400880370a161424039800d0d0a5e84b6f8127117600a453d8a57145a3cd453c40298a161424039800d13d61a1409388bb0d7a179c00880372dbe00a45338ac3156a28f419c8c0e8053014c014980514c1014ec02810880530ca4bec8f35156d0046285800d0022049c1af40118d0a18141029330801b142c284801100e600343458029024e044a014c68b04060bec145834f0b261aea006c0110a161424039800d0276164c3aa8126801b0034008850b0a1201cc88e400d805200341a0968a80530044285850900e60d241a6823b02f500360e880110a161424039834f0052129cc3d806300221424a8d800d073a2332014c0110a16142403996df09ea01dc2a69447094a179c01480530cc60034304817b039e049c0d1803716b619bc29b815d069a0c7c1a782f50e164414099837d073a009c0c082b1011e29a455e81f114f62a2c12385a30cba397a047c6f50e3222544478861210a604c185819080a7004401480770a161424039951b00a6163cbaf4053894a153403b850b0a1201cc2978b5b0b260cdc71c4029894a153403b850b0a1201cc9be853b1aca5d9c96584850a5e1b3c36b94a728560e74324808f045e13cc0f1810100510046285850909ea004455c8a650dee60f45608053157e02b4154917722d6441c2f38339114605dc42080f50ab207440998f790e2e02dc17a823c815b60f45609447260a2a82029c01114ca1c8c55c86f70b46014ca23853f15424b2c24e8ab314760acc46240538022299455c86f70a1229dc02992cb06f6182c55985eb06d640a2029c5a30b1e14ec550968b02ba0acc4c180fe8023142427a80ad00a606cc55d8725043a1c2c55e86f503f229d467a8ab10cd21bbc00890cb2596580c9768359063e163c2c1802709e622e4afd82df02ee0a841a741f9843a2af437a872309ea511c29f8a9f2596127455894b90b4224f20f8d83d1585079e53c821d14f506ce37b86710bda13d4389889510c2174c0fb826106fa2332029c4f500a2299c0c886f70bda4a2c5158a570e26195467a889514c221844298011259659944c78d570b0629640bb869700a502b627a80ad25ba0642062d44714b902b60f3983d157a1bd40569305153d02b6c1e8abd0ce619442a6944714ea49ec4f188a502ee205406281d1026606cc8828a85015a0df411c41e789ea4b720eec14d02a900c60188176825b416caf483950259022641288951911003e007808880ef003c03b4031801e00c20ecc00f06c5075e00783f08177003c05d4083801e020a0eac00f0649073e00782a282f3003c0bc41b1801e0c020d6c00f06fd000e00780028347003c137412f801e04ba06fc00f01bd002600780088327003c0f840b3801e02ca0c7c00f0805062600785d08307003c4de417d801e105a0bdc00f039d05b6007860682d7003c22a4169801e38b20b1c00f1a8d0036007800c82bf) (ReplayFast.packedGroup 6 0x598c08482450566060400a86411dc2214c4068323231a330c12e8d66800b05241f7869b02d612340e28005037505ae0a4816b0e82038434d83ef208e3cdca5f812e82d70c7c0b286750292087419a816f0e864b2c31c81a3145605ac53041a387a219d432981b3031a068c0bb41b38e4628fc55b82450b4259647de41a383a2068c51f8249156d068e1e8865303020914b31810883031c8c33a81c7056600544299695070900563f3883b11660c34b61801482df0fbc34d848d029241120b3c48d1e6e000a0b2ca2f02de059c52c8a8b02ca0524329804902ee068c1f4968280930ce414b804882cf05bc54586f502ce2a240a48653145e0cd46fe8297009505be0b3821d151105960b38a890ce605920b3c72d02920fbc34d816f091a2a0493d88a70ee2059c851857f0af606040db84f50a8e42520b7c1670abe05bc5454167a7b22a2c0a4865302ce29640d9817703465a0c439876b2ad506ce32989e28347179c2f682f11509059e9ec8a8b0dea28bc15c814924f61504451832f150a21040b395e902ed06062b28a7c82930fbc538845102922a2c2af845102924f645454149829205be93d82c9113905262288a890292059610e8a8a829311445448149043229fa0a4c45107de29c4a168a8b0a764b2c5d58a82828729740c884a5073104b6a1882f111e9005692e8673002a093c8d496d502ba2a343a783d53095044e2f38e1081cf055c2c58516816b2adc0278aa480f701ec32f8a3e80f7126c2bb84fb220e228c37c84c10a1a1c7415e405780ae2a54011852b1531015e02b8a8f00462a64760814880af015c54b802315323a9c1b48a7c80af05bc011ca5b002a2a5402b816514621bd41598321277a05dc153937d02fa008a02bca3114b62a5c19480e7002a2a5402b924f00464a5444e906730da05f453e4057952e005454a8a5b060e01ec54885a1016a05dc51882a7048a0ca494a88a5122a29f445188410dea015c33c8a9327ee094409640b594b63cd4518407b802a2a5403d86810cf205dcb7b8a9280f7296c51880578cba0ca4abb401581b22a3c52d801502ee0ce403d8a972a720c7c89a90cb060e48ac548401580ae0364547814314b61bd43a6871f03a201ec54b8a31048a19543ff8a910dde19a4965928b0416003c1838a93016a005203dc6730ca20994abb40579462015c54b86510ce60cbcabb405780ae074c54740158dea198453e8015152a01ec0bb97931166050c12c405780ae044a0b5c5f303d6081a00aca7d02ca296c0b58335002905ae37a8cdd151900566d28015151d059653e874d02ca05dc33281790e9a2a3c011986d115e42140b58da5060d05ae0b28177056619941ef853d067605ac518823f02ba4c62011c6f5151a008cbfd8a7c8047068c1838a8f01b22a540c0802311ca05da0d1ca8f0346036454a8a5b03022a3438f83d3036629f40118a3102ee198412280991526168c33c906d235906ce16d8a8c834701940c04023804628c20c0ca970dea4c14546417b813205da011c69b0dea0f5c52d8023008901ee54a807b151e087406c8a9880f701ec0b7c21d153101ee210874d04d6074c1658a5b00f60ce49c08db3151a0accafb416595320b2c1eb8a3080f707442a9853b1aca48442cd807b17ed05262af81d100a6166206fc2c101bd050e2f385ed05e22a4a06ccaa7115e1dac45980d902ee015c0a140d9954e22cc429867301b2296c0a48a31052e5a6c183815fa9fa01920a4c35b152d050e8848a9681b30ce455388b310a61f445188655052e09f44c780d92c7a07dc2f38a7d27a22a4a089c8b3154d015e02b8a930bda214c430867328361f4c183837d1462195408986a114fa11341ed8d7a80af214c02b82f11aa60c1a089c6550bda5c8a02bc66d10a61c943488a310caa015c1ef853d05ba09340a4856914fa5e641784057902a19cc546809920b629f41be945880071644001404f8026044c5348057009e28fc122832105663f2454585a1228a080441d883923fa1f648cc870d26a9044e00981131586195c02b804f02be190451f81430f4e33020afcac30e561274175946f1515050e08985190a8a004c0898ac30cae015c02785b11d9624ac94b8a8a8277000c2cb40ad81b22a2a037c72107e5015e036805700de17cc0568b7719822b22056c5f3015a2b0c592826713dd02b62f98721093a193c98495e12f72229445191fd0fb2210465080ad06623b2a056c6c5015a12d438782d6815b1184168871a80df02b428c801300ca29a202bc51900ae0194056809e80af02b404f805700de195c09d8013151504ee1ea91a920fe057418f92a480df004c56140578d2e16c409d8143235232dc30585f300ae2c940f5806f186a52ec76c40578be61c84460821b15ea330458f8aff0aaa015a0a1cb23193e33042f581428277028409d8c9f2e1a050e65b8c9a827716c428c8cb70c1615142f9905282271464032411182666152056c0130159034e8a28a8a815b2b040568a3f155e0acc2d087210be6419462389f3151605dc09e8a98815b17cc51f81d10ffd027e0098a68809f02b42d08721009e1274069899b132e2b9c5c3865b03d60acc19082450faa04ec0b79241300609a411281430226027c088878505b2257c3df87db0fae05948fe87e30f7216eca0c83650ece076c138815e82df0c8415981eb093a))) (q (ReplayFast.packedGroup 6 0x3140a28a9c81c7011414a90cb0dea0bd405080e3156619ccc3b8985112a2a744298eb12d3629ca071c6f501c619cc03540e3802a028437a97f730ee261444a888f154247f44108eb114ee0dac9b882d3097d01ae2f98528808b0d34015c0f103a2028400f8341219600ac33294bd00d64b7c00a81690a0227847d582d31e2500ae078801f0682432c00382f505f6011433980fd0056264408485f31c4100ae00a86f501c64e1c0158eb124d601441908147821e28ca07ec341219607d2022c0f106820054012873502ea0112078c0fd003e001c17d831f050a051c844873501e241fc6c2819902ee169c13a82d31cf10526af68ab8828f005417d908901e2361477c82d31f3d05162a7888a827f0a240b08176826f503c2da41218df61cba08fc49b0999046637a849d2e4e498208ac81f1046419c45192f8820738241688e2a81fb0d0400a40f9893e3e3c1698fe681e752e4a5140f1a1b24aa407e831681df199c20c403f807e399a075c12f0b3d03a6385911681b7263c0bb405980b2229a06ad7f302ed034627d81bc819f1bf419e40cd9b4a0282064c5391b0d02ae53c800f157d01ae035806901d603a408140a9ab4e589c05597690d7a01ac03480ee80530cdc014408d90ae4dc203fc2671d9500e6179803880fb0384a9d4079a3060192001c58d0005014e2af80a080930d2400f834a8063039418d401f802601241a18015068a07f478682e900f2014c865926b234600c40f7962708ce3c441358e75003e52e47d98ea915a6397203cd47120fe05c2029c3430051012684c819f068600541a28f1b059e3fe2019d86100c900c61a191a30369007e865801e805755c47b04029850a0052012ceed1e21007608a9442802b0054804900b00565fda00ac0151e5200947798137005215dc00e8f69006206fc014801d004a3814015c0e12019007600e80298052005479480251de600ac1df83cd2006539c8079005002a3ca40128ef3026e00bc3cc87930f62403401980f9084608947f48fd3068a3da40098e468067035c06680491ed100aeaa38013005240147b480d700a500a61e480292a8e3da2014c02b1e8e00a400a8f29006607ea014cf47004a3bcc0148254805701e401590010372402a015c0790056152c805402b8a1a130403e83c901d6055c03080151e52009477980f3026e00bc805802b05f6488203ec50d0982005479480251de603cc09b81210f261ec47b4807d0b7a38fa03ed595201501e628690cb0792009400a8517264e056491081ef03c201fa029c0151e52009401d8ef2809306847484025a97a00547948f6900920d447a380250aee00c4a7f402586a23d1c0249391201240347b480151e52402c050924b30f238fc02984c1098a400c21983bd0736009408c40539f3a1e548ef813900f20fdc3d183ef19710126a5d9391011a402cc3c900b025e492c050403181ae00c48024033819e014c71f4031819e03240188e3f1d2211bc9c140319b5a035406780c91fa638fc748938301b610142078280805361e477b401d8b1e402a00ad00d033e3da406880f1028a15dc00a90092496402c018834b034a3d1c7ff81a90296051c748807d05ee3f4c014811f2002403c01980a91bee1e2c00e8048802b06a40d28f471ed20344748807d0292400c9c88ef3027e00547ff82f71fa6002480284250f6900560a49003034a3d1c748814d01a200547ff4149829a05142bb81331e7105167b480d1069606947a38fff03523a440a2813f21323bca0a2c859015309ec024401580fa3da47f481450f6a02a417b842504f63f4c80280151f7d04ae09780a081e303240d48e9081a342640d2812a80630ec41dc83ab006240048079003201a10241ba843307d627744f5848c80a703249348e908057084c0158233046a08a40038fe9201e3efc1d98195056e0344802840d1c7d01261708fbe80630eac1d8900306aa4002015c23101e100a611b83c301da00aa00ac22b02a9003e0a48165002a014c00780310d36194c1f78049154a49c454c8029030101260a48165002a014c007803122aa01240bb81670576179c2f682e68093003c0b2801500a600c40248167b0de21ca024d1550fc228ca018c675158625cc551400f802a00c40298ac302ca3694050855b002a00c40298ac302ca369405081670ca6052400a803102ca19d40298ac307de369434d8a3d14ce01240bb80a1152e55b40078abb2cd25742018c165071a005434d814907de00c40c0c48d2fc500c632981650cea1a6c029814924f6229442986a7114621040c0829513ce07440188a991602585a0b3c56503a200340eb4053802a059c1f780530a950606329821524f505aea30974882cf05940a4865307de1a6c0b3816b091a0284bfb893520ca40fc54f92f50a1905ae0b2801502ce194c9ec85571d82412c27c8a9719062a320b3c14907de1a6c0b58015029215440b385412eda4bf4760974b1525059ebb68a971d825d2a00ac21d000b00140b2814907de1a6c00a8181001f059c00790468303466c84887490c6e18e40b780512cc616cc0d1416f80ca457c0e9401582ca0f4433a8149014200541fc88492fee15ea00ac0a102ca5c0c6d28ab6800b05241f7869b000a1cfc00a816b891a411200ac21d000a1cf4377831f0e4a05941e886750292194c1f7833500a206cc0c6817703a2) (q (ReplayFast.packedGroup 6 0x4a7cc0897f727fa179c3479361152a1c24978408187de000404780a1012602042a197671566021c550408dafee02841f78a3b02121994344942906d64a7c8138a392f521432040c56914121464000808f0142024cbfb86f5013e05dc34080a711720ce418f808123460b34167808d1565029ebfb80a107de2984532836b253e19943449429204e050c286409f813205f407998111565025e0be81768127117433986530dea2e44ba99703126a2a4454e8ceb1561023e03b87450e860c7c19a808f01fe005a047c53b0aee023c5308a2b14ba07ac24e81d11a5a13d4095408f80021d34001853b00ee1bd40478ab3137222e40bb408f800219641b58089241226e42f3817706723912044c089147501de00086f50c6e199403b8ab314760dac044853b110e05bc24c8e1314c9022608d8aa080ef18c41f78001002e5f242aa806506ae01dc5308a2b0be60dac0f5902f28563e8a03bc64d056602240848a9d048a0f4c24e807712522ac2044c6730be658bca2b829510622b8c0bb40178002074c01186f50e3e126c27c8cf514c216cc0e588b902f62ac2000c253002e03d4009808f000a29a400080a101122a64165849b012e024c51f8669058a2ada04bc6d50dde221c05a40938112004c07a80010142094c53482b3011e005c002869b0e8a1d0c51f831f0a76038412280b5154a56c40ae81d1280a04ac02781af069e04a4a9994df2519022600980f5000202841298a6905661c8c0478017000a5f2403b8aa5157a0f4c24e85a30dee19c443395a5147d000600980f5011e005c00286530e4a1174b818935156e2af433486ef0d1e0224675800100e90226047801301ea005c00282530ca6117449a8abd2e062adc33486ef013205dc33b8a6905661c8c54c82cb09360224b76862907f1023e00980f51582004c07a801704a6024c05a8ab7012e0284bfb8a3f06d6196453482b3048a0c8437181eb0f56213c0478a8b0fc6126c186975b00ad025e00b836b0cb21684129801301ea29a415987230cca14ec3a49767147e0c7c36a82450dc62154443884f05ea2a2c1e8810516d22af4b3c81768127094c00980f514d20acc3918665002e0fbc9658141157a28fc2d186f70cc2091404980030a7626e4552817707a61274bd54093802603d400b83ef04a6050455e86f70b464b2c3778a6905661c8c33287250142150cbfb80931532126cb7087b91026207c30684b715160d8434483e52e0e386c0ef82dc81270fbc25289652da6062a027c01f15ee31f4289812e802f03d4062804f002e14fc965809e802f013c04980a1012e19b4391809f0dde5a240098a3f05661274bfb8321014e005c063893b0ade0d8413f8a8a818f004c377866d05961434bfb80a11bb65bb200bd7f70a32094c5e180170e1604cc14e80c7035e041cbc240a7893a0acc3778723234636a456096ed039641941658abd196a2a2a04fc013156d025e0098aa513b22ada027c04f01ea024e129809e809f03d405380c50026013c3328aa50566310c29e83df063e053c51f815d048a0c343f391fd0f9641f404b836101262eda062c72d0189029e39680a7018b004c0f340a780da029c02780c4814f029c0098a3e814f0f7c29e87230b42004c1598fbd014e213c0ae85351dca126416587b8818b004c55240a785663ef4122832118c501d600e811080e3307402b404595560282015ca6f001e2a8200ec0170092004c0158017002a007c003926f008a073409f801d04b603140cd80712a5e01d4a888f9f1e4639e479e83f504ea032c05387a4818b001c09f8f8300e3544492d402b802e005400f800724de01140e68b1903421cd47c18013003a097c7218e15060600ac534401d805628fa00bc0e30342066c2b7856503a2004c9378341008a007c0e481cd002e01c4035801f0142001c26081b70a8a03a47a68ff71e623a9400e817f2e2e032c832829080e3007c00381770a8a00be80d82751d49005e00b818301c606842b7856503a2004c050926f0682011400f81c9039a06dc19a8007005e01c40bb83fd229652f407480c5052e0ce451540718142001c017806b01d2028437a8aa71162210403897f70b0101c634f9192805f2a945458a3f005e01ac8328ac0805f05dc14b84651581005e07181a10026039c00b81cd0392007c035817700e20d04003813f19fa08a4a5e80c50b4e09d4086835d1d41005e00f801303a249bc00380e30ade01c47c980e70426068405084c1008a06dca5e80e9005e115c34f8017151500be74f8f2d1e16410428184ff019600bc94740e9950e53dc56040e780e2039c071c341008a07440e48243298e03a2035c28901e23862022c0e3033a007c144819f00d6011400540f1884e2262071d09901c60d040cf95110f9d038e1708048818b3fac77c82d11f3e5444144838902ed01ae0cf901c808b3d4473e82711d0900ce022806b00660a9c0bb86810dea0bd47a7874e806701aca3086650e8a322c0228237219600ac3a6812f01c2000c0d6953300664bfc028817703ea0ce458a406b808a0a5486582f501c601ac34086790ce605240bb406b818a44d486586f500d629dc32c836b026e179c07980f115420f4c16d92d1150e4d8454a40f18dea222c29d854d21221d243a78a950d9e18c4b8740c5a26a432c37a8ab314e619cc329800f2876179c07993611522) (ReplayFast.packedGroup 6 0x403f409f8002200204ec0011d99026600091ec812f00045514095800228f2049c001152d023e0008a66811b000455d408980022a22043c00114f102060008abe80fb0004481407980022b0a03bc001066d01ae000854a80d3000455a4065800201f2031c0010a91015607c8ed4808f16640aa859a80730324057403394d6003c54340198cc2006200dc23103c1001669380ea80071514000c0130006057c002817700021bd401c831f1172000c0198001000a05dc340801b00aa297201cc003006619b4002817700021d14028829b00021bd40a34033800600140bb80010dea3ac493c804700a1000e00281770006000437a8a2d00720f5c52b40058006018c51680010006018c00280a10066199494482a70362179c53a8679006e0c1c00e834f05ea3882019c063000629dc00080050142000c03191a52fee019465d8c1d006629aa031c063049e01e2031c0690002001437a874d00c64a241788a6527fa0acc0878aa10bee047c011406380d601a4000800501421bd42f39193112a22348fe9067233261b40318a65150e2acc08783db0dde5a2455080990bee15a48c24063800261b433689b911ca0f2c2438a8300c607240b6406b80d2000400280a10dea01ac8c9888d20ce61b451d88e5145d01ae03485e7251228ea034c001000a028437a806911620194420919312de179c1788a3880d32a9c00040658caa1a6c00080050142000c37a88b3116222bc3e58861108242148c9977912de179c2fd85f905e204b407983fb03224494159824506420794186980304d21de43c2952a800b000c00086f5000a14fc29d806514de043c52b4033827a0c1a002c003000a006c8d98a568037057c028928a800b4b2c00280030002074400d8a77156628ecb1497a50cb608245438aa107aa023a00dd2cb00021bd47b38673154e044c203401791622a9a002c66502f1000e00086f5003600143328017000614ec1f08c8b00d20142001c033002e0014332801b0dde000437a874d00ca01440358c8b000626e40bb86cd07ae22cc457914f145e56cc8a28a9c80d7000400d806500a2005c00286650dea01a618f88b902f205da019c017000a199400d86d500021bd4443921700ca0a9c02881770066011e18f88b8806700cc0004017803601a40288017008e000400286650dde0fbc054807703d60a6c035817680ef005c02380a1000a1a6c00d86ef011a179cc0840698036011c36a944d00c9005e00d800100d2005c028406980361bbc0238001000a1bd40878a9d02120a6c04b4047800a199400d86ef07de000401c8051008e05dc94489b9079625a403481b10c21011e050829b017100e60008017866a00ca002c01b0dde000400280170142021c0534017802e006c377800515660dac32c85a10dae1b54000871f110e082454383d1147641f4427915b048a0904028985f02ed005e00d86ef000a0224559400580361bbc36a86cf00021d34392800501260284443806500a200e441881770d2e501400b8077094e0bcc00681168073006c000874d000a1b5437780930142221c457914f28ae323454e401b808e49d402380811aea011c1f780010e9a028401c85a30d8e006c00280a7012a065c458986d1509025600080a1008e1bd4b7a401b8102011c1f7801b0072020402383ef0cd215a405880a10a1a14046e9403981420204023866907de0004392809d07ca15a400d80b10a1a140404a809f02ee1a5c1b9803912a6042c0c4409f87c6000200dc56907ca19a4392868905ba027c846818f02e6006cc078ca72ca2449204fc0a1000246f4011409d813a00040508081008e19a41f786f50e9a1c7c002809f2346369418f8a5911720acc0bb96ed251226e424d896900ae5484bb8409f8cc21c7c5328209150e09141e8906d30d90276050809d0142027c00080b99b4a28ba058d7cd2209027ebfb80810ad20f9402386690e4a28ec344904d05ba4c9c286939106ce36143e7409d830a000204ac18514c9020604a83ef0102150cbb34095800202040508095030a2a8204ac0470102028408c80008103011c33483ef00021bd438f90cb25960c7c0708081050602540bb809d013e00ac5508697013202e454f409f808e0acc96580010aee1bd40e8812b001a0eb4011409d94ca297433983d325a203fc02b40958aee1a04a9c8a6514ba28ac14b83d325a2001c02b801f001a04aa040c74d00064ea44dc817711721c7c52e8a2b03220404646404780021bd43a68081012a027c023809d0cca5d9c8d18003063e26e40bb80b111722982058c6810dea19640588a7f145e29641e9808e81631964340871f07a202c445c8a2a81631684120877d0966207414a828c813b00043a6800507de08245438ab314ca00ac51d83d12e9a2fc2023c09f012a00043a68081000a0fbc0588209150e2acc532804500560f442d08659008e202440a896d101a0272058c09f17b65d9a04fc0950102000404f80a1016219940608da5150503060508da5145e296494f829b150a06c40bb40b180021d3400280a79b4a2a1a04fc09500021d3404080050a765d9c51d8a871566299412285a1122a22ccc36409581020cd403291a31a8a00043a68005019a2a1a035c421054e03041d1922d00d638ac73c81350392025405892b4811f09142d086f50e3e4582019c0330091021e37a874d1566)))) (q (q (ReplayFast.packedGroup 6 0x41fc0548014800b007c024800500e2008c02b809f000605cc1b380be804705dc00280152036049401183390131001602482370002009c004801f20fe0abc05980ed0009009e8398009000641fc0274009803e14ac0138011007e01ac05984dd0a56007c0138011007e01ac05982a701160024009852b003e009c008803f00d602ccb1380a1098242548228f7b09b23a1c79893910272010c78c40098a56007c0138011007e01ac05986b30d621ab4004834b20a215bc048816a807f009c008801f007e0d2c17e8192807f00fc09980410cce009c008804708364fbc00080a50629011e00f8410808300fc01382a70556000c04f8057094a05cc0998068807f009c008852b003e000405990730005009e00f80010e56156c03e803f004e534c028855d00c606bc18982ea807f01f403b801f0002156c155814d22fe01cc92f83c5079a0ccc31f80ef00c6011c89e4027803e0a9c156973301c2004c038800100fa01dc9c885770d3645fc92f80c31bda009c1f788c9030e048cb0095111c7a381c0e087b70ffa11b41d48fed1f4a0b447814027803e0ab4153800122fe030c0d580770ab60aac01380290d561abc020817107da0dda013c2ad054e004c00f8071000245fc061973301c200fc03e925f1bda0ae403b93910aee0aac19980a3063234940b882e91dd6009ca8896531bf6087c07d8e0680fb01dc15382ab003e11e42c481dd2afd01de00f80010e560a9c15580eb03861ac4356812705da0bf4094815b297606aa034c70b2f0a0ff427983971d85011e0a681a5008d002600f80090695010615582ad00520122018c2d11ea900b673b9252802301dc020801105560a9c0098085067e007c14a831f014205dc34086f50e9e22cc45888af0f9621043b5873300fa0254120924100d2049404984fb21de1c5c2f3822705f245fc018925f011a17bc286802c808300441538013011e02140208077014228fc0bb807b15325a442b78aa51b262a2a020c013011e01e2018c6630bfa1a1438493a91c1a01042e24011811e004c0088079011e00440578085002600c405e809b078e312204dc31f304e2294429808f01360a5405640bd8142023c008801300f500c6042856f0022004c047803715310046009801101020214018856f0dea004c18f8a3b0412144205cc0bb168d00c60428013010200c42b480a68063004c18f8a95147608245064011810a004c0478295063e19cc05080b900020b2c04e872b0e9e012c45988af089a115c22e91fd0ed6609c0088089010e02547de85690d1e01a400180311e5502e6339856f0aca588c0449065012d02be047806c813719440098078811f14ac04740918d6a0f0cc05408f810a15ac9378ea7003e1c1405090cf000602e2016c7f1005a3dfa042c01f010a023c0d74085810a023e828800302ea0002042c085057e0002016c02d2cc1021619f95ad21321f3a03ac013019e28c2032ca3328fe28c202bc065013d01461568689003e15740ea837902460122008c0110101010620f85de8073045425c403780f60282011c0410142023c0118a570cba00dc53486f50072014423c8a650ce602a4a3d4051808202840e880390aba00dc534802314ae023c02881d5001a015c93d947f262e1cec4518a5d14c2179cbc783e52d4a18c4331844102ee29945159619048202a414b80bc80e3003405b40398082028401b8a690046295c0478a5922aa29742a9800f14ca0f4433f86f50cba28ac6f3947b064e0c7c87f8176806f010414c40238152023c02080a1006e29642ae846f00463a9cc138a69113a074483381d5001a01c2011c0410142299414c802314d100de0478041014200dc5328299007229a49a18a5c806f023c02080a1304e2274ad0906714d2497401b8056808301d40208ea714d101d652c807514ba0104534808f0122015cac0804114d2023c53292f50136064203ac08f00ea015c0428bc714c90216020852b14d101d6047804114d215dcbfb86f314ca1a1c3ac4041811e1bd49828a5d0082015c46a849b09ee4bec08a90a3063a299425b844d105e0d8481b837d00ea02bc33383df083228ac934908b2da22274ab08a5880eb010402b86f5011e0c74417903706fa4bec851844d11aa29949828a5d2cfe619c52c4041811e010452c845b30d90106020808f0dea4c1452e84a50e5215dc02886890ac24234847806b0cce0884179815280831bd4047946314c9008e37a808f004600e6020803914d101060208a59288e015c047925d115e1dac03a9295145501d6a238057011e1bf4a3f84f90936297420a83610082296492e88b11046210425d82cf0e2d0106b7e854f010900de37a944700474c1452e401787060222008c08d0022023c00b81250125005e2f686730b2a00dc04480a10aba44e4459886110a60cac06d80948023027417f85ed0022028401b802301ee0224099801d027a15bc03a981b02ee02fc19c84f50081004604e82ff03a2005c2f686f50ce6217c42096b92d3a1c4c0fb837d09ea23340978057112202243a7855d002222ca060c24706721a043a840b995ee31f428a9253212902c623c855d0275024625091db107220bc0488d3b0b8e07ca057c01314ad01ee03d807880c308c40f682bf00ed00a61e6815900c1000600080288157000405540a980020a12026c0010099029e000829e80ff) (q (ReplayFast.packedGroup 5 0x1ecc8ef804c80a7040c71a404daaae52cc735404783a200a4000855b000e06ac02382e88097007c024804f007b144c0eb402f800207442bb82ff04d600bc80e8f7d007a0702003c177003e00040058007069a0a5c02e831f146601d451f4005800a570a00fc12500010036006801e805f00048d4819b005300bc070859f001a012c0d3855d000e5664004800f1a4e01346558028809b09ac02d404b81c200bc14a804b0b3e0a5400682c680973a8c008402f81c2069c026804b0aba01a4007960d005e016a011c02300cd012e026857700a6154c2ae855902ba1134025806980460094033404b859602740258aa515162a641ea867522de4caa033c1690041018e504800080bf058c000405d82ee0a5c04a4059908220bcb0b933505ea0474692400b8d36002a00ac0b100290026004801480af10ec00a405587260052028c3dd0029013e34d8c7c80931a6c57b40478d36119a022d7a10029010eba8801480830c2400a403f8a56005201dc92f002900e64f580148043008400a4033a42e0052016c685002900ae331801480531a6c157402788f20052012c48b0029008e244801480231af400a400b8e0a433c0058705284656840118015002602840088007052e28c404a8bc7145d004600895d280471c14ad0875b0eba1c0c320908926ce004400181a7005e001a010c0092239007611d802880370b0c03c40158036017c937801480370054b94801d0026005400d80211d4e228c02c8823108230549c49617059e008a00ec0130df2008427b849b00361c7430c91072622187441c88511541005600d802100da005424d84f726021bf401c811525f60c74851882f01ae13249c5803a802b0054092805e802b00940108577002a0044013805f0aca129400e80210aee1c2c0999785069d009e0098a9500da006c0108733113a419c8a08577004e030401580dd235a2d8405d93fc805700ac5b0813d182900ae099801d00da00842bb801b093a4d44090815d27fa615405c40278266049400e801b0e6622748a08bad01ba4d445c9815d30a9008e37c84f709361c743999313114a228c40a8823105e4c44bc684b920e218a431083bb00750086050801300025684560855b024a029a00fc1d1016d006e0098080800b0014ad08001141e000c00082c101be51c400480051d4e56840118067003603b49ef802d0dd64a9c157401b800251c4160802301be008400295a10142007c098802706de246c015805d062a006c02a8123212900ae072985327ca1c9a013d7bb2acd008e0008005141e0024753802b20fe002401995a1091a01146e2901301560aa40bb868300de09e48fc4005800a) (ReplayFast.packedGroup 4 0x1e002803e8007007c0038a31065e007c00080071462197c002800900061bd46588a7d2246300c0bb4007800200140048003000e44e48d6925d0cde1a040bb9123006a083c5424007800222bc3b582b900021ccc845831f28b6007c0328003800a00fc0038003157a003c51f908b113a229c8a08019154a001405a914500862a2a00cc0a1154a2a6416580d0801f00140018abd005a001c55280090e3a011401c8a7b156e0f4c51f80010036330445285e70022009c545874701a9000e51f8003156e172c8868cc08007001c5528005001200ac00d889d2282000c01980d28007006c44e9141114a01fc00080050056001c552800302ee010412783cf057245ec0ae851e8007001c0018861147e197c37b8aa5000a002433e82410032613453d8a8b00a2496401d4007801e001c050802900f62a62014c00f000e01ac1ef91730001003e04180008017154c031400781c2018a002c007003e002c002835b0125001600f80050142000c273400b800e0014050801f01b23074457876b221200040b181510111001e00f800100162a6401b8005803e00bc0038049009e0744002855d0079001e0e8802f000a017c00340058002156c0e8800f0aee00140178007067e012c0148061008e42648bf81a924be014c0268f5f00623b3a026c1c11dd2))) (q (ReplayFast.packedGroup 2 0x56002800f0042074400480070aba009c00a8055003a0042007c0a1000a0024001800700f2049437a809309f6006445888af105e21048a790ef001e016488585e7010e02340288016803300140048003000e01e4c36913901121a048918176801f000c0508125012613ec003807924c6025c0b18cbf0111) (q (ReplayFast.packedGroup 1 0x5404483d5000a07440038079001a024c01082f50dea00242f38017004a015c075913d09ea057438c92b12655005e00781d1000a008400e802301d5) (ReplayFast.packedGroup 0 0x260004002800f0012000c03480108007000c007800b012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38179 : (runProg 6 (evenMask 217) (s38179,get4 s38179 0) p38179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h60 h64 h78 h79 h86 h91 h96 h106 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s38179 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R (R Z7747 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u91 Z945 91),Z4676,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1950 u46 46),Z5717,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2696,Z6743,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z206 65),Z3835,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,(R Z4852 u78 78),Z1158,Z1158⟩,⟨Z2068,Z5843,Z2068,Z2068⟩,⟨(R u53 Z2821 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4042 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1449,(R Z5165 u86 86),Z1449,Z1449⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z6165 u64 64) u128 128),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨(R u121 Z3036 121),(R (R Z7151 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z655,Z4416,Z655,Z655⟩,⟨Z1777,Z5527,Z1777,Z1777⟩,⟨(R (R Z2479 u47 47) u64 64),Z6469,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3372,(R (R Z7500 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,Z7797,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),Z4714,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨(R u53 Z2726 53),Z6791,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z251,Z3875,Z251,Z251⟩,⟨(R u96 Z1213 96),(R Z4879 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2095 57),Z5954,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2880 u64 64),(R (R Z7030 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4167 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u26 Z1505 26),(R Z5188 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2320 u46 46),Z6246,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7197,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z740 79),Z4520,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1816,Z5555,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6550,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3443,(R Z7542 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R (R Z7836 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4770 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2024,Z5796,Z2024,Z2024⟩,⟨(R u117 Z2745 117),(R Z6850 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z3981 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1280 121),(R Z4900 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨(R u57 Z2920 57),Z7071,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4222,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1644 96),Z5257,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2395 u106 106),Z6326,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3204,Z7351,Z3204,Z3204⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4604,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u68 Z1854 68),Z5576,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2607,(R (R Z6650 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3503,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,(R Z4820 u78 78),Z1093,Z1093⟩,⟨Z2047,Z5819,Z2047,Z2047⟩,⟨(R u53 Z2763 53),Z6896,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4019 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1375 91),(R Z5130 u86 86),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2226,(R (R Z6100 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u121 Z2939 121),(R Z7114 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z608,Z4388,Z608,Z608⟩,⟨Z1712,Z5288,Z1712,Z1712⟩,⟨Z2438,Z6382,Z2438,Z2438⟩,⟨(R Z3263 u95 95),Z7448,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u65 Z845 65),Z4634,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),Z5676,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2661,(R (R Z6690 u46 46) u47 47),Z2661,Z2661⟩,⟨Z3589,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R (R Z7762 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),Z4690,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1961,Z5721,Z1961,Z1961⟩,⟨Z2705,(R (R Z6747 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z213 65),Z3841,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1176 u95 95),(R Z4857 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2073,Z5849,Z2073,Z2073⟩,⟨(R u117 Z2835 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z436,(R Z4046 u78 78),Z436,Z436⟩,⟨Z1469,(R Z5171 u86 86),Z1469,Z1469⟩,⟨Z2273,Z6178,Z2273,Z2273⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7159 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z663,Z4485,Z663,Z663⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨Z2485,(R Z6482 u47 47),Z2485,Z2485⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7813 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z4751 u78 78) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2000,Z5743,Z2000,Z2000⟩,⟨(R u53 Z2731 53),(R Z6803 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3879,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1218,(R Z4884 u78 78),Z1218,Z1218⟩,⟨(R u121 Z2125 121),Z5966,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2884 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4174 u86 86),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1509,Z5226,Z1509,Z1509⟩,⟨Z2330,Z6266,Z2330,Z2330⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7256 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4538,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1825 4),Z5560,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6565 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R (R Z7556 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,(R (R Z7842 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4776 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2028,Z5801,Z2028,Z2028⟩,⟨(R u117 Z2751 117),Z6861,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z3993 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1294 26),(R Z5072 u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2212 u47 47),Z6038,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2927 57),(R Z7078 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4233,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5266,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6337 u47 47),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3208 u128 128),(R (R Z7387 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4614,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u68 Z1862 68),Z5582,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2611,(R Z6662 u47 47),Z2611,Z2611⟩,⟨Z3530,Z7637,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3806,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,(R Z4825 u78 78),Z1101,Z1101⟩,⟨Z2054,Z5824,Z2054,Z2054⟩,⟨(R u117 Z2784 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4023 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5139 u86 86),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2236,Z6122,Z2236,Z2236⟩,⟨(R u121 Z2943 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4395,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u42 Z1726 42),Z5296,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u79 Z2442 79),(R (R Z6398 u64 64) u128 128),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3323,(R (R Z7452 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z879 26),Z4648,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u117 Z1914 117),Z5683,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2667,Z2667⟩,⟨Z3595,(R (R Z7696 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3682,(R (R Z7779 u47 47) u95 95),(R u65 Z22 65)⟩,⟨Z966,Z4696,Z966,Z966⟩,⟨Z1967,Z5726,Z1967,Z1967⟩,⟨(R Z2716 u124 124),(R Z6775 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z225,Z3860,Z225,Z225⟩,⟨(R Z1180 u95 95),(R Z4870 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2079,Z5856,Z2079,Z2079⟩,⟨(R u117 Z2845 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R Z4134 u86 86),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨Z1479,(R Z5177 u86 86),Z1479,Z1479⟩,⟨(R (R Z2291 u106 106) u124 124),Z6210,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3072 60),Z7165,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z675 u46 46),Z4494,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1799,Z5537,Z1799,Z1799⟩,⟨Z2495,Z6506,Z2495,Z2495⟩,⟨Z3390,Z7520,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,Z7818,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4759 u78 78) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2007,Z5749,Z2007,Z2007⟩,⟨(R u117 Z2737 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3883,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,(R Z4889 u78 78),Z1235,Z1235⟩,⟨(R u42 Z2138 42),Z5986,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2901,(R Z7049 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u91 Z535 91),(R Z4187 u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u26 Z1519 26),Z5231,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2344,(R (R Z6290 u64 64) u128 128),Z2344,Z2344⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4550,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u4 Z1833 4),Z5565,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,(R Z6581 u95 95),Z2560,Z2560⟩,⟨Z3469,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z4780 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,Z5807,Z2033,Z2033⟩,⟨(R u53 Z2755 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4002 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u26 Z1302 26),(R Z5108 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2216,Z6062,Z2216,Z2216⟩,⟨(R u121 Z2931 121),Z7085,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4249,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5279,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2430,Z6350,Z2430,Z2430⟩,⟨(R Z3233 u64 64),(R Z7407 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4618,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u53 Z1874 53),Z5655,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2634,(R Z6674 u46 46),Z2634,Z2634⟩,⟨Z3540,Z7650,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3826,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R Z4842 u78 78),Z1134,Z1134⟩,⟨Z2059,Z5830,Z2059,Z2059⟩,⟨(R u53 Z2807 53),Z6941,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z387,(R Z4029 u78 78),Z387,Z387⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5147 u86 86),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2240,Z6142,Z2240,Z2240⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),Z7135,(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z639 79),Z4402,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1744,Z5306,Z1744,Z1744⟩,⟨(R u79 Z2446 79),Z6422,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3337,(R (R Z7473 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z914 u90 90),Z4658,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1928,Z5689,Z1928,Z1928⟩,⟨(R u60 Z2675 60),Z6725,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3611,(R (R Z7722 u64 64) u128 128),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R (R (R Z7791 u46 46) u47 47) u95 95),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),Z4705,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1973,Z5731,Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z6783,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z243,Z3866,Z243,Z243⟩,⟨Z1195,(R Z4875 u78 78),Z1195,Z1195⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨Z2857,Z7014,Z2857,Z2857⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4158 u86 86),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1497 u95 95),(R Z5182 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2295,Z6226,Z2295,Z2295⟩,⟨(R u60 (R Z3076 u58 58) 60),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u60 (R Z3076 u58 58) 60),(R u60 (R Z3076 u58 58) 60)⟩⟩,⟨⟨(R u79 Z733 79),Z4510,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1808,Z5551,Z1808,Z1808⟩,⟨(R Z2503 u128 128),(R (R Z6530 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3427,(R (R Z7530 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4763 u78 78) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2012,Z5791,Z2012,Z2012⟩,⟨(R u117 Z2741 117),(R Z6844 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3907,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4894 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6009,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z2908,Z7058,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z551 4),Z4212,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1568,Z5249,Z1568,Z1568⟩,⟨Z2376,Z6306,Z2376,Z2376⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z7304 u47 47),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z771,Z4595,Z771,Z771⟩,⟨(R u4 Z1838 4),Z5570,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2584 u58 58),Z6630,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3477,Z7576,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1079,(R Z4815 u78 78),Z1079,Z1079⟩,⟨Z2040,Z5813,Z2040,Z2040⟩,⟨(R u53 Z2759 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4014 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u26 Z1313 26) u58 58),(R Z5113 u86 86),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨(R u121 Z2935 121),Z7093,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4376,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1694 65),Z5284,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2434 79),Z6370,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3258 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4624,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u53 Z1891 53),Z5672,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2649,Z6682,Z2649,Z2649⟩,⟨Z3566,(R (R Z7672 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3830,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1143,(R Z4847 u78 78),Z1143,Z1143⟩,⟨Z2064,Z5837,Z2064,Z2064⟩,⟨(R u53 Z2817 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4033 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u60 (R u26 Z1410 26) 60),(R Z5160 u86 86),(R u60 (R u26 Z1410 26) 60),(R u60 (R u26 Z1410 26) 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6153 u46 46),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z645,Z4406,Z645,Z645⟩,⟨(R Z1763 u106 106),Z5521,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2472,(R (R Z6446 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3353,(R (R Z7483 u46 46) u47 47),Z3353,Z3353⟩⟩,⟨⟨(R Z938 u27 27),Z4670,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1945 u46 46),Z5700,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u60 Z2683 60),Z6733,(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3642,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R (R Z7753 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u91 Z948 91),Z4678,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1952,Z5718,Z1952,Z1952⟩,⟨Z2698,(R Z6744 u46 46),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z207 65),Z3837,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R Z4853 u78 78),Z1161,Z1161⟩,⟨Z2070,Z5845,Z2070,Z2070⟩,⟨(R u53 Z2822 53),Z6976,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4043 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,(R Z5166 u86 86),Z1450,Z1450⟩,⟨(R u42 Z2255 42),(R (R Z6166 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z3037 121),(R Z7154 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z657,Z4418,Z657,Z657⟩,⟨Z1782,Z5528,Z1782,Z1782⟩,⟨Z2481,Z6470,Z2481,Z2481⟩,⟨Z3373,Z7501,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z7801,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z4715,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1978,Z5737,Z1978,Z1978⟩,⟨(R u53 Z2727 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z254,Z3876,Z254,Z254⟩,⟨Z1215,(R Z4881 u78 78),Z1215,Z1215⟩,⟨(R u57 Z2100 57),Z5957,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),(R (R Z7031 u46 46) u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4168 u86 86),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u26 Z1506 26),(R Z5189 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2322,Z6250,Z2322,Z2322⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7214 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4530,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5557,Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6553 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,(R (R Z7545 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,(R (R Z7837 u46 46) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4772 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2025,Z5797,Z2025,Z2025⟩,⟨(R u117 Z2747 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z330,(R Z3982 u78 78),Z330,Z330⟩,⟨(R u26 Z1290 26),(R Z4903 u78 78),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2191,(R (R Z6025 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u57 Z2921 57),Z7072,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4224,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1646 96),Z5259,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6329,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3205 u128 128),Z7357,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4606,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u68 Z1857 68),Z5577,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2608,Z6654,Z2608,Z2608⟩,⟨Z3505,Z7610,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,(R Z4821 u78 78),Z1098,Z1098⟩,⟨Z2051,Z5821,Z2051,Z2051⟩,⟨(R u117 Z2780 117),Z6899,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4020 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1377 91),(R Z5132 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2230,Z6106,Z2230,Z2230⟩,⟨(R u121 Z2940 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z609,Z4390,Z609,Z609⟩,⟨(R u42 Z1717 42),Z5290,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2439,(R Z6386 u46 46),Z2439,Z2439⟩,⟨Z3317,(R Z7449 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z859,Z4642,Z859,Z859⟩,⟨(R u117 Z1909 117),Z5678,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2663,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2663,Z2663⟩,⟨Z3591,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z956,Z4692,Z956,Z956⟩,⟨Z1963,Z5723,Z1963,Z1963⟩,⟨(R Z2713 u124 124),(R (R Z6763 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1177 u95 95),(R Z4858 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2076,Z5852,Z2076,Z2076⟩,⟨(R u117 Z2836 117),Z6990,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4047 u78 78),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1471,(R Z5172 u86 86),Z1471,Z1471⟩,⟨Z2275,Z6182,Z2275,Z2275⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z664,Z4487,Z664,Z664⟩,⟨Z1791,Z5534,Z1791,Z1791⟩,⟨Z2487,Z6486,Z2487,Z2487⟩,⟨Z3385,Z7510,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R (R (R Z7814 u46 46) u64 64) u128 128),Z35⟩,⟨(R u68 Z1002 68),(R (R Z4754 u78 78) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2001 u47 47),Z5745,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2732 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3880,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1226 96),(R Z4885 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2126 121),Z5970,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2892,Z7038,Z2892,Z2892⟩⟩,⟨⟨(R u79 Z526 79),(R Z4182 u86 86),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1510,Z5227,Z1510,Z1510⟩,⟨Z2334,Z6270,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7279 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4545,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1827 4),Z5561,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6566 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3454,(R (R Z7560 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4777 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2029,Z5802,Z2029,Z2029⟩,⟨(R u117 Z2752 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3994 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u26 Z1296 26),(R Z5104 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2213,Z6042,Z2213,Z2213⟩,⟨(R u57 Z2928 57),(R Z7079 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4234,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5267,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6342,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3209,(R (R Z7391 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z791 79),Z4615,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1863 68),Z5583,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,Z6666,Z2613,Z2613⟩,⟨Z3531,Z7641,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3808,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R Z4838 u78 78),Z1129,Z1129⟩,⟨Z2055,Z5826,Z2055,Z2055⟩,⟨(R u117 Z2785 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4024 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5140 u86 86),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2237,Z6126,Z2237,Z2237⟩,⟨(R u121 Z2944 121),Z7132,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4396,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u42 Z1729 42),Z5301,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u79 Z2443 79),Z6402,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3331,(R (R Z7458 u47 47) u95 95),Z3331,Z3331⟩⟩,⟨⟨(R u26 Z882 26),Z4650,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u117 Z1917 117),Z5685,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u60 Z2668 60),(R (R Z6710 u64 64) u128 128),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3596,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R (R Z7783 u46 46) u95 95),(R u65 Z23 65)⟩,⟨Z970,Z4701,Z970,Z970⟩,⟨Z1968,Z5727,Z1968,Z1968⟩,⟨(R Z2717 u124 124),(R Z6776 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨(R Z1181 u95 95),(R Z4871 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2080,Z5858,Z2080,Z2080⟩,⟨(R u117 Z2846 117),(R Z7007 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R Z4142 u86 86),(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨Z1481,(R Z5178 u86 86),Z1481,Z1481⟩,⟨(R (R Z2292 u106 106) u124 124),Z6214,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R Z7166 u64 64) u128 128),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4498,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1802,Z5538,Z1802,Z1802⟩,⟨Z2498,Z6510,Z2498,Z2498⟩,⟨Z3422,(R (R Z7521 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3722,Z7821,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4760 u78 78) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2008,Z5752,Z2008,Z2008⟩,⟨(R u117 Z2738 117),Z6837,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3884,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4890 u78 78),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u42 Z2145 42),Z5989,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2904,(R Z7050 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4198,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1520,Z5233,Z1520,Z1520⟩,⟨Z2345,Z6294,Z2345,Z2345⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R Z7292 u64 64) u128 128),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4590,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u4 Z1834 4),Z5566,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2576,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2576,Z2576⟩,⟨Z3470,(R (R Z7566 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z4782 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2035,Z5809,Z2035,Z2035⟩,⟨(R u53 Z2756 53),(R Z6874 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4004 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u26 Z1305 26),(R Z5109 u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2217,Z6074,Z2217,Z2217⟩,⟨(R u121 Z2932 121),Z7090,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4250,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),Z5280,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2431 79),Z6354,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7408 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4619,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1879 53),Z5657,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2635,(R Z6677 u47 47),Z2635,Z2635⟩,⟨Z3545,(R (R Z7651 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3827,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z4843 u78 78),Z1135,Z1135⟩,⟨Z2060,Z5831,Z2060,Z2060⟩,⟨(R u53 Z2808 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4030 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5157 u86 86),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2241,Z6146,Z2241,Z2241⟩,⟨Z2999,(R (R Z7136 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z640 79),Z4403,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1760 u106 106),Z5308,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u79 Z2447 79),Z6426,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3341,(R Z7475 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4659,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1931,Z5692,Z1931,Z1931⟩,⟨(R u60 Z2677 60),Z6726,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3613,(R (R Z7726 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3692,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),Z4706,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1974,Z5732,Z1974,Z1974⟩,⟨(R u53 Z2723 53),Z6787,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z248,Z3868,Z248,Z248⟩,⟨Z1198,(R Z4876 u78 78),Z1198,Z1198⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5865,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2859,(R (R Z7015 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4162 u86 86),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1498,(R Z5183 u86 86),Z1498,Z1498⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6230 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R (R Z7171 u47 47) u64 64) u128 128),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4511,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1813,Z5552,Z1813,Z1813⟩,⟨(R Z2504 u128 128),Z6542,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3428,(R Z7533 u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4764 u78 78) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2013,Z5792,Z2013,Z2013⟩,⟨(R u117 Z2742 117),(R Z6845 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3967,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4896 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6010,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R Z2909 u128 128),(R Z7064 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4218,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5250,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2377,Z6309,Z2377,Z2377⟩,⟨Z3201,(R (R Z7306 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z773,Z4598,Z773,Z773⟩,⟨(R u68 Z1848 68),Z5571,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2585 u58 58),Z6634,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3498,(R (R Z7577 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,(R Z4817 u78 78),Z1087,Z1087⟩,⟨Z2042,Z5816,Z2042,Z2042⟩,⟨(R u53 Z2760 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4016 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z5114 u86 86),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2223,(R Z6086 u46 46),Z2223,Z2223⟩,⟨(R u121 Z2936 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z595,Z4377,Z595,Z595⟩,⟨(R u65 Z1698 65),Z5285,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2435,Z6374,Z2435,Z2435⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z7440 u46 46),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z833,Z4626,Z833,Z833⟩,⟨(R u117 Z1900 117),Z5673,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2658,(R (R Z6685 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3568,(R Z7674 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3831,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1146,(R Z4848 u78 78),Z1146,Z1146⟩,⟨Z2065,Z5838,Z2065,Z2065⟩,⟨(R u53 Z2818 53),Z6965,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4034 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5161 u86 86),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u60 Z2248 60),(R Z6157 u47 47),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u57 Z3010 57),Z7147,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4407,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1764 u106 106),Z5523,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6450,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3355,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z940,Z4672,Z940,Z940⟩,⟨(R Z1946 u46 46),Z5701,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u60 Z2684 60),Z6734,(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3645,(R (R Z7732 u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R (R Z7758 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z950,Z4680,Z950,Z950⟩,⟨Z1954,Z5719,Z1954,Z1954⟩,⟨Z2699,(R Z6745 u47 47),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z208 65),Z3839,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,(R Z4854 u78 78),Z1162,Z1162⟩,⟨Z2071,Z5846,Z2071,Z2071⟩,⟨(R u117 Z2833 117),(R Z6979 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4044 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1458,(R Z5168 u86 86),Z1458,Z1458⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6170,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7157 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z658,Z4478,Z658,Z658⟩,⟨Z1787,Z5530,Z1787,Z1787⟩,⟨Z2482,Z6471,Z2482,Z2482⟩,⟨Z3375,Z7502,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,Z7806,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),Z4718,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,Z5741,Z1984,Z1984⟩,⟨(R u53 Z2728 53),Z6796,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3877,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R Z4882 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2121 121),Z5958,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2882,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4169 u86 86),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u26 Z1507 26),(R Z5192 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2325,Z6253,Z2325,Z2325⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7237 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4533,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1818,Z5558,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6558 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3446,(R Z7548 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4773 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2026,Z5798,Z2026,Z2026⟩,⟨(R u117 Z2748 117),(R Z6859 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R Z3983 u78 78),Z334,Z334⟩,⟨(R u26 Z1291 26),(R Z5064 u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2198,(R (R Z6026 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z7076,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4228,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1649 96),Z5260,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6330,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3206 u128 128),(R Z7358 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4608,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1859 68),Z5579,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2609,(R Z6657 u46 46),Z2609,Z2609⟩,⟨Z3527,(R (R Z7626 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1099,(R Z4822 u78 78),Z1099,Z1099⟩,⟨Z2052,Z5822,Z2052,Z2052⟩,⟨(R u117 Z2781 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4021 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1381 91),(R Z5134 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2233,Z6110,Z2233,Z2233⟩,⟨(R u121 Z2941 121),(R Z7124 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z618,Z4393,Z618,Z618⟩,⟨(R u42 Z1720 42),Z5291,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u79 Z2440 79),Z6394,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3319,(R Z7450 u47 47),Z3319,Z3319⟩⟩,⟨⟨Z864,Z4644,Z864,Z864⟩,⟨(R u117 Z1911 117),Z5679,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2665,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2665,Z2665⟩,⟨Z3593,(R (R Z7687 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u91 Z958 91),Z4693,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1965,Z5724,Z1965,Z1965⟩,⟨(R Z2714 u124 124),Z6764,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3858,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,(R Z4868 u78 78),Z1178,Z1178⟩,⟨Z2077,Z5853,Z2077,Z2077⟩,⟨(R u117 Z2843 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4048 u78 78),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1472,(R Z5174 u86 86),Z1472,Z1472⟩,⟨(R (R Z2289 u106 106) u124 124),Z6190,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3061 60),(R Z7163 u46 46),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z666,Z4490,Z666,Z666⟩,⟨Z1796,Z5535,Z1796,Z1796⟩,⟨Z2491,(R (R Z6489 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3386,(R (R Z7511 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3718,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4756 u78 78) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),Z5746,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2735 53),Z6823,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨(R u96 Z1228 96),(R Z4887 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2128 121),Z5974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2895,Z7042,Z2895,Z2895⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4185 u86 86),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u26 Z1517 26),Z5228,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2336,Z6274,Z2336,Z2336⟩,⟨Z3158,(R (R Z7282 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z753 79),Z4546,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1828 4),Z5562,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6568 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3456,(R Z7562 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3763,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R Z4778 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z5803,Z2030,Z2030⟩,⟨Z2753,(R (R Z6868 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),(R Z3995 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u26 Z1299 26),(R Z5106 u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2214 u47 47),Z6046,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R u57 Z2929 57) u58 58),Z7080,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u68 Z581 68),Z4238,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5277,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2428,(R (R Z6345 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3211,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4616,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u68 Z1864 68),Z5586,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2622,(R (R Z6670 u64 64) u128 128),Z2622,Z2622⟩,⟨Z3533,(R (R Z7642 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3809,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1130,(R Z4840 u78 78),Z1130,Z1130⟩,⟨Z2056,Z5827,Z2056,Z2056⟩,⟨(R u117 Z2787 117),Z6934,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4026 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5142 u86 86),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2238,Z6129,Z2238,Z2238⟩,⟨(R u121 Z2945 121),(R Z7133 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4398,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1735,Z5303,Z1735,Z1735⟩,⟨Z2444,Z6406,Z2444,Z2444⟩,⟨Z3333,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4653,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1919,Z5686,Z1919,Z1919⟩,⟨(R u60 Z2671 60),Z6716,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3606,(R Z7714 u46 46),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R (R Z7788 u47 47) u95 95),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),Z4702,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1971,Z5728,Z1971,Z1971⟩,⟨(R Z2718 u124 124),(R (R Z6778 u64 64) u128 128),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z238,Z3862,Z238,Z238⟩,⟨Z1182,(R Z4872 u78 78),Z1182,Z1182⟩,⟨Z2081,Z5859,Z2081,Z2081⟩,⟨(R u117 Z2847 117),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4146 u86 86),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1495 u95 95),(R Z5179 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2293 u124 124),(R Z6218 u46 46),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R Z7167 u46 46) u47 47),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4506,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1803,Z5540,Z1803,Z1803⟩,⟨(R Z2501 u128 128),Z6514,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3424,(R Z7527 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4761 u78 78) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,Z5789,Z2010,Z2010⟩,⟨(R u117 Z2739 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z310,Z3885,Z310,Z310⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4892 u78 78),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u42 Z2151 42),Z6002,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2906 u128 128),(R (R Z7052 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z546,Z4206,Z546,Z546⟩,⟨(R u96 Z1530 96),Z5234,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2346,Z6298,Z2346,Z2346⟩,⟨(R (R Z3182 u46 46) u64 64),Z7297,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4592,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u4 Z1836 4),Z5567,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2581 u58 58),Z6623,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3471,Z7567,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z4783 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2036,Z5810,Z2036,Z2036⟩,⟨(R u53 Z2757 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4006 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5110 u86 86),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2220,Z6077,Z2220,Z2220⟩,⟨(R u121 Z2933 121),(R Z7091 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4251,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),Z5281,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,Z6358,Z2432,Z2432⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7410 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z811,Z4620,Z811,Z811⟩,⟨(R u53 Z1885 53),Z5661,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2639,(R Z6678 u47 47),Z2639,Z2639⟩,⟨Z3550,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z175,Z3828,Z175,Z175⟩,⟨Z1137,(R Z4844 u78 78),Z1137,Z1137⟩,⟨Z2061,Z5833,Z2061,Z2061⟩,⟨(R u53 Z2809 53),Z6953,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4031 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z5158 u86 86),Z1394,Z1394⟩,⟨Z2242,Z6149,Z2242,Z2242⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7141 u46 46) u95 95),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u79 Z641 79),Z4404,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1761,Z5309,Z1761,Z1761⟩,⟨Z2448,(R Z6434 u46 46),Z2448,Z2448⟩,⟨Z3351,(R (R Z7478 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4666,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1937,Z5697,Z1937,Z1937⟩,⟨(R u60 Z2680 60),(R (R Z6730 u64 64) u128 128),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3620,(R Z7728 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3696,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4707,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1975,Z5733,Z1975,Z1975⟩,⟨(R u53 Z2724 53),(R Z6789 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z249,Z3873,Z249,Z249⟩,⟨(R Z1203 u32 32),(R Z4877 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5868,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2869,(R (R Z7021 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z493,(R Z4165 u86 86),Z493,Z493⟩,⟨(R Z1499 u95 95),(R Z5185 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6234,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4517,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1814,Z5553,Z1814,Z1814⟩,⟨(R Z2505 u128 128),Z6546,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3430,(R (R Z7536 u47 47) u95 95),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R (R Z7832 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,(R (R Z4766 u78 78) u86 86),Z1018,Z1018⟩,⟨Z2016,Z5794,Z2016,Z2016⟩,⟨(R u117 Z2743 117),Z6846,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z3978 u78 78) u86 86),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4897 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z6013 u46 46),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R Z2910 u128 128),(R Z7065 u47 47),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4219,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5253,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2382,Z6310,Z2382,Z2382⟩,⟨Z3202,(R (R Z7319 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4601,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u68 Z1851 68),Z5572,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2602,(R Z6642 u47 47),Z2602,Z2602⟩,⟨Z3500,Z7586,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R Z4818 u78 78),Z1088,Z1088⟩,⟨Z2044,Z5817,Z2044,Z2044⟩,⟨(R u53 Z2761 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4017 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1369 91),(R Z5127 u86 86),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨(R u121 Z2937 121),Z7108,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,Z4379,Z599,Z599⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2436 79),Z6377,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7442,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4629,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),Z5674,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2659,(R (R Z6686 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3569,(R (R Z7677 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3832,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R Z4850 u78 78),Z1151,Z1151⟩,⟨Z2066,Z5839,Z2066,Z2066⟩,⟨(R u53 Z2819 53),(R Z6968 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4035 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5163 u86 86),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u60 Z2252 60),(R Z6158 u47 47),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u57 Z3011 57),(R Z7148 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z653,Z4408,Z653,Z653⟩,⟨Z1765,Z5524,Z1765,Z1765⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6453,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3357,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z941 u27 27),Z4673,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1948 u46 46),Z5704,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2693,Z6736,Z2693,Z2693⟩,⟨Z3647,(R (R Z7738 u47 47) u95 95),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R Z7759 u46 46),(R u1 Z14 1)⟩,⟨(R u91 Z952 91),Z4686,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1955,Z5720,Z1955,Z1955⟩,⟨Z2704,Z6746,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z212 65),Z3840,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1165,(R Z4855 u78 78),Z1165,Z1165⟩,⟨Z2072,Z5848,Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z6980,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4045 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1459,(R Z5170 u86 86),Z1459,Z1459⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6174,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R u121 Z3039 121),Z7158,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z660,Z4482,Z660,Z660⟩,⟨Z1788,Z5531,Z1788,Z1788⟩,⟨Z2484,(R Z6478 u46 46),Z2484,Z2484⟩,⟨Z3382,Z7504,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R (R Z7811 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),Z4730,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1998 u47 47),Z5742,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2729 53),Z6798,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3878,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1217 96),(R Z4883 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2123 121),Z5962,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z523,(R Z4170 u86 86),Z523,Z523⟩,⟨Z1508,Z5224,Z1508,Z1508⟩,⟨Z2328,Z6254,Z2328,Z2328⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4534,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1822 4),Z5559,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6562,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3451,(R Z7553 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3760,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4775 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2027,Z5800,Z2027,Z2027⟩,⟨(R u117 Z2749 117),(R Z6860 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3984 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u26 Z1293 26),(R Z5067 u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2210 u47 47),Z6030,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2926 57),Z7077,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4230,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5264,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R Z2398 u78 78),(R Z6334 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R Z3207 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4613,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1860 68),Z5580,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2610,(R Z6658 u46 46),Z2610,Z2610⟩,⟨Z3528,(R (R Z7632 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3805,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,(R Z4824 u78 78),Z1100,Z1100⟩,⟨Z2053,Z5823,Z2053,Z2053⟩,⟨(R u117 Z2782 117),(R Z6913 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4022 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1387 91),(R Z5137 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R u121 Z2942 121),Z7126,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z619,Z4394,Z619,Z619⟩,⟨(R u42 Z1723 42),Z5292,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2441,(R (R Z6397 u64 64) u128 128),Z2441,Z2441⟩,⟨Z3321,Z7451,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z875 26),Z4646,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u117 Z1913 117),Z5682,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2666,Z2666⟩,⟨Z3594,(R Z7693 u46 46),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R (R Z7768 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u91 Z961 91),Z4694,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1966,Z5725,Z1966,Z1966⟩,⟨Z2715,Z6769,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z219 65),Z3859,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1179 u95 95),(R Z4869 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2078,Z5855,Z2078,Z2078⟩,⟨(R u117 Z2844 117),Z6999,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u42 Z453 42),(R Z4122 u86 86),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1473,(R Z5176 u86 86),Z1473,Z1473⟩,⟨(R Z2290 u106 106),Z6206,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u60 Z3062 60),(R Z7164 u47 47),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z669,Z4493,Z669,Z669⟩,⟨Z1797,Z5536,Z1797,Z1797⟩,⟨Z2493,(R (R Z6490 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3388,(R Z7518 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R (R Z7817 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4757 u78 78) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2004,Z5748,Z2004,Z2004⟩,⟨(R u53 Z2736 53),Z6827,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3882,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1231 u86 86),(R Z4888 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2131 u106 106),Z5978,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2898,Z7048,Z2898,Z2898⟩⟩,⟨⟨(R u79 Z532 79),(R Z4186 u86 86),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u26 Z1518 26),Z5230,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2342,Z6286,Z2342,Z2342⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z7286 u64 64) u128 128),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4547,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u4 Z1831 4),Z5564,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6577 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3458,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,(R (R Z7848 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z4779 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2032,Z5806,Z2032,Z2032⟩,⟨(R u53 Z2754 53),(R Z6870 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3996 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u26 Z1300 26),(R Z5107 u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2215 u47 47),Z6054,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2930 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4246,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5278,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2429,(R (R Z6346 u64 64) u128 128),Z2429,Z2429⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7397 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4617,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨Z2623,(R Z6673 u46 46),Z2623,Z2623⟩,⟨Z3534,Z7644,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3823,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1132,(R Z4841 u78 78),Z1132,Z1132⟩,⟨Z2058,Z5828,Z2058,Z2058⟩,⟨Z2806,Z6940,Z2806,Z2806⟩⟩,⟨⟨Z384,(R Z4028 u78 78),Z384,Z384⟩,⟨(R u91 Z1391 91),(R Z5146 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2239,Z6130,Z2239,Z2239⟩,⟨(R u121 Z2977 121),(R Z7134 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4401,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1739,Z5305,Z1739,Z1739⟩,⟨(R u79 Z2445 79),Z6410,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3335,(R (R Z7467 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R Z913 u86 86),Z4657,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨(R u60 Z2674 60),Z6719,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3609,(R Z7719 u46 46),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),Z4703,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1972,Z5730,Z1972,Z1972⟩,⟨(R u53 Z2721 53),Z6781,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z242,Z3863,Z242,Z242⟩,⟨Z1186,(R Z4874 u78 78),Z1186,Z1186⟩,⟨Z2082,Z5862,Z2082,Z2082⟩,⟨(R u117 Z2848 117),Z7010,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4154 u86 86),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1496 u95 95),(R Z5181 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6222 u47 47),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7168 u46 46),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4509,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1805,Z5541,Z1805,Z1805⟩,⟨Z2502,Z6526,Z2502,Z2502⟩,⟨Z3425,(R Z7528 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R (R Z7827 u46 46) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4762 u78 78) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2011,Z5790,Z2011,Z2011⟩,⟨(R u117 Z2740 117),Z6843,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3886,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4893 u78 78),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6006,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R Z2907 u128 128),Z7053,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4210,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5247,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2347,Z6302,Z2347,Z2347⟩,⟨(R (R Z3183 u46 46) u58 58),(R Z7303 u46 46),(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨Z758,Z4593,Z758,Z758⟩,⟨(R u4 Z1837 4),Z5568,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2582 u58 58),(R (R Z6626 u64 64) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3472,(R Z7575 u47 47),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1070 u86 86),(R Z4814 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2038,Z5812,Z2038,Z2038⟩,⟨(R u53 Z2758 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4008 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5111 u86 86),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2221,Z6078,Z2221,Z2221⟩,⟨(R u121 Z2934 121),(R Z7092 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4374,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1692 65),Z5283,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z6362,Z2433,Z2433⟩,⟨(R Z3237 u47 47),Z7428,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u1 Z814 1),Z4622,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1888 53),Z5662,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2646,(R Z6679 u47 47),Z2646,Z2646⟩,⟨Z3563,(R (R Z7666 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3829,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1141,(R Z4845 u78 78),Z1141,Z1141⟩,⟨Z2062,Z5834,Z2062,Z2062⟩,⟨(R u53 Z2810 53),Z6957,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4032 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u60 (R u26 Z1409 26) 60),(R Z5159 u86 86),(R u60 (R u26 Z1409 26) 60),(R u60 (R u26 Z1409 26) 60)⟩,⟨(R u42 Z2243 42),Z6150,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7142 u47 47) u95 95),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z644,Z4405,Z644,Z644⟩,⟨(R Z1762 u106 106),Z5312,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2454,Z6442,Z2454,Z2454⟩,⟨Z3352,(R (R Z7482 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z917,Z4668,Z917,Z917⟩,⟨Z1943,Z5698,Z1943,Z1943⟩,⟨(R u60 Z2681 60),Z6732,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3633,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4713,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1976,Z5734,Z1976,Z1976⟩,⟨(R u53 Z2725 53),(R Z6790 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z250,Z3874,Z250,Z250⟩,⟨(R Z1207 u32 32),(R Z4878 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5871,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2878,(R (R Z7026 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4166 u86 86),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1500,(R Z5186 u86 86),Z1500,Z1500⟩,⟨(R (R Z2319 u46 46) u47 47),Z6238,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7191,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4519,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1815,Z5554,Z1815,Z1815⟩,⟨(R Z2506 u128 128),Z6549,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3441,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R Z7833 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R Z4767 u78 78) u86 86),Z1023,Z1023⟩,⟨Z2021,Z5795,Z2021,Z2021⟩,⟨(R u117 Z2744 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z323,(R (R Z3980 u78 78) u86 86),Z323,Z323⟩,⟨(R u121 Z1279 121),(R Z4899 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z6018 u47 47),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R Z2911 u128 128),(R (R Z7067 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4220,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1643 96),Z5254,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2388,Z6322,Z2388,Z2388⟩,⟨Z3203,(R (R Z7342 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z780 u15 15),Z4603,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1853 68),Z5575,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2606,Z6646,Z2606,Z2606⟩,⟨Z3501,(R (R Z7596 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1090,(R Z4819 u78 78),Z1090,Z1090⟩,⟨Z2046,Z5818,Z2046,Z2046⟩,⟨(R u53 Z2762 53),Z6895,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4018 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1370 91),(R Z5129 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2225,(R (R Z6098 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 Z2938 121),Z7112,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z606,Z4386,Z606,Z606⟩,⟨Z1706,Z5287,Z1706,Z1706⟩,⟨(R u79 Z2437 79),Z6378,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7443 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4630,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),Z5675,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2660,(R (R Z6687 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3570,(R (R Z7681 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3833,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1156,(R Z4851 u78 78),Z1156,Z1156⟩,⟨Z2067,Z5842,Z2067,Z2067⟩,⟨(R u53 Z2820 53),Z6969,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4036 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5164 u86 86),Z1447,Z1447⟩,⟨(R u42 Z2253 42),Z6162,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3013 57),Z7150,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z654,Z4414,Z654,Z654⟩,⟨Z1771,Z5525,Z1771,Z1771⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6461,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3359,(R (R Z7488 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z942 u27 27),Z4674,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1949 u46 46),Z5707,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2695,Z6738,Z2695,Z2695⟩,⟨Z3649,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38179 ok38179)
